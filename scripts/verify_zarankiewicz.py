"""AST-pure zero-float exact-Q verifier for Breakthrough #50 certificates C01-C16.

Independently reconstructs Q^{(m)}, C_m cyclic shift actions, and K_1^{(m)} triple-orbit
partitions from first principles without trusting stored JSON orbit metadata.
"""

import ast
import hashlib
import itertools
import json
from collections import deque
from fractions import Fraction
from pathlib import Path

_METRIC_CACHE = {}


def check_ast_purity(paths):
    """Assert zero float literals, zero float() calls, and zero ast.Div nodes."""
    violations = []
    for p in paths:
        src = Path(p).read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(p))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                violations.append(f"{p}:{node.lineno}: float literal {node.value!r}")
            elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                violations.append(f"{p}:{node.lineno}: float() call")
            elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                violations.append(f"{p}:{node.lineno}: true division ast.Div")
            elif isinstance(node, ast.Div):
                violations.append(f"{p}: true division ast.Div")
    assert not violations, "AST purity violations:\n" + "\n".join(violations)


def canonical(seq):
    i = seq.index(0)
    return seq[i:] + seq[:i]


def rev_cyc(seq):
    return canonical((seq[0],) + seq[1:][::-1])


def get_independent_metric(m):
    """Independently build Q^{(m)}, rot_perm, and K_1^{(m)} triple-orbit classes using pure int/Fraction."""
    if m in _METRIC_CACHE:
        return _METRIC_CACHE[m]
    nodes = [canonical((0,) + p) for p in itertools.permutations(range(1, m))]
    N = len(nodes)
    idx = {c: i for i, c in enumerate(nodes)}
    adj = [[] for _ in range(N)]
    for u, c in enumerate(nodes):
        nbrs = set()
        for k in range(m):
            lst = list(c)
            j = (k + 1) % m
            lst[k], lst[j] = lst[j], lst[k]
            nbrs.add(idx[canonical(tuple(lst))])
        adj[u] = list(nbrs)
    dist = [[0] * N for _ in range(N)]
    for s in range(N):
        d = [-1] * N
        d[s] = 0
        dq = deque([s])
        while dq:
            u = dq.popleft()
            du = d[u] + 1
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = du
                    dq.append(v)
        dist[s] = d
    rev_idx = [idx[rev_cyc(c)] for c in nodes]
    Q = [[dist[i][rev_idx[j]] for j in range(N)] for i in range(N)]

    g_inv = [[0] * m for _ in range(N)]
    for i, c in enumerate(nodes):
        for pos, val in enumerate(c):
            g_inv[i][val] = pos
    rel = [[0] * N for _ in range(N)]
    for i in range(N):
        inv = g_inv[i]
        for j, cj in enumerate(nodes):
            seq = tuple(inv[v] for v in cj)
            p0 = seq.index(0)
            rel[i][j] = idx[seq[p0:] + seq[:p0]]
    rot_perm = [[idx[canonical(tuple((v + sh) % m for v in c))] for c in nodes] for sh in range(m)]

    # Build K_1^{(m)} triple-orbit classes independently
    parent = list(range(N * N))
    def find(u):
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u
    def union(u, v):
        ru, rv = find(u), find(v)
        if ru != rv:
            if ru < rv:
                parent[rv] = ru
            else:
                parent[ru] = rv
    for b in range(N):
        for c in range(b, N):
            u0 = b * N + c
            union(u0, c * N + b)
            union(u0, rel[b][0] * N + rel[b][c])
            union(u0, rel[c][0] * N + rel[c][b])
            for sh in range(1, m):
                union(u0, rot_perm[sh][b] * N + rot_perm[sh][c])
    roots = {}
    cls_cells = []
    cell_to_cls = [[0] * N for _ in range(N)]
    for b in range(N):
        for c in range(N):
            r = find(b * N + c)
            if r not in roots:
                roots[r] = len(cls_cells)
                cls_cells.append([])
            cid = roots[r]
            cell_to_cls[b][c] = cid
            cls_cells[cid].append((b, c))
    q_cls_exact = []
    for cells in cls_cells:
        q_sum = 0
        for b, c in cells:
            q_sum += Q[0][b] + Q[0][c] + Q[b][c]
        q_cls_exact.append(Fraction(q_sum, 3 * len(cells)))
    row0_orb = {}
    orbit_reps = []
    for j in range(N):
        if j in row0_orb:
            continue
        orb_j = sorted(set(rot_perm[sh][j] for sh in range(m)))
        oid = len(orbit_reps)
        orbit_reps.append(orb_j)
        for k in orb_j:
            row0_orb[k] = oid
    trans_map = [0] * len(orbit_reps)
    for r, rep in enumerate(orbit_reps):
        j = rep[0]
        cj_inv = canonical(tuple(g_inv[j][k] for k in range(m)))
        trans_map[r] = row0_orb[idx[cj_inv]]
    d_sym_cnt = 0
    seen_r = set()
    for r in range(len(orbit_reps)):
        if r in seen_r:
            continue
        d_sym_cnt += 1
        seen_r.add(r)
        seen_r.add(trans_map[r])
    dft_block_dims = [0] * m
    for orb_j in orbit_reps:
        orb_len = len(orb_j)
        step_f = m // orb_len
        for q_idx in range(orb_len):
            dft_block_dims[(q_idx * step_f) % m] += 1

    res = {
        "N": N,
        "Q": Q,
        "rot_perm": rot_perm,
        "cls_cells": cls_cells,
        "cell_to_cls": cell_to_cls,
        "q_cls_exact": q_cls_exact,
        "d_sym": d_sym_cnt,
        "dft_block_dims": dft_block_dims,
    }
    _METRIC_CACHE[m] = res
    return res


def canonical_sha256(payload):
    body = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(body).hexdigest()


def load_cert(cert_path):
    raw = json.loads(Path(cert_path).read_text(encoding="utf-8"))
    expected = raw["sha256"]
    payload = dict(raw)
    payload.pop("sha256")
    actual = canonical_sha256(payload)
    assert actual == expected, f"{cert_path}: SHA-256 mismatch {actual} != {expected}"
    return raw


def expand_c_invariant_matrix(rep_rows, rot_perm, orb_of_node, rep_row_indices):
    """Expand and check a C_m-invariant symmetric NxN integer matrix from its orbit representative rows."""
    n = len(orb_of_node)
    m_rot = len(rot_perm)
    # Verify rot_perm inverse law rot^{-sh}(rot^{sh}(j)) == j for all sh and j
    for sh in range(m_rot):
        inv_sh = (m_rot - sh) % m_rot
        psh = rot_perm[sh]
        pinv = rot_perm[inv_sh]
        for j in range(n):
            assert pinv[psh[j]] == j, f"rot_perm inverse failed at sh={sh}, j={j}"
    covered = set()
    for oid, rep in enumerate(rep_row_indices):
        for sh in range(m_rot):
            covered.add(rot_perm[sh][rep])
    assert len(covered) == n, "rep_row_indices do not generate all N nodes under C_m"
    mat = [[0] * n for _ in range(n)]
    for i in range(n):
        oid, sh = orb_of_node[i]
        assert rot_perm[sh][rep_row_indices[oid]] == i, f"Bad orb_of_node mapping at {i}"
        row_rep = rep_rows[oid]
        inv_sh = (m_rot - sh) % m_rot
        perm_inv = rot_perm[inv_sh]
        row_i = mat[i]
        for j in range(n):
            row_i[j] = row_rep[perm_inv[j]]
    # Verify stabilizer invariance on fixed points / short orbits (rot^sh(rep) == rot^{sh'}(rep))
    for oid, rep in enumerate(rep_row_indices):
        row_rep = rep_rows[oid]
        for sh in range(1, m_rot):
            if rot_perm[sh][rep] == rep:
                perm_sh = rot_perm[sh]
                for j in range(n):
                    assert row_rep[perm_sh[j]] == row_rep[j], f"Stabilizer invariance failed at rep={rep}, j={j}"
    return mat


def verify_integer_gershgorin_cholesky(A_int, L_int, scale_S, check_rows=None):
    """Prove A_int >_pd 0 over Q/R via exact integer S^2 A = L L^T + R with strictly diagonally dominant R."""
    n = len(A_int)
    assert n > 0 and scale_S > 0
    for i in range(n):
        assert len(A_int[i]) == n and len(L_int[i]) == n
        for j in range(i + 1, n):
            assert A_int[i][j] == A_int[j][i], f"Matrix not symmetric at ({i},{j})"
            if check_rows is not None:
                assert L_int[i][j] == L_int[j][i], f"Symmetric square-root L not symmetric at ({i},{j})"
    S2 = scale_S * scale_S
    rows_to_check = range(n) if check_rows is None else check_rows
    min_margin = None
    mul_fn = int.__mul__
    for i in rows_to_check:
        Li = L_int[i]
        Ai = A_int[i]
        diag = 0
        off_abs = 0
        for j in range(n):
            val = S2 * Ai[j] - sum(map(mul_fn, Li, L_int[j]))
            if j == i:
                diag = val
            else:
                off_abs += val if val >= 0 else -val
        margin = diag - off_abs
        assert margin > 0, f"Row {i} failed Gershgorin PD margin: {margin}"
        if min_margin is None or margin < min_margin:
            min_margin = margin
    return min_margin


def verify_ldl_rational_small(M_frac):
    """Exact Fraction LDL^T check for small symmetric matrices (M == M^T asserted)."""
    n = len(M_frac)
    for i in range(n):
        for j in range(i + 1, n):
            assert M_frac[i][j] == M_frac[j][i], f"Not symmetric at ({i},{j})"
    L = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    D = [Fraction(0) for _ in range(n)]
    for i in range(n):
        s_diag = M_frac[i][i]
        for k in range(i):
            s_diag -= L[i][k] * L[i][k] * D[k]
        assert s_diag > 0, f"Pivot D[{i}] <= 0: {s_diag}"
        D[i] = s_diag
        L[i][i] = Fraction(1)
        for j in range(i + 1, n):
            s_off = M_frac[j][i]
            for k in range(i):
                s_off -= L[j][k] * L[i][k] * D[k]
            di = D[i]
            L[j][i] = Fraction(s_off.numerator * di.denominator, s_off.denominator * di.numerator)
    return D


def comb_int(n, k):
    if k < 0 or k > n:
        return 0
    num = 1
    den = 1
    for i in range(1, min(k, n - k) + 1):
        num *= n - i + 1
        den *= i
    return num // den


def z_formula(m, n):
    return (m // 2) * ((m - 1) // 2) * (n // 2) * ((n - 1) // 2)


def verify_c01(c):
    for row in c["grid_checks"]:
        m, n, z_val, cross = row["m"], row["n"], row["Z"], row["cylindrical_crossings"]
        assert z_val == z_formula(m, n)
        # Independently verify explicit 4-quadrant crossing count on Zarankiewicz axis placement:
        a1, a2 = m // 2, m - m // 2
        b1, b2 = n // 2, n - n // 2
        quad_cross = (comb_int(a1, 2) + comb_int(a2, 2)) * (comb_int(b1, 2) + comb_int(b2, 2))
        # wait: for even/odd m, a1(a1-1)/2 + a2(a2-1)/2 = floor(m/2)*floor((m-1)/2)!
        assert quad_cross == z_val
        assert cross == quad_cross
    return {"checked": len(c["grid_checks"])}


def verify_c02(c):
    for row in c["projection_checks"]:
        m, n, k, l = row["m"], row["n"], row["k"], row["l"]
        c_kl = row["cr_kl"]
        lhs_coeff = comb_int(m - 2, k - 2) * comb_int(n - 2, l - 2)
        rhs_coeff = comb_int(m, k) * comb_int(n, l)
        lb = Fraction(rhs_coeff * c_kl, lhs_coeff)
        assert lb == Fraction(row["projected_lb_num"], row["projected_lb_den"])
        assert lb <= z_formula(m, n)
    return {"checked": len(c["projection_checks"])}


def verify_c03(c):
    for row in c["metric_summary"]:
        m = row["m"]
        met = get_independent_metric(m)
        assert row["N"] == met["N"]
        assert row["d_sym"] == met["d_sym"]
        assert row["k_triples"] == len(met["cls_cells"])
        max_q = max(max(r) for r in met["Q"])
        assert row["max_Q"] == max_q
        assert max_q == (m // 2) * ((m - 1) // 2)
        assert Fraction(row["Z_target_num"], row["Z_target_den"]) == Fraction(max_q, 2)
        assert row["dft_block_dims"] == met["dft_block_dims"]
        assert sum(row["dft_block_dims"]) == row["N"]
    return {"checked": len(c["metric_summary"])}


def verify_k1_or_dnn_dual_cert(c):
    """Independently cross-checks matrix PSD and dual slacks against freshly constructed Q^{(m)} and K_1^{(m)}."""
    m = c["m"]
    mode = c["mode"]
    met = get_independent_metric(m)
    N = met["N"]
    Q = met["Q"]
    rot_exact = met["rot_perm"]

    if "rep_rows" in c:
        rot_perm = c["rot_perm"]
        assert rot_perm == rot_exact, f"Stored rot_perm does not match independent C_{m} action"
        orb_of_node = c["orb_of_node"]
        rep_row_indices = c["rep_row_indices"]
        A_int = expand_c_invariant_matrix(c["rep_rows"], rot_perm, orb_of_node, rep_row_indices)
        L_int = expand_c_invariant_matrix(c["cholesky_rep_rows"], rot_perm, orb_of_node, rep_row_indices)
        check_rows = rep_row_indices
    else:
        A_int = c["matrix_int"]
        L_int = c["cholesky_int"]
        check_rows = None
        assert len(A_int) == N
        for sh in range(1, m):
            perm_sh = rot_exact[sh]
            for i in range(N):
                for j in range(N):
                    assert A_int[perm_sh[i]][perm_sh[j]] == A_int[i][j]

    S_scale = c["cholesky_scale"]
    mat_den = c["matrix_den"]
    margin = verify_integer_gershgorin_cholesky(A_int, L_int, S_scale, check_rows=check_rows)
    lam_claimed = Fraction(c["lambda_num"], c["lambda_den"])

    total_cells_seen = 0
    min_slack = None
    if mode == "DNN":
        # Independently verify every C_m x swap orbit (i, j) partitions all N*N pairs with exact multiplicity
        seen_cells = set()
        for row in c["orbit_slacks"]:
            q_val = Fraction(row["q_num"], row["q_den"])
            s_num = 0
            tot = 0
            for (i, j, mult) in row["rep_cells"]:
                orb_cells = set()
                for sh in range(m):
                    u, v = rot_exact[sh][i], rot_exact[sh][j]
                    orb_cells.add((u, v))
                    orb_cells.add((v, u))
                assert len(orb_cells) == mult, f"DNN orbit size mismatch at ({i},{j}): {len(orb_cells)} != {mult}"
                for u, v in orb_cells:
                    assert (u, v) not in seen_cells, f"DNN duplicate cell ({u},{v})"
                    assert Q[u][v] == q_val, f"DNN q mismatch at ({u},{v})"
                    seen_cells.add((u, v))
                s_num += mult * A_int[i][j]
                tot += mult
            assert tot == row["total_size"]
            total_cells_seen += tot
            diff = q_val - Fraction(s_num, tot * mat_den)
            assert diff >= lam_claimed, f"DNN slack violation: {diff} < {lam_claimed}"
            if min_slack is None or diff < min_slack:
                min_slack = diff
        assert total_cells_seen == N * N and len(seen_cells) == N * N
    else:
        cls_cells = met["cls_cells"]
        cell_to_cls = met["cell_to_cls"]
        q_cls_exact = met["q_cls_exact"]
        assert len(c["orbit_slacks"]) == len(cls_cells)
        seen_cids = set()
        for row in c["orbit_slacks"]:
            q_val = Fraction(row["q_num"], row["q_den"])
            s_num = 0
            if "rep_cells" in row:
                tot = 0
                cid = cell_to_cls[row["rep_cells"][0][0]][row["rep_cells"][0][1]]
                assert q_val == q_cls_exact[cid]
                seen_cls_cells = set()
                for (i, j, mult) in row["rep_cells"]:
                    orb_cells = set()
                    for sh in range(m):
                        u, v = rot_exact[sh][i], rot_exact[sh][j]
                        orb_cells.add((u, v))
                        orb_cells.add((v, u))
                    assert len(orb_cells) == mult, f"K1 orbit size mismatch at ({i},{j}): {len(orb_cells)} != {mult}"
                    for u, v in orb_cells:
                        assert cell_to_cls[u][v] == cid, f"K1 class mismatch at ({u},{v})"
                        assert (u, v) not in seen_cls_cells, f"K1 duplicate cell ({u},{v})"
                        seen_cls_cells.add((u, v))
                    s_num += mult * A_int[i][j]
                    tot += mult
                assert len(seen_cls_cells) == len(cls_cells[cid]) and tot == len(cls_cells[cid]) and tot == row["total_size"]
                s_val = Fraction(s_num, tot * mat_den)
                total_cells_seen += tot
            else:
                cells = row["cells"]
                cid = cell_to_cls[cells[0][0]][cells[0][1]]
                assert q_val == q_cls_exact[cid]
                assert len(cells) == len(cls_cells[cid])
                seen_cls_cells = set()
                for (i, j) in cells:
                    assert cell_to_cls[i][j] == cid
                    assert (i, j) not in seen_cls_cells, f"K1 duplicate cell ({i},{j})"
                    seen_cls_cells.add((i, j))
                    s_num += A_int[i][j]
                assert len(seen_cls_cells) == len(cells)
                s_val = Fraction(s_num, len(cells) * mat_den)
                total_cells_seen += len(cells)
            assert cid not in seen_cids
            seen_cids.add(cid)
            diff = q_val - s_val
            assert diff >= lam_claimed, f"K1 slack violation: {diff} < {lam_claimed}"
            if min_slack is None or diff < min_slack:
                min_slack = diff
        assert len(seen_cids) == len(cls_cells) and total_cells_seen == N * N

    res = {"n": len(A_int), "gershgorin_min_margin": margin, "min_slack": str(min_slack)}

    # Check exact rational primal witness if present (e.g. C11 proving K_1^{(6)} < 3)
    if "primal_w_num" in c:
        w_num = c["primal_w_num"]
        w_den = c["primal_w_den"]
        L_sz = c["primal_L_sz"]
        assert len(w_num) == len(met["cls_cells"])
        assert sum(w_num) == w_den and w_den > 0
        for wk in w_num:
            assert wk > 0
        X_int = expand_c_invariant_matrix(c["primal_X_rep_rows"], c["rot_perm"], c["orb_of_node"], c["rep_row_indices"])
        L_X = expand_c_invariant_matrix(c["primal_L_rep_rows"], c["rot_perm"], c["orb_of_node"], c["rep_row_indices"])
        p_margin = verify_integer_gershgorin_cholesky(X_int, L_X, c["primal_scale_S"], check_rows=c["rep_row_indices"])
        # Independently verify X_int == sum_k w_k (L_sz // sz_k) 1_{cls_k} on EVERY (b,c)!
        cls_cells = met["cls_cells"]
        q_sum = Fraction(0)
        for k, cells in enumerate(cls_cells):
            sz_k = len(cells)
            assert L_sz % sz_k == 0
            expected_entry = w_num[k] * (L_sz // sz_k)
            for (b, c_idx) in cells:
                assert X_int[b][c_idx] == expected_entry, f"X(w) mismatch at ({b},{c_idx})"
            q_sum += Fraction(w_num[k], w_den) * met["q_cls_exact"][k]
        claimed_up = Fraction(c["primal_upper_num"], c["primal_upper_den"])
        assert q_sum == claimed_up
        assert q_sum < Fraction(3, 1)
        assert q_sum >= lam_claimed
        res["primal_upper"] = str(q_sum)
        res["primal_gershgorin_margin"] = p_margin

    return res


def verify_c05(c):
    res = verify_k1_or_dnn_dual_cert(c)
    num, den = c["lambda_num"], c["lambda_den"]
    assert 10 * num >= 15 * den
    assert (10 * num - 15 * den) ** 2 <= 20 * (den ** 2)
    up_num, up_den = c["sqrt5_upper_num"], c["sqrt5_upper_den"]
    assert 10 * up_num >= 15 * up_den
    assert (10 * up_num - 15 * up_den) ** 2 >= 20 * (up_den ** 2)
    return res


def verify_c06(c):
    met5 = get_independent_metric(5)
    Q5 = met5["Q"]
    supp = c["supp_indices"]
    Q6 = c["Q6"]
    assert len(Q6) == 6 and len(supp) == 6
    for i in range(6):
        for j in range(6):
            assert Q6[i][j] == Q5[supp[i]][supp[j]], "Q6 is not the claimed principal submatrix of Q^(5)"
    M = [[Fraction(v) for v in row] for row in Q6]
    verify_ldl_rational_small(M)
    x = [Fraction(v, c["x_den"]) for v in c["x_num"]]
    assert len(x) == 6 and sum(x) == Fraction(1)
    for v in x:
        assert v >= 0
    q_val = Fraction(0)
    for i in range(6):
        for j in range(6):
            q_val += x[i] * M[i][j] * x[j]
    assert q_val == Fraction(43, 22)
    even_cnt = 0
    for i in range(24):
        for j in range(24):
            for k in range(24):
                if (Q5[i][j] + Q5[j][k] + Q5[k][i]) % 2 == 0:
                    even_cnt += 1
    assert even_cnt == 24 ** 3 and c["m5_even_triples_count"] == even_cnt
    return {"Q6_min": "43/22", "even_triples": even_cnt}


def verify_c07(c):
    met5 = get_independent_metric(5)
    Q5 = met5["Q"]
    c06 = load_cert(Path(__file__).resolve().parent.parent.joinpath("certs", "C06.json"))
    supp5 = c06["supp_indices"]
    Q6 = c["Q6"]
    assert len(Q6) == 6 and len(supp5) == 6
    for i in range(6):
        for j in range(6):
            assert Q6[i][j] == Q5[supp5[i]][supp5[j]], "C07 Q6 does not match principal submatrix of independent Q^(5)"
    # Independently recompute K_{5,4} minimum across all 4-multisets of Q6 support!
    k54_vals = []
    for comb in itertools.combinations_with_replacement(range(6), 4):
        cr = 0
        for a in range(4):
            for b in range(a + 1, 4):
                cr += Q6[comb[a]][comb[b]]
        k54_vals.append(cr)
    assert min(k54_vals) == 9 and c["k54_min_on_q6"] == 9 and 9 > z_formula(5, 4)
    w22 = c["w22"]
    assert sum(w22) == 22
    cr22 = 0
    for i in range(6):
        cr22 += (w22[i] * (w22[i] - 1) // 2) * Q6[i][i]
        for j in range(i + 1, 6):
            cr22 += w22[i] * w22[j] * Q6[i][j]
    assert cr22 == 429 and cr22 < z_formula(5, 22)
    return {"k54_min_on_q6": 9, "w22_cr": 429, "Z_5_22": z_formula(5, 22)}


def verify_c10(c):
    met6 = get_independent_metric(6)
    Q6_full = met6["Q"]
    supp = c["supp_indices"]
    Q7 = c["Q7"]
    assert len(Q7) == 7 and len(supp) == 7
    for i in range(7):
        for j in range(7):
            assert Q7[i][j] == Q6_full[supp[i]][supp[j]], "Q7 is not the claimed principal submatrix of Q^(6)"
    M = [[Fraction(v) for v in row] for row in Q7]
    verify_ldl_rational_small(M)
    x = [Fraction(v, c["x_den"]) for v in c["x_num"]]
    assert len(x) == 7 and sum(x) == Fraction(1)
    for v in x:
        assert v >= 0
    q_val = Fraction(0)
    for i in range(7):
        for j in range(7):
            q_val += x[i] * M[i][j] * x[j]
    assert q_val == Fraction(3, 1)
    return {"Q7_min": "3"}


def verify_c13(c):
    met7 = get_independent_metric(7)
    Q7_full = met7["Q"]
    supp = c["supp_indices"]
    subQ = c["subQ"]
    k = len(subQ)
    assert len(supp) == k
    for i in range(k):
        for j in range(k):
            assert subQ[i][j] == Q7_full[supp[i]][supp[j]], "subQ is not a principal submatrix of Q^(7)"
    x = [Fraction(v, c["x_den"]) for v in c["x_num"]]
    assert len(x) == k and sum(x) == Fraction(1)
    for v in x:
        assert v >= 0
    val = Fraction(0)
    for i in range(k):
        assert subQ[i][i] == 9
        for j in range(k):
            assert subQ[i][j] == subQ[j][i]
            val += x[i] * Fraction(subQ[i][j]) * x[j]
    assert val < Fraction(9, 2)
    assert val == Fraction(c["val_num"], c["val_den"])
    return {"m7_qp_upper": str(val)}


def seg_cross(p1, p2, p3, p4):
    """Exact integer orientation test for proper open-segment crossing (p1,p2) vs (p3,p4)."""
    def orient(a, b, c):
        return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    o1 = orient(p1, p2, p3)
    o2 = orient(p1, p2, p4)
    o3 = orient(p3, p4, p1)
    o4 = orient(p3, p4, p2)
    return (o1 * o2 < 0) and (o3 * o4 < 0)


def verify_c15(c):
    for d in c["drawings"]:
        m, n = d["m"], d["n"]
        A = d["A_coords"]
        B = d["B_coords"]
        assert len(A) == m and len(B) == n
        cr = 0
        for a1 in range(m):
            for b1 in range(n):
                for a2 in range(a1 + 1, m):
                    for b2 in range(n):
                        if b1 == b2:
                            continue
                        if seg_cross(A[a1], B[b1], A[a2], B[b2]):
                            cr += 1
        assert cr == d["expected_cr"]
        assert cr == z_formula(m, n)
    return {"drawings_verified": len(c["drawings"])}


def verify_c16(c):
    certs_dir = Path(__file__).resolve().parent.parent.joinpath("certs")
    c03 = {r["m"]: r for r in load_cert(certs_dir.joinpath("C03.json"))["metric_summary"]}
    c_by_id = {cid: load_cert(certs_dir.joinpath(f"{cid}.json")) for cid in ["C04", "C05", "C08", "C09", "C11", "C12", "C13", "C14"]}
    rows = c["hierarchy_table"]
    assert len(rows) == 4
    prev_m = 3
    for row in rows:
        m = row["m"]
        assert m == prev_m + 1
        prev_m = m
        dnn = Fraction(row["dnn_num"], row["dnn_den"])
        k1 = Fraction(row["k1_num"], row["k1_den"])
        qp = Fraction(row["qp_num"], row["qp_den"])
        zt = Fraction(row["z_target_num"], row["z_target_den"])
        assert zt == Fraction(c03[m]["Z_target_num"], c03[m]["Z_target_den"])
        assert dnn <= k1 <= qp <= zt
        if m == 4:
            assert k1 == Fraction(c_by_id["C04"]["lambda_num"], c_by_id["C04"]["lambda_den"])
            assert qp == Fraction(1, 1)
        elif m == 5:
            assert dnn == Fraction(c_by_id["C05"]["lambda_num"], c_by_id["C05"]["lambda_den"])
            assert k1 == Fraction(c_by_id["C08"]["lambda_num"], c_by_id["C08"]["lambda_den"])
            assert qp == Fraction(43, 22) and k1 > dnn and qp < zt
        elif m == 6:
            assert dnn == Fraction(c_by_id["C09"]["lambda_num"], c_by_id["C09"]["lambda_den"])
            assert k1 == Fraction(c_by_id["C11"]["lambda_num"], c_by_id["C11"]["lambda_den"])
            assert qp == Fraction(3, 1) and k1 > dnn and qp == zt
        elif m == 7:
            assert dnn == Fraction(c_by_id["C12"]["lambda_num"], c_by_id["C12"]["lambda_den"])
            assert k1 == Fraction(c_by_id["C14"]["lambda_num"], c_by_id["C14"]["lambda_den"])
            assert qp == Fraction(c_by_id["C13"]["val_num"], c_by_id["C13"]["val_den"])
            assert k1 > dnn and qp < zt
    return {"hierarchy_rows": len(rows)}


VERIFIERS = {
    "C01": verify_c01,
    "C02": verify_c02,
    "C03": verify_c03,
    "C04": verify_k1_or_dnn_dual_cert,
    "C05": verify_c05,
    "C06": verify_c06,
    "C07": verify_c07,
    "C08": verify_k1_or_dnn_dual_cert,
    "C09": verify_k1_or_dnn_dual_cert,
    "C10": verify_c10,
    "C11": verify_k1_or_dnn_dual_cert,
    "C12": verify_k1_or_dnn_dual_cert,
    "C13": verify_c13,
    "C14": verify_k1_or_dnn_dual_cert,
    "C15": verify_c15,
    "C16": verify_c16,
}


def verify_all(repo_root=None):
    root = Path(repo_root) if repo_root else Path(__file__).resolve().parent.parent
    check_ast_purity([
        root.joinpath("scripts", "verify_zarankiewicz.py"),
        root.joinpath("tests", "test_zarankiewicz.py"),
    ])
    manifest = json.loads(root.joinpath("certs", "MANIFEST.json").read_text(encoding="utf-8"))
    results = {}
    for cid in sorted(VERIFIERS.keys()):
        cpath = root.joinpath("certs", f"{cid}.json")
        cert = load_cert(cpath)
        assert cert["cert_id"] == cid
        assert manifest["certificates"][cid]["sha256"] == cert["sha256"]
        results[cid] = VERIFIERS[cid](cert)
    assert len(results) == 16
    return {"certs": 16, "status": "ALL_VERIFIED", "details": results}


if __name__ == "__main__":
    out = verify_all()
    print(json.dumps({"certs": out["certs"], "status": out["status"]}))
