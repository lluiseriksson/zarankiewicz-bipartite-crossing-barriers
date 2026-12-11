"""Self-contained symmetry-reduced SDP & homotopy dual solvers for Breakthrough #50.

Produces:
  - dnn_duals_m4to7.npz : S_m-commutant pairwise DNN duals Z^{(m)} for m=4,5,6,7
  - k1_duals_m4to7.npz  : Dirichlet(1)-seeded C_m-DFT IPM duals S^{(m)} for m=4,5,6
  - k1_m6_primal.npz    : Strict PD exact-Q primal witness w^{(6)} in Delta_{431} (< 3)
  - k1_m7_boosted.npz   : Z_DNN^{(7)}-seeded C_7-DFT homotopy FISTA dual S^{(7)} (> 4.389)
"""

import itertools
import math
import time
from collections import deque
from fractions import Fraction
import numpy as np


def canonical(seq):
    i = seq.index(0)
    return seq[i:] + seq[:i]


def rev_cyc(seq):
    return canonical((seq[0],) + seq[1:][::-1])


def build_Q_and_algebra(m):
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
    dist = np.zeros((N, N), dtype=np.int32)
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
    rev_idx = np.array([idx[rev_cyc(c)] for c in nodes], dtype=np.int32)
    Q = dist[:, rev_idx]

    g_inv = np.zeros((N, m), dtype=np.int32)
    for i, c in enumerate(nodes):
        for pos, val in enumerate(c):
            g_inv[i, val] = pos
    rel = np.zeros((N, N), dtype=np.int32)
    for i in range(N):
        inv = g_inv[i]
        for j, cj in enumerate(nodes):
            seq = tuple(int(inv[v]) for v in cj)
            p0 = seq.index(0)
            rel[i, j] = idx[seq[p0:] + seq[:p0]]
    rot_perm = np.array([[idx[canonical(tuple((v + sh) % m for v in c))] for c in nodes] for sh in range(m)], dtype=np.int32)

    row0_orb = {}
    orbit_reps = []
    for j in range(N):
        if j in row0_orb:
            continue
        orb_j = sorted(set(int(rot_perm[sh, j]) for sh in range(m)))
        oid = len(orbit_reps)
        orbit_reps.append(orb_j)
        for k in orb_j:
            row0_orb[k] = oid
    d_nsym = len(orbit_reps)
    q_orb = np.array([int(Q[0, rep[0]]) for rep in orbit_reps], dtype=float)
    orb_sz = np.array([len(rep) for rep in orbit_reps], dtype=float)

    trans_map = np.zeros(d_nsym, dtype=np.int32)
    for r, rep in enumerate(orbit_reps):
        j = rep[0]
        cj_inv = canonical(tuple(int(g_inv[j, k]) for k in range(m)))
        trans_map[r] = row0_orb[idx[cj_inv]]

    sym_id = [-1] * d_nsym
    sym_orbits = []
    for r in range(d_nsym):
        if sym_id[r] != -1:
            continue
        tr = int(trans_map[r])
        sid = len(sym_orbits)
        sym_id[r] = sid
        sym_id[tr] = sid
        sym_orbits.append([r] if r == tr else [r, tr])

    row_0 = np.array([row0_orb[j] for j in range(N)], dtype=np.int32)
    p_rst = np.zeros((d_nsym, d_nsym, d_nsym), dtype=np.int64)
    for r in range(d_nsym):
        rep = orbit_reps[r]
        inv_rep = [g_inv[c] for c in rep]
        for t in range(d_nsym):
            jt = orbit_reps[t][0]
            cjt = nodes[jt]
            for inv in inv_rep:
                seq = tuple(int(inv[v]) for v in cjt)
                p0 = seq.index(0)
                s = int(row_0[idx[seq[p0:] + seq[:p0]]])
                p_rst[r, s, t] += 1

    L_nsym = np.zeros((d_nsym, d_nsym, d_nsym), dtype=float)
    sqrt_sz = np.sqrt(orb_sz)
    ratio = sqrt_sz[:, None] / sqrt_sz[None, :]
    for r in range(d_nsym):
        L_nsym[r] = p_rst[r].T * ratio
    B_mats = np.zeros((len(sym_orbits), d_nsym, d_nsym), dtype=float)
    for sid, g in enumerate(sym_orbits):
        B_mats[sid] = sum(L_nsym[r] for r in g)
    return nodes, idx, Q, rel, rot_perm, q_orb, orb_sz, sym_orbits, B_mats, row0_orb, orbit_reps


def solve_dnn_dual_sdp(q_vec, B_mats):
    d_sym, n_dim, _ = B_mats.shape
    nv = d_sym + 1
    B_flat = np.ascontiguousarray(B_mats.reshape(d_sym, n_dim * n_dim))
    lam = float(np.min(q_vec)) - 2.0
    z = np.zeros(d_sym)
    z[0] = 1.0
    x = np.concatenate([[lam], z])
    mu = 0.5
    for _ in range(36):
        for _ in range(14):
            lam_c, z_c = x[0], x[1:]
            s = q_vec - lam_c - z_c
            M = (z_c @ B_flat).reshape(n_dim, n_dim)
            L_inv = np.linalg.inv(M)
            inv_s = 1.0 / s
            grad = np.concatenate([[-1.0 + mu * np.sum(inv_s)], -mu * (B_flat @ L_inv.T.ravel()) + mu * inv_s])
            LB = (L_inv @ B_mats.transpose(1, 0, 2).reshape(n_dim, d_sym * n_dim)).reshape(n_dim, d_sym, n_dim).transpose(1, 0, 2)
            LB_flat = LB.reshape(d_sym, n_dim * n_dim)
            LB_T_flat = LB.transpose(0, 2, 1).reshape(d_sym, n_dim * n_dim)
            H = np.zeros((nv, nv))
            H[0, 0] = mu * np.sum(inv_s**2) + 1e-13
            H[0, 1:] = H[1:, 0] = mu * (inv_s**2)
            H[1:, 1:] = mu * (LB_flat @ LB_T_flat.T + np.diag(inv_s**2)) + 1e-13 * np.eye(d_sym)
            step = -np.linalg.solve(H, grad)
            if -float(grad @ step) < 1e-11:
                break
            alpha = 1.0
            C0 = np.linalg.cholesky(M)
            f0 = -lam_c - mu * (2.0 * np.sum(np.log(np.diag(C0))) + np.sum(np.log(s)))
            while alpha > 1e-9:
                xn = x + alpha * step
                sn = q_vec - xn[0] - xn[1:]
                if np.all(sn > 1e-12):
                    Mn = (xn[1:] @ B_flat).reshape(n_dim, n_dim)
                    try:
                        C = np.linalg.cholesky(Mn)
                        if -xn[0] - mu * (2.0 * np.sum(np.log(np.diag(C))) + np.sum(np.log(sn))) <= f0 + 0.01 * alpha * float(grad @ step):
                            x = xn
                            break
                    except np.linalg.LinAlgError:
                        pass
                alpha *= 0.5
            else:
                break
        mu *= 0.45
    return float(x[0]), x[1:]


def build_k1_orbits_and_dft(Q, rel, rot_perm):
    N = Q.shape[0]
    m = rot_perm.shape[0]
    parent = list(range(N * N))
    def find(u):
        while parent[u] != u:
            parent[u] = parent[parent[u]]; u = parent[u]
        return u
    def union(u, v):
        ru, rv = find(u), find(v)
        if ru != rv:
            if ru < rv: parent[rv] = ru
            else: parent[ru] = rv
    for b in range(N):
        for c in range(b, N):
            u0 = b * N + c
            union(u0, c * N + b)
            union(u0, int(rel[b, 0]) * N + int(rel[b, c]))
            union(u0, int(rel[c, 0]) * N + int(rel[c, b]))
            for sh in range(1, m):
                union(u0, int(rot_perm[sh, b]) * N + int(rot_perm[sh, c]))
    roots = {}
    cls_id = np.zeros((N, N), dtype=np.int32)
    cls_cells = []
    for b in range(N):
        for c in range(N):
            r = find(b * N + c)
            if r not in roots:
                roots[r] = len(cls_cells)
                cls_cells.append([])
            cid = roots[r]
            cls_id[b, c] = cid
            cls_cells[cid].append((b, c))
    K = len(cls_cells)
    flat_cid = cls_id.ravel()
    cls_sz = np.bincount(flat_cid, minlength=K).astype(float)
    Q_cost = (Q[0, :][:, None] + Q[0, :][None, :] + Q) / 3.0
    q_cls = np.bincount(flat_cid, weights=Q_cost.ravel(), minlength=K) / cls_sz

    v_orbs = []
    seen = set()
    for i in range(N):
        if i in seen:
            continue
        orb = []
        for sh in range(m):
            v = int(rot_perm[sh, i])
            if v not in orb:
                orb.append(v)
        v_orbs.append(orb)
        seen.update(orb)
    U_cols = []
    block_freqs = {}
    for orb in v_orbs:
        L = len(orb)
        for j in range(L):
            fm = (j * (m // L)) % m
            col = np.zeros(N, dtype=complex)
            for t, v in enumerate(orb):
                col[v] = np.exp(-2j * np.pi * j * t / L) / np.sqrt(L)
            block_freqs.setdefault(fm, []).append(len(U_cols))
            U_cols.append(col)
    U = np.column_stack(U_cols)
    blks = [(fm, U[:, block_freqs[fm]], 1 if (fm == 0 or 2 * fm == m) else 2) for fm in range(m // 2 + 1)]
    return K, cls_id, flat_cid, cls_sz, q_cls, cls_cells, blks


def solve_k1_ipm_dirichlet(m, nodes, Q, rel, rot_perm, max_outer=36):
    N = len(nodes)
    K, cls_id, flat_cid, cls_sz, q_cls, cls_cells, blks = build_k1_orbits_and_dft(Q, rel, rot_perm)
    E = np.zeros((K, N, N), dtype=float)
    for k, cells in enumerate(cls_cells):
        inv_sz = 1.0 / len(cells)
        for (b, c) in cells:
            E[k, b, c] = inv_sz
    X0 = np.ones((N, N), dtype=float)
    X0[0, :] = 2.0; X0[:, 0] = 2.0; np.fill_diagonal(X0, 2.0); X0[0, 0] = 6.0
    X0 /= float((N + 1) * (N + 2))
    w_init = np.array([float(np.sum(E[k] * sz_k * X0)) for k, sz_k in enumerate(cls_sz)])
    w_init /= np.sum(w_init)

    q0 = q_cls[0]; dq = q_cls[1:] - q0; nv = K - 1
    v = w_init[1:].copy()
    blk_info = []
    for fm, Ub, mul in blks:
        Eb = np.einsum("ai,kab,bj->kij", Ub.conj(), E, Ub)
        Eb = 0.5 * (Eb + np.swapaxes(Eb, 1, 2).conj())
        d = Eb.shape[1]; E0b = Eb[0]; dEb = Eb[1:] - E0b
        blk_info.append((mul, d, E0b, dEb, np.ascontiguousarray(dEb.reshape(nv, d * d)), Ub))

    mu = 0.2
    best_lb, best_S, w_best = -1e9, None, w_init.copy()
    for _ in range(max_outer):
        for _ in range(18):
            w0 = 1.0 - np.sum(v)
            inv_w = 1.0 / np.concatenate([[w0], v])
            grad = dq + mu * (-inv_w[1:] + inv_w[0])
            H = mu * (np.diag(inv_w[1:]**2) + inv_w[0]**2)
            ld_tot = 0.0
            for mul, d, E0b, dEb, dEb_flat, Ub in blk_info:
                Mb = 0.5 * (E0b + (v @ dEb_flat).reshape(d, d) + (E0b + (v @ dEb_flat).reshape(d, d)).conj().T)
                Lb_inv = np.linalg.inv(Mb)
                grad -= mu * mul * (dEb_flat @ Lb_inv.T.ravel()).real
                LM = (Lb_inv @ dEb.transpose(1, 0, 2).reshape(d, nv * d)).reshape(d, nv, d).transpose(1, 0, 2)
                H += mu * mul * (LM.reshape(nv, d * d) @ LM.transpose(0, 2, 1).reshape(nv, d * d).T).real
                ld_tot += mul * 2.0 * float(np.sum(np.log(np.diag(np.linalg.cholesky(Mb)).real)))
            H = 0.5 * (H + H.T)
            d_sc = 1.0 / np.sqrt(np.maximum(np.diag(H), 1e-18))
            step = -d_sc * np.linalg.solve((d_sc[:, None] * H) * d_sc[None, :] + 1e-12 * np.eye(nv), d_sc * grad)
            g_dot = float(grad @ step)
            if -g_dot < 1e-12:
                break
            alpha = 1.0
            f0 = float(dq @ v) - mu * (ld_tot + np.sum(np.log(np.concatenate([[w0], v]))))
            while alpha > 1e-9:
                vn = v + alpha * step; w0n = 1.0 - np.sum(vn)
                if w0n > 1e-14 and np.all(vn > 1e-14):
                    ok = True; ld_n = 0.0
                    for mul, d, E0b, dEb, dEb_flat, Ub in blk_info:
                        Mbn = 0.5 * (E0b + (vn @ dEb_flat).reshape(d, d) + (E0b + (vn @ dEb_flat).reshape(d, d)).conj().T)
                        try:
                            ld_n += mul * 2.0 * float(np.sum(np.log(np.diag(np.linalg.cholesky(Mbn)).real)))
                        except np.linalg.LinAlgError:
                            ok = False; break
                    if ok and float(dq @ vn) - mu * (ld_n + np.log(w0n) + np.sum(np.log(vn))) <= f0 + 0.01 * alpha * g_dot:
                        v = vn; break
                alpha *= 0.5
            else:
                break
        w_cur = np.concatenate([[1.0 - np.sum(v)], v])
        S_full = np.zeros((N, N), dtype=complex)
        for mul, d, E0b, dEb, dEb_flat, Ub in blk_info:
            Mb = 0.5 * (E0b + (v @ dEb_flat).reshape(d, d) + (E0b + (v @ dEb_flat).reshape(d, d)).conj().T)
            Sb = mu * np.linalg.inv(Mb)
            Sb = 0.5 * (Sb + Sb.conj().T)
            term = Ub @ Sb @ Ub.conj().T
            S_full += term if mul == 1 else (term + term.conj())
        S_real = 0.5 * (S_full.real + S_full.real.T)
        ev_r = float(np.min(np.linalg.eigvalsh(S_real)))
        if ev_r < 0:
            S_real += (-ev_r + 1e-13) * np.eye(N)
        dp_real = np.einsum("kab,ab->k", E, S_real)
        lb_cur = float(np.min(q_cls - dp_real))
        if lb_cur > best_lb:
            best_lb = lb_cur; best_S = S_real.copy(); w_best = w_cur.copy()
        mu *= 0.45
    return float(q_cls @ w_best), best_lb, best_S, (w_best, w_init, cls_cells, q_cls)


def solve_m7_homotopy_fista(Q7, Z7_dnn, rel7, rot7):
    N = 720
    K, cls_id, flat_cid, cls_sz, q_cls, _, blks = build_k1_orbits_and_dft(Q7, rel7, rot7)
    def to_blks(S_mat):
        return [0.5 * (Ub.conj().T @ S_mat @ Ub + (Ub.conj().T @ S_mat @ Ub).conj().T) for _, Ub, _ in blks]
    def reconstruct_S(S_blks):
        S_full = np.zeros((N, N), dtype=complex)
        for (fm, Ub, mul), Sb in zip(blks, S_blks):
            term = Ub @ Sb @ Ub.conj().T
            S_full += term if mul == 1 else (term + term.conj())
        return 0.5 * (S_full.real + S_full.real.T)
    def eval_and_grad(S_blks, tau, need_grad=True):
        S_real = reconstruct_S(S_blks)
        s_k = np.bincount(flat_cid, weights=S_real.ravel(), minlength=K) / cls_sz
        slack = q_cls - s_k
        m_min = float(np.min(slack))
        ex = np.exp(-(slack - m_min) / tau)
        sum_ex = float(np.sum(ex))
        f_val = m_min - tau * np.log(sum_ex)
        if not need_grad:
            return m_min, f_val, None
        G_real = -((ex / sum_ex) / cls_sz)[flat_cid].reshape(N, N)
        return m_min, f_val, [0.5 * (Ub.conj().T @ G_real @ Ub + (Ub.conj().T @ G_real @ Ub).conj().T) for _, Ub, _ in blks]

    S_blks = to_blks(Z7_dnn)
    Y_blks = [Sb.copy() for Sb in S_blks]
    tk, best_rig, best_S7 = 1.0, float(np.min(Q7 - Z7_dnn)), Z7_dnn.copy()
    for tau, n_it, step_init in [(0.02, 200, 15.0), (0.005, 220, 4.0), (0.001, 220, 1.0)]:
        eta = step_init
        for loc_it in range(n_it):
            m_min, f_Y, G_blks = eval_and_grad(Y_blks, tau, need_grad=True)
            if m_min > best_rig:
                best_rig = m_min; best_S7 = reconstruct_S(Y_blks)
            for _ in range(7):
                S_new, diff_inner, diff_norm2 = [], 0.0, 0.0
                for (fm, Ub, mul), Yb, Gb in zip(blks, Y_blks, G_blks):
                    Z = 0.5 * (Yb + eta * Gb + (Yb + eta * Gb).conj().T)
                    vals, vecs = np.linalg.eigh(Z)
                    Sb = 0.5 * ((vecs * np.maximum(vals, 0.0)) @ vecs.conj().T + ((vecs * np.maximum(vals, 0.0)) @ vecs.conj().T).conj().T)
                    S_new.append(Sb)
                    dSY = Sb - Yb
                    diff_inner += mul * float(np.sum((Gb.conj() * dSY).real))
                    diff_norm2 += mul * float(np.sum(np.abs(dSY)**2))
                m_min_n, f_new, _ = eval_and_grad(S_new, tau, need_grad=False)
                if m_min_n > best_rig:
                    best_rig = m_min_n; best_S7 = reconstruct_S(S_new)
                if f_new >= f_Y + diff_inner - (0.5 / eta) * diff_norm2 - 1e-12:
                    break
                eta *= 0.5
            restart_dot = sum(mul * float(np.sum(((Yb - Sn).conj() * (Sn - So)).real)) for (_, _, mul), Yb, Sn, So in zip(blks, Y_blks, S_new, S_blks))
            if restart_dot > 0:
                tk, Y_blks = 1.0, [Sn.copy() for Sn in S_new]
            else:
                tk_new = 0.5 * (1.0 + np.sqrt(1.0 + 4.0 * tk * tk))
                Y_blks = [Sn + ((tk - 1.0) / tk_new) * (Sn - So) for Sn, So in zip(S_new, S_blks)]
                tk = tk_new
            S_blks = S_new
            if loc_it % 5 == 0:
                eta = min(eta * 1.15, 100.0)
    ev_fin = float(np.min(np.linalg.eigvalsh(best_S7)))
    S_save = best_S7 + (max(-ev_fin, 0.0) + 1e-12) * np.eye(N)
    s_k = np.bincount(flat_cid, weights=S_save.ravel(), minlength=K) / cls_sz
    return float(np.min(q_cls - s_k)), S_save


def run_all_solvers():
    t0 = time.time()
    dnn_res = {}
    k1_res = {}
    alg_cache = {}
    for m in [4, 5, 6, 7]:
        nodes, idx, Q, rel, rot_perm, q_orb, orb_sz, sym_orbits, B_mats, row0_orb, orbit_reps = build_Q_and_algebra(m)
        sym_q = np.array([q_orb[g[0]] for g in sym_orbits], dtype=float)
        lam_d, z_d = solve_dnn_dual_sdp(sym_q, B_mats)
        sym_map = np.zeros(len(orbit_reps), dtype=np.int32)
        for sid, g in enumerate(sym_orbits):
            for r in g:
                sym_map[r] = sid
        row0_sid = np.array([sym_map[row0_orb[j]] for j in range(len(nodes))], dtype=np.int32)
        Z_full = 0.5 * (z_d[row0_sid[rel]] + z_d[row0_sid[rel]].T)
        ev_z = float(np.min(np.linalg.eigvalsh(Z_full)))
        if ev_z < 0:
            Z_full += (-ev_z + 1e-12) * np.eye(len(nodes))
        dnn_res[f"Z{m}"] = Z_full
        dnn_res[f"lam{m}"] = np.array([float(np.min(Q - Z_full))])
        alg_cache[m] = (nodes, Q, rel, rot_perm, Z_full)
        print(f"DNN m={m}: LB={dnn_res[f'lam{m}'][0]:.8f} ({time.time()-t0:.1f}s)", flush=True)
    np.savez("dnn_duals_m4to7.npz", **dnn_res)

    for m in [4, 5, 6]:
        nodes, Q, rel, rot_perm, _ = alg_cache[m]
        vp, lb, S, (w_best, w_init, cls_cells, q_cls) = solve_k1_ipm_dirichlet(m, nodes, Q, rel, rot_perm, max_outer=28)
        k1_res[f"S{m}"] = S
        k1_res[f"lb{m}"] = np.array([vp, lb])
        if m == 6:
            # Quantize strict-PD primal witness (mixed with 0.005 Dirichlet(1) seed for Gershgorin PD slack)
            w_mix = 0.995 * w_best + 0.005 * w_init
            w_mix /= np.sum(w_mix)
            w_den = 10**7
            w_int = np.maximum(np.rint(w_mix * w_den).astype(np.int64), 1)
            w_int[int(np.argmax(w_int))] += w_den - int(np.sum(w_int))
            sz_ints = [len(c) for c in cls_cells]
            L_sz = 1
            for s in set(sz_ints):
                L_sz = math.lcm(L_sz, s)
            N6 = len(nodes)
            X_int = np.zeros((N6, N6), dtype=np.int64)
            val_num = 0
            for k, cells in enumerate(cls_cells):
                factor = int(w_int[k]) * (L_sz // len(cells))
                for (b, c) in cells:
                    X_int[b, c] = factor
                q_sum = sum(int(Q[0, b] + Q[0, c] + Q[b, c]) for b, c in cells)
                val_num += int(w_int[k]) * q_sum * (L_sz // len(cells))
            primal_frac = Fraction(val_num, 3 * w_den * L_sz)
            np.savez(
                "k1_m6_primal.npz",
                w_int=w_int,
                w_den=np.array([w_den]),
                L_sz=np.array([L_sz]),
                X_int=X_int,
                primal_num=np.array([primal_frac.numerator]),
                primal_den=np.array([primal_frac.denominator]),
            )
            print(f"K1 m=6 primal saved: {primal_frac.numerator}/{primal_frac.denominator} ({float(primal_frac):.8f})", flush=True)
        print(f"K1 IPM m={m}: primal={vp:.8f}, dual={lb:.8f} ({time.time()-t0:.1f}s)", flush=True)
    np.savez("k1_duals_m4to7.npz", **k1_res)

    nodes7, Q7, rel7, rot7, Z7 = alg_cache[7]
    lb7, S7 = solve_m7_homotopy_fista(Q7, Z7, rel7, rot7)
    np.savez("k1_m7_boosted.npz", S7=S7, lb7=np.array([lb7]))
    print(f"K1 FISTA m=7: dual={lb7:.8f} ({time.time()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    run_all_solvers()
