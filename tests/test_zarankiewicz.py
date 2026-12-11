"""AST-pure zero-float pytest suite for Breakthrough #50 (Zarankiewicz bipartite crossing barriers)."""

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import pytest

from scripts.verify_zarankiewicz import (
    VERIFIERS,
    check_ast_purity,
    comb_int,
    load_cert,
    seg_cross,
    verify_all,
    verify_c01,
    verify_c02,
    verify_c03,
    verify_c05,
    verify_c06,
    verify_c07,
    verify_c10,
    verify_c13,
    verify_c15,
    verify_c16,
    verify_integer_gershgorin_cholesky,
    verify_k1_or_dnn_dual_cert,
    verify_ldl_rational_small,
    z_formula,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
CERTS_DIR = REPO_ROOT.joinpath("certs")


def test_ast_purity_zero_float():
    check_ast_purity([
        REPO_ROOT.joinpath("scripts", "verify_zarankiewicz.py"),
        REPO_ROOT.joinpath("tests", "test_zarankiewicz.py"),
    ])


def test_manifest_and_all_16_certs_present():
    manifest = json.loads(CERTS_DIR.joinpath("MANIFEST.json").read_text(encoding="utf-8"))
    assert len(manifest["certificates"]) == 16
    res = verify_all(REPO_ROOT)
    assert res["certs"] == 16
    assert res["status"] == "ALL_VERIFIED"


@pytest.mark.parametrize("cid", sorted(VERIFIERS.keys()))
def test_individual_certificate_sha256_and_semantics(cid):
    cert = load_cert(CERTS_DIR.joinpath(f"{cid}.json"))
    assert cert["cert_id"] == cid
    out = VERIFIERS[cid](cert)
    assert isinstance(out, dict) and len(out) >= 1


@pytest.mark.parametrize("m,n,expected", [
    (3, 3, 1),
    (4, 3, 2),
    (4, 4, 4),
    (5, 3, 4),
    (5, 4, 8),
    (5, 5, 16),
    (5, 22, 440),
    (6, 4, 12),
    (6, 6, 36),
    (7, 5, 36),
    (7, 7, 81),
    (7, 9, 144),
])
def test_zarankiewicz_exact_values(m, n, expected):
    assert z_formula(m, n) == expected
    assert z_formula(m, n) == z_formula(n, m)


@pytest.mark.parametrize("m", [3, 4, 5, 6, 7, 8, 9, 10])
def test_zarankiewicz_layer_split_identity(m):
    a = m // 2
    b = (m + 1) // 2
    assert a * (a - 1) + b * (b - 1) == 2 * (m // 2) * ((m - 1) // 2)


@pytest.mark.parametrize("k,l,c_kl,m,n", [
    (4, 4, 4, 6, 6),
    (5, 3, 4, 7, 5),
    (5, 4, 8, 7, 7),
    (5, 4, 8, 8, 8),
    (6, 4, 12, 8, 6),
    (5, 3, 4, 9, 7),
])
def test_crossing_projection_lower_bound(k, l, c_kl, m, n):
    lhs = comb_int(m - 2, k - 2) * comb_int(n - 2, l - 2)
    rhs = comb_int(m, k) * comb_int(n, l)
    lb = Fraction(rhs * c_kl, lhs)
    assert lb <= z_formula(m, n)


@pytest.mark.parametrize("vec", [
    (1, 0, 0, 0, 0, 0),
    (7, 3, 3, 3, 3, 3),
    (10, -5, 2, 1, -3, 4),
    (0, 1, -1, 0, 0, 0),
    (14, 6, 6, 6, 6, 6),
])
def test_q6_43_22_universal_quadratic_ineq(vec):
    x0, x1, x2, x3, x4, x5 = vec
    s = x1 + x2 + x3 + x4 + x5
    sq = x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5
    q6 = 4 * x0 * x0 + 2 * x0 * s + 2 * s * s + 2 * sq
    tot = x0 + s
    assert 110 * q6 >= 215 * tot * tot
    if vec == (7, 3, 3, 3, 3, 3) or vec == (14, 6, 6, 6, 6, 6):
        assert 110 * q6 == 215 * tot * tot


@pytest.mark.parametrize("vec", [
    (1, 0, 0, 0, 0, 0, 0),
    (4, 1, 1, 1, 1, 1, 1),
    (8, -2, 3, -1, 5, 0, 2),
    (0, 1, 1, -2, 0, 0, 0),
])
def test_q7_3_universal_quadratic_ineq(vec):
    x0, x1, x2, x3, x4, x5, x6 = vec
    s = x1 + x2 + x3 + x4 + x5 + x6
    sq = x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5 + x6 * x6
    q7 = 6 * x0 * x0 + 2 * x0 * s + 4 * s * s + 2 * sq
    tot = x0 + s
    assert q7 >= 3 * tot * tot
    if vec == (4, 1, 1, 1, 1, 1, 1):
        assert q7 == 3 * tot * tot


def test_c05_m5_sqrt5_minimal_polynomial():
    cert = load_cert(CERTS_DIR.joinpath("C05.json"))
    lo = Fraction(cert["lambda_num"], cert["lambda_den"])
    hi = Fraction(cert["sqrt5_upper_num"], cert["sqrt5_upper_den"])
    assert lo < hi
    assert 20 * lo * lo - 60 * lo + 41 <= 0
    assert 20 * hi * hi - 60 * hi + 41 >= 0
    assert lo > Fraction(19472, 10000)


def test_c08_k1_m5_strictly_beats_dnn_and_bounds_43_22():
    c05 = load_cert(CERTS_DIR.joinpath("C05.json"))
    c08 = load_cert(CERTS_DIR.joinpath("C08.json"))
    dnn5 = Fraction(c05["sqrt5_upper_num"], c05["sqrt5_upper_den"])
    k1_5 = Fraction(c08["lambda_num"], c08["lambda_den"])
    assert k1_5 > dnn5
    assert k1_5 <= Fraction(43, 22)


def test_c11_k1_m6_strictly_beats_dnn_and_stays_below_3():
    c09 = load_cert(CERTS_DIR.joinpath("C09.json"))
    c11 = load_cert(CERTS_DIR.joinpath("C11.json"))
    dnn6 = Fraction(c09["lambda_num"], c09["lambda_den"])
    k1_6 = Fraction(c11["lambda_num"], c11["lambda_den"])
    k1_6_up = Fraction(c11["primal_upper_num"], c11["primal_upper_den"])
    assert k1_6 > dnn6
    assert k1_6 <= k1_6_up
    assert k1_6_up < Fraction(3, 1)


def test_c14_k1_m7_strictly_beats_de_klerk_dnn():
    c12 = load_cert(CERTS_DIR.joinpath("C12.json"))
    c14 = load_cert(CERTS_DIR.joinpath("C14.json"))
    c13 = load_cert(CERTS_DIR.joinpath("C13.json"))
    dnn7 = Fraction(c12["lambda_num"], c12["lambda_den"])
    k1_7 = Fraction(c14["lambda_num"], c14["lambda_den"])
    qp7 = Fraction(c13["val_num"], c13["val_den"])
    assert k1_7 > dnn7
    assert qp7 < Fraction(9, 2)


def test_c07_woodall_k5_22_and_k5_4_obstruction():
    cert = load_cert(CERTS_DIR.joinpath("C07.json"))
    res = verify_c07(cert)
    assert res["k54_min_on_q6"] == 9
    assert res["w22_cr"] == 429
    assert res["Z_5_22"] == 440


def test_c15_segment_crossing_sanity_and_drawings():
    assert seg_cross((0, 0), (2, 2), (0, 2), (2, 0))
    assert not seg_cross((0, 0), (2, 0), (0, 1), (2, 1))
    cert = load_cert(CERTS_DIR.joinpath("C15.json"))
    res = verify_c15(cert)
    assert res["drawings_verified"] >= 5


def test_reject_non_symmetric_and_non_pd_matrices():
    with pytest.raises(AssertionError):
        verify_integer_gershgorin_cholesky([[10, 1], [0, 10]], [[3, 0], [0, 3]], 1)
    with pytest.raises(AssertionError):
        verify_integer_gershgorin_cholesky([[1, 5], [5, 1]], [[1, 0], [5, 0]], 1)
    with pytest.raises(AssertionError):
        verify_ldl_rational_small([[Fraction(1), Fraction(2)], [Fraction(2), Fraction(1)]])


def test_sha256_tamper_rejected(tmp_path):
    raw = json.loads(CERTS_DIR.joinpath("C01.json").read_text(encoding="utf-8"))
    raw["grid_checks"][0]["Z"] += 1
    bad = tmp_path.joinpath("bad_c01.json")
    bad.write_text(json.dumps(raw), encoding="utf-8")
    with pytest.raises(AssertionError):
        load_cert(bad)
