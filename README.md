# zarankiewicz-bipartite-crossing-barriers

Symmetry-reduced Parrilo level-1 ($\mathcal{K}_1$) semidefinite dual barriers, exact rational $\mathbb{Q}$ certificates, and `Init`-only Lean 4.36.0 proofs for the bipartite crossing number $\mathrm{cr}(K_{m,n})$ ($m=4,5,6,7$).

## Key Verified Results

| $m$ | $N=(m-1)!$ | Pairwise $\mathrm{DNN}$ | Parrilo $\mathcal{K}_1^{(m)}$ (Certified $\mathbb{Q}$) | $\mathrm{CP}(Q^{(m)})$ Witness | $z(m)/2 = Z(m,3)/2$ |
|---:|---:|---:|---:|---:|---:|
| 4 | 6 | 0.9999997 | **0.99999997** | 1 | 1.0 |
| 5 | 24 | 1.94721352 | **1.9545427** | $43/22 \approx 1.9545455$ | 2.0 |
| 6 | 120 | 2.9519120 | **2.9782100** ($\le 2.9794375$) | $\le 3$ | 3.0 |
| 7 | 720 | 4.3592940 | **4.3899610** | $\le 4.4498081$ | 4.5 |

- **New $m=7$ Bound:** $C_7$-DFT homotopy dual ascent seeded at $Z_{\mathrm{DNN}}^{(7)}$ certifies $\lambda_{\mathcal{K}_1}^{(7)} \ge 4389961/1000000 = 4.389961$ (`C14`, $97.55\%$ of $z(7)/2 = 4.5$ where $z(m) = \lfloor m/2\rfloor\lfloor (m-1)/2\rfloor$), lifting the quadratic coefficient of $\mathrm{cr}(K_{7,n})$ from $2.179647\,n^2$ (`C12`) to **$2.1949805\,n^2$** ($97.55\%$ of $z(7)/4 = 2.25$).
- **Certified $m=6$ Level-1 SOS Barrier:** Paired dual and primal integer-Gershgorin witnesses in `C11` certify $297821/100000 \le \lambda_{\mathcal{K}_1}^{(6)} \le 89383123/30000000 < 3$.
- **Exact Copositive Obstructions:** Universal SOS identities prove $\min_{\Delta_6} Q_6 = 43/22 < 2$ (`C06`, Lean `q6_43_22_universal`) and $\min_{\Delta_7} Q_7 = 3$ giving $\mathrm{CP}(Q^{(6)}) \le 3$ (`C10`, Lean `q7_3_universal`), plus Woodall's $K_{5,22}$ pairwise realizability gap (`429 < 440`, `C07`).
- **Self-Contained Solvers & Zero-Float Verifier:** `scripts/solve_zarankiewicz_sdp.py` is 100% deterministic (Dirichlet(1) analytic seed, fixed homotopy tolerances) and reproduces all dual/primal `.npz` solutions from scratch, and `scripts/verify_zarankiewicz.py` independently reconstructs $Q^{(m)}$, $C_m$ shift actions, $S_m$-commutant orbits, $C_m$-DFT block dimensions, and $K_1^{(m)}$ triple orbits across 16 SHA-256 certs (`C01-C16`).
- **Verification:**
  - `cd lean && lake build Zarankiewicz50 AuditAxioms` (`13` jobs, `-DwarningAsError=true`, `0 sorry`, `0 Classical.choice`, `0 Mathlib`)
  - `python scripts/verify_zarankiewicz.py` -> `{"certs": 16, "status": "ALL_VERIFIED"}` (AST-pure zero-float)
  - `PYTHONPATH=. pytest -q tests/test_zarankiewicz.py` -> `61 passed`
