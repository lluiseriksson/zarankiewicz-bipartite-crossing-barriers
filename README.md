# zarankiewicz-bipartite-crossing-barriers

Symmetry-reduced Parrilo level-1 ($\mathcal{K}_1$) semidefinite dual barriers, exact rational $\mathbb{Q}$ certificates, and `Init`-only Lean 4.36.0 proofs for the bipartite crossing number $\mathrm{cr}(K_{m,n})$ ($m=4,5,6,7$).

## Key Verified Results

| $m$ | $N=(m-1)!$ | Pairwise $\mathrm{DNN}$ | Parrilo $\mathcal{K}_1^{(m)}$ (Certified $\mathbb{Q}$) | $\mathrm{CP}(Q^{(m)})$ Witness | $Z(m,2)/2$ |
|---:|---:|---:|---:|---:|---:|
| 4 | 6 | 0.9999997 | **0.99999997** | 1 | 1.0 |
| 5 | 24 | 1.94721352 | **1.9545427** | $43/22 \approx 1.9545455$ | 2.0 |
| 6 | 120 | 2.9519120 | **2.9782100** | 3 | 3.0 |
| 7 | 720 | 4.3592940 | **4.3899610** | $\le 4.4498081$ | 4.5 |

- **New $m=7$ Bound:** $C_7$-DFT homotopy dual ascent seeded at $Z_{\mathrm{DNN}}^{(7)}$ certifies $\lambda_{\mathcal{K}_1}^{(7)} \ge 4389961/1000000 = 4.389961$ (`C14`), lifting the quadratic coefficient of $\mathrm{cr}(K_{7,n})$ from $2.179647\,n^2$ (`C12`) to **$2.1949805\,n^2$** ($97.55\%$ of $Z(7,2)/2$).
- **Exact Copositive Obstructions:** Universal SOS identities prove $\min_{\Delta_6} Q_6 = 43/22 < 2$ (`C06`, Lean `q6_43_22_universal`) and $\min_{\Delta_7} Q_7 = 3$ (`C10`, Lean `q7_3_universal`), plus Woodall's $K_{5,22}$ pairwise realizability gap (`429 < 440`, `C07`).
- **Verification:**
  - `cd lean && lake build Zarankiewicz50 AuditAxioms` (`13` jobs, `-DwarningAsError=true`, `0 sorry`, `0 Classical.choice`, `0 Mathlib`)
  - `python scripts/verify_zarankiewicz.py` -> `{"certs": 16, "status": "ALL_VERIFIED"}` (AST-pure zero-float)
  - `PYTHONPATH=. pytest -q tests/test_zarankiewicz.py` -> `61 passed`
