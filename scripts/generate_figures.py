"""Generate 3 publication-quality 300-DPI PNG figures for Breakthrough #50 from verified C01-C16 certs."""

import json
from fractions import Fraction
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def load_cert_json(certs_dir, cid):
    return json.loads((certs_dir / f"{cid}.json").read_text(encoding="utf-8"))


def seg_intersection(p1, p2, p3, p4):
    x1, y1 = p1; x2, y2 = p2; x3, y3 = p3; x4, y4 = p4
    den = (x1 - x2) * (y3 - y4) - (y1 - y2) * (x3 - x4)
    if den == 0:
        return None
    t = ((x1 - x3) * (y3 - y4) - (y1 - y3) * (x3 - x4)) / den
    u = -((x1 - x2) * (y1 - y3) - (y1 - y2) * (x1 - x3)) / den
    if 0.0 < t < 1.0 and 0.0 < u < 1.0:
        return (x1 + t * (x2 - x1), y1 + t * (y2 - y1))
    return None


def main():
    root = Path(__file__).resolve().parent.parent
    certs_dir = root / "certs"
    paper_dir = root / "paper"
    paper_dir.mkdir(exist_ok=True)

    c03 = load_cert_json(certs_dir, "C03")
    c06 = load_cert_json(certs_dir, "C06")
    c10 = load_cert_json(certs_dir, "C10")
    c15 = load_cert_json(certs_dir, "C15")
    c16 = load_cert_json(certs_dir, "C16")

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 10,
        "axes.titlesize": 11,
        "axes.labelsize": 10,
        "legend.fontsize": 9,
    })

    # === FIGURE 1: Hierarchy Separation & Gap Closure ===
    rows = c16["hierarchy_table"]
    ms = [r["m"] for r in rows]
    zt = [float(Fraction(r["z_target_num"], r["z_target_den"])) for r in rows]
    dnn = [float(Fraction(r["dnn_num"], r["dnn_den"])) / z for r, z in zip(rows, zt)]
    k1 = [float(Fraction(r["k1_num"], r["k1_den"])) / z for r, z in zip(rows, zt)]
    qp = [float(Fraction(r["qp_num"], r["qp_den"])) / z for r, z in zip(rows, zt)]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.6), dpi=300)
    x = np.arange(len(ms))
    w = 0.25
    ax1.bar(x - w, dnn, width=w, color="#4C72B0", label=r"Pairwise $S_m$-DNN")
    ax1.bar(x, k1, width=w, color="#DD8452", label=r"Parrilo $\mathcal{K}_1^{(m)}$ ($C_m$-DFT, ours)")
    ax1.bar(x + w, qp, width=w, color="#55A868", label=r"SimplexQP / $\mathrm{CP}$ upper")
    ax1.axhline(1.0, color="#222222", linestyle="--", linewidth=1.2, label=r"Zarankiewicz target $z(m)/2$")
    ax1.set_xticks(x)
    ax1.set_xticklabels([f"m = {m}" for m in ms])
    ax1.set_ylim(0.955, 1.008)
    ax1.set_ylabel(r"Normalized Crossing Ratio $\lambda / (z(m)/2)$")
    ax1.set_title(r"Hierarchy Separation: $\mathrm{DNN} \leq \mathcal{K}_1 \leq \mathrm{CP} \leq z(m)/2$")
    ax1.legend(loc="lower left", frameon=True)
    ax1.grid(axis="y", alpha=0.25)

    ax1.annotate(
        f"+{float(Fraction(rows[3]['k1_num'], rows[3]['k1_den']) - Fraction(rows[3]['dnn_num'], rows[3]['dnn_den'])):.4f}\nvs DNN",
        xy=(3, k1[3]), xytext=(2.55, 0.992),
        arrowprops=dict(arrowstyle="->", color="#B04010", lw=1.2),
        fontsize=8.5, fontweight="bold", color="#B04010", ha="center",
    )

    # Panel 2: Absolute excess over DNN vs full gap to Z/2
    dnn_raw = [float(Fraction(r["dnn_num"], r["dnn_den"])) for r in rows]
    k1_raw = [float(Fraction(r["k1_num"], r["k1_den"])) for r in rows]
    qp_raw = [float(Fraction(r["qp_num"], r["qp_den"])) for r in rows]
    k1_gain = [1000.0 * (a - b) for a, b in zip(k1_raw, dnn_raw)]
    qp_gain = [1000.0 * (q - b) for q, b in zip(qp_raw, dnn_raw)]
    z_gap = [1000.0 * (z - b) for z, b in zip(zt, dnn_raw)]

    ax2.bar(x - 0.18, z_gap, width=0.24, color="#C8C8C8", label=r"Total gap $z(m)/2 - \mathrm{DNN}$ ($\times 10^{-3}$)")
    ax2.bar(x + 0.06, qp_gain, width=0.24, color="#55A868", label=r"$\mathrm{CP} - \mathrm{DNN}$ ($\times 10^{-3}$)")
    ax2.bar(x + 0.30, k1_gain, width=0.24, color="#DD8452", label=r"$\mathcal{K}_1 - \mathrm{DNN}$ ($\times 10^{-3}$)")
    ax2.set_xticks(x)
    ax2.set_xticklabels([f"m = {m}" for m in ms])
    ax2.set_ylabel(r"Gap over Pairwise DNN ($\times 10^{-3}$ crossings / $n^2$)")
    ax2.set_title(r"Level-1 Parrilo $\mathcal{K}_1$ Gain vs Copositive Ceiling")
    ax2.legend(loc="upper left", frameon=True)
    ax2.grid(axis="y", alpha=0.25)
    for i, val in enumerate(k1_gain):
        if i >= 1:
            ax2.text(x[i] + 0.30, val + 2.5, f"+{val:.1f}", ha="center", va="bottom", fontsize=8.5, fontweight="bold", color="#8A3000")

    fig.tight_layout()
    fig.savefig(paper_dir / "fig1_hierarchy_barriers.png", dpi=300)
    plt.close(fig)

    # === FIGURE 2: Extremal Supports Q6/Q7 & C_m-DFT Block Scaling ===
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.6), dpi=300)
    q6 = np.array(c06["Q6"], dtype=float)
    q7 = np.array(c10["Q7"], dtype=float)
    # Build side-by-side embedded image: Q6 on upper-left or clean Q6 vs DFT block spectrum
    im = ax1.imshow(q6, cmap="YlGnBu", vmin=0, vmax=6)
    for r in range(6):
        for c in range(6):
            val = int(q6[r, c])
            ax1.text(c, r, str(val), ha="center", va="center", color="white" if val >= 4 else "black", fontsize=11, fontweight="bold")
    lbl6 = [r"$\mathrm{id}$"] + [rf"$\sigma_{k}$" for k in range(1, 6)]
    ax1.set_xticks(range(6)); ax1.set_xticklabels(lbl6)
    ax1.set_yticks(range(6)); ax1.set_yticklabels(lbl6)
    ax1.set_title(r"$m=5$ Extremal Support $Q_6$: $\min_{x\in\Delta_6} x^\top Q_6 x = 43/22$")
    fig.colorbar(im, ax=ax1, fraction=0.046, pad=0.04, label=r"$K_{5,2}$ crossings")

    ms_sym = [r["m"] for r in c03["metric_summary"]]
    n_vals = [r["N"] for r in c03["metric_summary"]]
    k_vals = [r["k_triples"] for r in c03["metric_summary"]]
    max_blk = [max(r["dft_block_dims"]) for r in c03["metric_summary"]]
    ax2.semilogy(ms_sym, n_vals, "o-", lw=2, color="#4C72B0", label=r"Full ambient dimension $N = (m-1)!$")
    ax2.semilogy(ms_sym, max_blk, "s-", lw=2, color="#DD8452", label=r"Max $C_m$-DFT PSD block size")
    ax2.semilogy(ms_sym, k_vals, "^--", lw=2, color="#8172B3", label=r"Triple-orbit classes $K_1^{(m)}$")
    for m_v, n_v, b_v, k_v in zip(ms_sym, n_vals, max_blk, k_vals):
        n_x = m_v - 0.08 if m_v in (4, 5) else m_v
        n_y = n_v * 1.45 if m_v == 4 else (n_v * 0.62 if m_v == 5 else n_v * 1.25)
        k_x = m_v + 0.14 if m_v == 4 else (m_v + 0.08 if m_v == 5 else m_v)
        k_y = k_v * 0.72 if m_v == 4 else (k_v * 1.58 if m_v == 5 else k_v * 1.35)
        ax2.text(n_x, n_y, f"{n_v}", ha="center", va="center", fontsize=8.5, color="#2C4A80")
        ax2.text(m_v, b_v * 0.56, f"{b_v}", ha="center", va="center", fontsize=8.5, color="#A04010")
        ax2.text(k_x, k_y, f"{k_v}", ha="center", va="center", fontsize=8.5, color="#504080")
    ax2.set_xticks(ms_sym)
    ax2.set_xlim(3.68, 7.28)
    ax2.set_ylim(1.2, 40000)
    ax2.set_xlabel(r"Part size $m$ in $K_{m,n}$")
    ax2.set_ylabel("Matrix / Orbit Dimension (log scale)")
    ax2.set_title(r"$C_m$-DFT Block Compression vs Triple Class Growth")
    ax2.legend(loc="upper left", frameon=True)
    ax2.grid(True, which="both", alpha=0.25)

    fig.tight_layout()
    fig.savefig(paper_dir / "fig2_extremal_submatrices_dft.png", dpi=300)
    plt.close(fig)

    # === FIGURE 3: Realizability Defect & Explicit Optimal K_{5,4} Drawing ===
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.6), dpi=300)
    ns = np.arange(4, 27)
    z5n = np.array([(5 // 2) * (4 // 2) * (n // 2) * ((n - 1) // 2) for n in ns], dtype=float)
    q6_asymp = (43.0 / 44.0) * (ns ** 2) - 2.0 * ns
    # Compute integer best multi-star weight sum on Q6: min_{n0+..+n5=n} pairwise cr!
    q6_int = []
    for n in ns:
        n0 = round(7.0 * n / 22.0)
        best = 10**9
        for cand0 in range(max(0, n0 - 2), min(n, n0 + 2) + 1):
            rem = n - cand0
            base, extra = rem // 5, rem % 5
            w = [cand0] + [base + (1 if i < extra else 0) for i in range(5)]
            cr = sum((w[i] * (w[i] - 1) // 2) * int(q6[i, i]) for i in range(6)) + sum(w[i] * w[j] * int(q6[i, j]) for i in range(6) for j in range(i + 1, 6))
            if cr < best:
                best = cr
        q6_int.append(best)
    q6_int = np.array(q6_int, dtype=float)
    ax1.plot(ns, q6_int - z5n, "o-", lw=2, color="#C44E52", label=r"Best $Q_6$ multi-star bound $- Z(5, n)$")
    ax1.plot(ns, q6_asymp - z5n, "--", lw=1.6, color="#4C72B0", label=r"Asymptotic $\frac{43}{44}n^2 - 2n - Z(5,n)$")
    ax1.axhline(0.0, color="#222222", lw=1.2)
    ax1.scatter([4, 22], [9 - 8, 429 - 440], color="#8A0000", s=55, zorder=5)
    ax1.annotate(r"$K_{5,4}$: $9 > 8 = Z(5,4)$", xy=(4, 1), xytext=(9.2, 1.35),
                 arrowprops=dict(arrowstyle="->", color="#8A0000"), fontsize=8.5, fontweight="bold", color="#8A0000")
    ax1.annotate(r"Woodall $K_{5,22}$: $429 < 440$" + "\n(gap = -11)", xy=(22, -11), xytext=(12.2, -10.8),
                 arrowprops=dict(arrowstyle="->", color="#8A0000"), fontsize=8.5, fontweight="bold", color="#8A0000")
    ax1.set_ylim(-16.5, 3.2)
    ax1.set_xlabel(r"Part size $n$ in $K_{5,n}$")
    ax1.set_ylabel(r"Excess Crossings over $Z(5, n)$")
    ax1.set_title(r"$Q_6$ Multi-Star Deficit vs Exact $Z(5,n)$ ($m=5$)")
    ax1.legend(loc="lower left", frameon=True)
    ax1.grid(True, alpha=0.25)

    # Panel 2: Explicit optimal Zarankiewicz straight-line drawing for K_{5,4} (cr=8=Z(5,4))
    d54 = [d for d in c15["drawings"] if d["m"] == 5 and d["n"] == 4][0]
    A_pts = [tuple(p) for p in d54["A_coords"]]
    B_pts = [tuple(p) for p in d54["B_coords"]]
    for pa in A_pts:
        for pb in B_pts:
            ax2.plot([pa[0], pb[0]], [pa[1], pb[1]], color="#7090B8", lw=1.2, alpha=0.75, zorder=1)
    crossings = []
    for i in range(len(A_pts)):
        for b1 in range(len(B_pts)):
            for j in range(i + 1, len(A_pts)):
                for b2 in range(len(B_pts)):
                    if b1 == b2:
                        continue
                    pt = seg_intersection(A_pts[i], B_pts[b1], A_pts[j], B_pts[b2])
                    if pt is not None:
                        crossings.append(pt)
    if crossings:
        cx, cy = zip(*crossings)
        ax2.scatter(cx, cy, color="#E03030", s=45, marker="x", lw=1.8, zorder=4, label=rf"Crossings (${len(crossings)} = Z(5,4)$)")
    ax2.scatter([p[0] for p in A_pts], [p[1] for p in A_pts], color="#1B5E20", s=70, zorder=5, label=r"Part $A$ ($|A|=5$)")
    ax2.scatter([p[0] for p in B_pts], [p[1] for p in B_pts], color="#0D47A1", s=70, marker="s", zorder=5, label=r"Part $B$ ($|B|=4$)")
    ax2.set_title(r"Verified Optimal Zarankiewicz Drawing $K_{5,4}$ ($\mathrm{cr}=8$)")
    ax2.set_xlabel("x"); ax2.set_ylabel("y")
    ax2.legend(loc="upper right", frameon=True, fontsize=8.5)
    ax2.grid(True, alpha=0.2)

    fig.tight_layout()
    fig.savefig(paper_dir / "fig3_realizability_and_drawings.png", dpi=300)
    plt.close(fig)
    print("Generated 3 300-DPI figures successfully!", flush=True)


if __name__ == "__main__":
    main()
