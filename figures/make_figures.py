"""Generate publication-quality vector figures using mpmath high-precision evaluations.

Author: Lluis Eriksson
License: MIT
"""

from __future__ import annotations

import os
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

mp.mp.dps = 40


def make_fig1_optimal_axis_landscapes(out_path: str) -> None:
    """Figure 1: Vidal functional C_n(rho) across polar angle alpha on S^2 for Classes I, II, III, V."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1), dpi=300)

    # Panel (a): Class III pure states |psi> = cos(th)|00> + sin(th)|11> along yz-great circle n=(0, cos a, sin a)
    alphas_deg = [mp.mpf(-90) + mp.mpf(180) * i / 360 for i in range(361)]
    alphas_rad = [a * mp.pi / 180 for a in alphas_deg]
    xs = [float(a) for a in alphas_deg]

    specs = [
        (mp.pi / 4, r"$\theta = \pi/4$ (Bell, $C=1$)", "#1b4f72", "-"),
        (mp.pi / 6, r"$\theta = \pi/6$ ($C=\sqrt{3}/2$, $|\sin\alpha|\leq 2-\sqrt{3}$)", "#b03a2e", "-"),
        (mp.pi / 10, r"$\theta = \pi/10$ ($C=\sin(\pi/5)$)", "#1e8449", "--"),
    ]
    for th, lbl, col, ls in specs:
        s = mp.sin(2 * th)
        c2 = mp.cos(2 * th)
        ys = []
        for al in alphas_rad:
            r = (1 + s) / 2 * mp.cos(al) ** 2
            an = c2 / 2 * mp.sin(al)
            rad = (1 - r) ** 2 - 4 * an**2
            if rad < 0:
                rad = mp.mpf(0)
            ys.append(float(r - mp.sqrt(rad)))
        ax1.plot(xs, ys, label=lbl, color=col, linestyle=ls, linewidth=1.8)
        if th < mp.pi / 4:
            al_end = float(mp.asin(mp.tan(mp.pi / 4 - th)) * 180 / mp.pi)
            ax1.scatter([-al_end, al_end], [float(s), float(s)], color=col, s=28, zorder=5)

    ax1.axhline(0, color="#666666", linewidth=0.8, linestyle=":")
    ax1.set_xlim(-90, 90)
    ax1.set_ylim(-1.05, 1.1)
    ax1.set_xlabel(r"Great-circle angle $\alpha$ in the $yz$-plane (degrees)")
    ax1.set_ylabel(r"Vidal functional $\mathcal{C}_{\mathbf{n}}(\rho)$")
    ax1.set_title(r"(a) Class III pure states: flat plateau on geodesic arc")
    ax1.legend(loc="lower center", fontsize=7.6, frameon=True)
    ax1.grid(True, alpha=0.25)

    # Panel (b): Comparison of Class II Jordan (p=3/5), Class I separable unclipped, and Class V filtered I_3/3
    thetas_deg = [mp.mpf(90) * i / 180 for i in range(181)]
    thetas_rad = [t * mp.pi / 180 for t in thetas_deg]
    xt = [float(t) for t in thetas_deg]

    p_J = mp.mpf(3) / 5
    y_J = []
    for t in thetas_rad:
        r = (1 - p_J) / 2 * mp.sin(t) ** 2 + p_J * mp.cos(t) ** 2
        an = (1 - p_J) / 2 * mp.cos(t)
        rad = (1 - r) ** 2 - 4 * an**2
        y_J.append(float(r - mp.sqrt(rad if rad > 0 else mp.mpf(0))))
    ax2.plot(xt, y_J, color="#1b4f72", linewidth=1.9, label=r"Class II Jordan ($p=3/5$, unique $\pm\mathbf{e}_z$)")

    y_sep = []
    for t in thetas_rad:
        r = mp.mpf("0.42") * mp.cos(t) ** 2 + mp.mpf("0.22") * mp.sin(t) ** 2
        y_sep.append(float(2 * r - 1))
    ax2.plot(xt, y_sep, color="#7d3c98", linewidth=1.8, linestyle="--",
             label=r"Class I separable ($\mu_1-\mu_2-\mu_3 = -0.16$)")

    y_cV = [float(-mp.mpf(4) / 21) for _ in thetas_rad]
    ax2.plot(xt, y_cV, color="#d35400", linewidth=1.8, linestyle="-.",
             label=r"Class V filtered $I_3/3$ (constant $-4/21$ on $S^2$)")

    ax2.axhline(0, color="#666666", linewidth=0.8, linestyle=":")
    ax2.set_xlim(0, 90)
    ax2.set_ylim(-0.7, 0.72)
    ax2.set_xlabel(r"Polar angle $\theta$ from optimal axis (degrees)")
    ax2.set_ylabel(r"Vidal functional $\mathcal{C}_{\mathbf{n}}(\rho)$")
    ax2.set_title(r"(b) Unique cusp (Class II), unclipped negative max, and Class V")
    ax2.legend(loc="lower left", fontsize=7.6, frameon=True)
    ax2.grid(True, alpha=0.25)

    plt.tight_layout()
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_fig2_pi_phase_diagram(out_path: str) -> None:
    """Figure 2: Permutation-invariant N-qubit states (Theorem 5): singlet breakdown and Werner false positives."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0), dpi=300)

    Ns = list(range(2, 17))
    c_true = [float(mp.mpf(2) / (n * (n - 1))) for n in Ns]
    c_uncorr = [float(mp.mpf(2) / n) for n in Ns]
    c_trip_clip = [0.0 for _ in Ns]

    ax1.plot(Ns, c_uncorr, "o--", color="#b03a2e", linewidth=1.7, markersize=4.5,
             label=r"Uncorrected Vidal $\max_{\mathbf{n}}\mathcal{C}_{\mathbf{n}} = 2/N$")
    ax1.plot(Ns, c_true, "s-", color="#1b4f72", linewidth=1.9, markersize=4.5,
             label=r"Exact concurrence $C(\rho_{12}^{(N)}) = 2/(N(N-1))$")
    ax1.plot(Ns, c_trip_clip, "^:", color="#1e8449", linewidth=1.6, markersize=4.5,
             label=r"Triplet-corrected $\max(0, \max_{\mathbf{n}}\mathcal{C}_{\mathbf{n}}-2p_s) = 0$")
    ax1.set_xlabel(r"Number of qubits $N$")
    ax1.set_ylabel(r"Value")
    ax1.set_title(r"(a) Singlet-dominated family $\varrho^{(N)}$ ($N \geq 2$)")
    ax1.set_xlim(1.5, 16.5)
    ax1.set_ylim(-0.05, 1.08)
    ax1.legend(loc="upper right", fontsize=7.6, frameon=True)
    ax1.grid(True, alpha=0.25)

    ps_vals = [mp.mpf(i) / 200 for i in range(201)]
    xp = [float(p) for p in ps_vals]
    y_true = [float(max(mp.mpf(0), 2 * p - 1)) for p in ps_vals]
    y_uncorr = [float(max(mp.mpf(0), (4 * p - 1) / 3)) for p in ps_vals]
    y_trip = [float(max(mp.mpf(0), -(1 + 2 * p) / 3)) for p in ps_vals]

    ax2.axvspan(0.25, 0.5, color="#f9e79f", alpha=0.55, label=r"False-positive zone ($1/4 < p_s \leq 1/2$)")
    ax2.plot(xp, y_uncorr, "--", color="#b03a2e", linewidth=1.8,
             label=r"Uncorrected $\max(0, \max_{\mathbf{n}}\mathcal{C}_{\mathbf{n}}) = \max(0, (4p_s-1)/3)$")
    ax2.plot(xp, y_true, "-", color="#1b4f72", linewidth=2.0,
             label=r"Exact Werner concurrence $\max(0, 2p_s - 1)$")
    ax2.plot(xp, y_trip, ":", color="#1e8449", linewidth=1.6,
             label=r"Triplet-corrected branch ($0$)")
    ax2.set_xlabel(r"Singlet weight $p_s = \langle\psi^-|\rho_{12}|\psi^-\rangle$")
    ax2.set_ylabel(r"Value")
    ax2.set_title(r"(b) Werner false-positive zone for uncorrected Vidal formula")
    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(-0.04, 1.05)
    ax2.legend(loc="upper left", fontsize=7.2, frameon=True)
    ax2.grid(True, alpha=0.25)

    plt.tight_layout()
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    fig_dir = os.path.dirname(os.path.abspath(__file__))
    make_fig1_optimal_axis_landscapes(os.path.join(fig_dir, "fig1_optimal_axis_loci.pdf"))
    make_fig2_pi_phase_diagram(os.path.join(fig_dir, "fig2_pi_phase_diagram.pdf"))
    print("FIGURES_GENERATED_OK")


if __name__ == "__main__":
    main()
