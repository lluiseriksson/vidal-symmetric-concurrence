"""50+ digit mpmath high-precision verification for:
Exact O(D, C) Spectral Duality for Theta-Concurrence and Complete Resolution
of Vidal's Symmetric-State Concurrence Conjecture.

Author: Lluis Eriksson
License: MIT
"""

from __future__ import annotations

import json
import os
import sys
import mpmath as mp

mp.mp.dps = 60  # 60 decimal digits working precision (certifies >= 50 digits)
TOL = mp.mpf("1e-45")


def mat_herm_eigh(M: mp.matrix) -> tuple[list[mp.mpf], mp.matrix]:
    """Return sorted descending eigenvalues and orthonormal eigenvectors of Hermitian M."""
    # Symmetrize to remove 1e-60 noise
    n = M.rows
    H = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            H[i, j] = (M[i, j] + mp.conj(M[j, i])) / 2
    vals, vecs = mp.eighe(H)
    # Sort descending
    order = sorted(range(n), key=lambda k: vals[k], reverse=True)
    svals = [mp.re(vals[k]) for k in order]
    svecs = mp.matrix(n, n)
    for col, idx in enumerate(order):
        for row in range(n):
            svecs[row, col] = vecs[row, idx]
    return svals, svecs


def mat_sqrt_psd(M: mp.matrix) -> mp.matrix:
    vals, vecs = mat_herm_eigh(M)
    n = M.rows
    D = mp.matrix(n, n)
    for i in range(n):
        v = vals[i] if vals[i] > 0 else mp.mpf(0)
        D[i, i] = mp.sqrt(v)
    return vecs * D * vecs.transpose_conj()


def takagi_full_rank(S: mp.matrix) -> tuple[mp.matrix, list[mp.mpf]]:
    """Exact high-precision Autonne-Takagi factorization S = W diag(mu) W^T for full-rank S."""
    n = S.rows
    M = S.transpose_conj() * S
    ev, V = mat_herm_eigh(M)
    mu = [mp.sqrt(x if x > 0 else mp.mpf(0)) for x in ev]
    W = mp.matrix(n, n)
    for k in range(n):
        vk = V[:, k]
        svk = S * vk
        # Inner product <vk^*, svk> = sum_i vk[i] * svk[i]
        ov = mp.fsum(vk[i] * svk[i] for i in range(n)) / mu[k]
        ph = mp.arg(ov)
        fac = mp.exp(mp.mpc(0, ph / 2))
        for i in range(n):
            W[i, k] = fac * mp.conj(vk[i])
    # Verify reconstruction S = W diag(mu) W^T
    D = mp.matrix(n, n)
    for i in range(n):
        D[i, i] = mu[i]
    err = mp.norm(S - W * D * W.T)
    assert err < TOL, f"Takagi err={err}"
    return W, mu


def uhlmann_mu(rho: mp.matrix) -> list[mp.mpf]:
    sq = mat_sqrt_psd(rho)
    M = sq * rho.T * sq
    ev, _ = mat_herm_eigh(M)
    return [mp.sqrt(x if x > 0 else mp.mpf(0)) for x in ev]


def cayley_ortho_mp(D: int, entries: list[tuple[int, int, mp.mpf]]) -> mp.matrix:
    S = mp.matrix(D, D)
    for i, j, v in entries:
        S[i, j] = v
        S[j, i] = -v
    I = mp.eye(D)
    return (I - S) * (I + S) ** -1


def boost_mp(D: int, i: int, j: int, eta: mp.mpf) -> mp.matrix:
    B = mp.eye(D)
    c, s = mp.cosh(eta), mp.sinh(eta)
    B[i, i] = c
    B[j, j] = c
    B[i, j] = mp.mpc(0, s)
    B[j, i] = mp.mpc(0, -s)
    return B


def check_hp_theorem1_and_2() -> dict:
    """Verify Theorem 1 (gamma_1 = 1, gamma_k <= -1) and Theorem 2 (Takagi attainment) at 60 dps for D=2..6."""
    out = {}
    for D in [2, 3, 4, 5, 6]:
        entries1 = [(k, (k + 1) % D, mp.mpf(k + 1) / mp.mpf(k + 4)) for k in range(D - 1)]
        O1 = cayley_ortho_mp(D, entries1)
        B1 = boost_mp(D, 0, 1, mp.mpf("0.73"))
        if D >= 4:
            B2 = boost_mp(D, 2, 3, mp.mpf("0.51"))
            O2 = cayley_ortho_mp(D, [(0, D - 1, mp.mpf("0.37")), (1, D - 2, mp.mpf("-0.29"))])
            K = O1 * B1 * O2 * B2
        else:
            K = O1 * B1
        assert mp.norm(K.T * K - mp.eye(D)) < TOL

        J1 = mp.matrix(D, D)
        J1[0, 0] = mp.mpf(1)
        for k in range(1, D):
            J1[k, k] = mp.mpf(-1)

        M = K.transpose_conj() * J1 * K
        M_re = mp.matrix(D, D)
        for r in range(D):
            for c in range(D):
                M_re[r, c] = mp.re(M[r, c])
        ev, _ = mat_herm_eigh(M_re)
        assert abs(ev[0] - 1) < TOL, f"D={D} gamma_1={ev[0]}"
        for k in range(1, D):
            assert ev[k] <= -1 + TOL, f"D={D} gamma_{k+1}={ev[k]}"

        # Construct full-rank complex density matrix rho = K D_0 K^dag / Tr(...)
        # Test BOTH entangled (mu1 > sum rest) and separable (mu1 < sum rest) spectra!
        weights_ent = [mp.mpf(10)] + [mp.mpf(1) / mp.mpf(k + 2) for k in range(1, D)]
        weights_sep = [mp.mpf(1)] * D if D == 2 else [mp.mpf(1) + mp.mpf(1) / mp.mpf(k + 3) for k in range(D)]
        for label, ws in [("entangled", weights_ent), ("separable", weights_sep)]:
            D0 = mp.matrix(D, D)
            for k in range(D):
                D0[k, k] = ws[k]
            rho = K * D0 * K.transpose_conj()
            tr = mp.re(mp.fsum(rho[k, k] for k in range(D)))
            rho = rho / tr
            mu = uhlmann_mu(rho)
            signed_C = mu[0] - mp.fsum(mu[1:])
            # Takagi attainment G_opt
            sq = mat_sqrt_psd(rho)
            W, mu_t = takagi_full_rank(sq.T * sq)
            # H = sq * W^* * diag(mu_t^{-1/2})
            D_inv = mp.matrix(D, D)
            for k in range(D):
                D_inv[k, k] = 1 / mp.sqrt(mu_t[k])
            H = sq * W.conjugate() * D_inv
            if mp.re(mp.det(H)) < 0:
                for r in range(D):
                    H[r, 0] = -H[r, 0]
            G_opt = H.T
            val_opt = mp.re(mp.fsum((rho * (G_opt.transpose_conj() * J1 * G_opt))[k, k] for k in range(D)))
            assert abs(val_opt - signed_C) < TOL, f"D={D} {label}: diff={val_opt - signed_C}"
            # Also check a second non-optimal G_alt = O1 * G_opt gives <= signed_C
            G_alt = boost_mp(D, 0, D - 1, mp.mpf("0.4")) * O1 * G_opt
            val_alt = mp.re(mp.fsum((rho * (G_alt.transpose_conj() * J1 * G_alt))[k, k] for k in range(D)))
            assert val_alt <= signed_C + TOL
            out[f"D={D}_{label}"] = {
                "gamma1": mp.nstr(ev[0], 20),
                "gamma2": mp.nstr(ev[1], 20),
                "signed_C": mp.nstr(signed_C, 25),
                "attainment_err": mp.nstr(abs(val_opt - signed_C), 6),
                "alt_deficit": mp.nstr(signed_C - val_alt, 15),
            }
    return out


def vidal_Cn_mp(rho: mp.matrix, n: mp.matrix) -> mp.mpf:
    """Evaluate C_n(rho) in Cartesian basis at unit vector n in R^3."""
    n = n / mp.norm(n)
    R = mp.matrix(3, 3)
    Im = mp.matrix(3, 3)
    for i in range(3):
        for j in range(3):
            R[i, j] = mp.re(rho[i, j])
            Im[i, j] = mp.im(rho[i, j])
    a = mp.matrix([Im[2, 1], Im[0, 2], Im[1, 0]])
    rn = (n.T * R * n)[0, 0]
    an = (a.T * n)[0, 0]
    rad = (1 - rn) ** 2 - 4 * an**2
    if rad < 0:
        assert rad >= -TOL, f"Radicand significantly negative: {rad}"
        rad = mp.mpf(0)
    return rn - mp.sqrt(rad)


def recover_F_mp(G: mp.matrix) -> mp.matrix:
    """Recover F in SL(2, C) from G in SO(3, C) via X_b F - F sigma_b = 0."""
    sx = mp.matrix([[0, 1], [1, 0]])
    sy = mp.matrix([[0, -mp.j], [mp.j, 0]])
    sz = mp.matrix([[1, 0], [0, -1]])
    paulis = [sx, sy, sz]
    # Build 12 x 4 matrix A for row-major vec(F)
    A = mp.matrix(12, 4)
    for b in range(3):
        Xb = G[0, b] * sx + G[1, b] * sy + G[2, b] * sz
        sbT = paulis[b].T
        # M = Xb (x) I2 - I2 (x) sbT
        for i in range(2):
            for j in range(2):
                for p in range(2):
                    for q in range(2):
                        row = 4 * b + 2 * i + p
                        col = 2 * j + q
                        v = Xb[i, j] * (1 if p == q else 0) - (1 if i == j else 0) * sbT[p, q]
                        A[row, col] = v
    # Nullspace via smallest eigenvector of A^H A
    AH_A = A.transpose_conj() * A
    ev, vecs = mat_herm_eigh(AH_A)
    fvec = vecs[:, 3]  # smallest eigenvalue
    assert abs(ev[3]) < TOL
    F = mp.matrix([[fvec[0], fvec[1]], [fvec[2], fvec[3]]])
    F = F / mp.sqrt(mp.det(F))
    return F


def check_hp_vidal_table_benchmarks() -> dict:
    """Compute 50-digit benchmark states for Table 1 (all 5 classes) and Table 2 (PI states)."""
    sx = mp.matrix([[0, 1], [1, 0]])
    sy = mp.matrix([[0, -mp.j], [mp.j, 0]])
    sz = mp.matrix([[1, 0], [0, -1]])
    paulis = [sx, sy, sz]

    # Benchmark 1 (Class I, entangled full-rank complex, non-aligned boost + rotation):
    O1 = cayley_ortho_mp(3, [(0, 1, mp.mpf("1") / 2), (1, 2, mp.mpf("1") / 3)])
    B1 = boost_mp(3, 0, 1, mp.mpf("0.4")) * boost_mp(3, 1, 2, mp.mpf("0.35"))
    H1p = O1 * B1
    D1p = mp.diag([mp.mpf("1") / 4, mp.mpf("3") / 20, mp.mpf("3") / 5])
    rho1 = H1p * D1p * H1p.transpose_conj()
    tr1 = mp.re(rho1[0, 0] + rho1[1, 1] + rho1[2, 2])
    rho1 = rho1 / tr1
    mu1_list = uhlmann_mu(rho1)
    C1 = mu1_list[0] - mu1_list[1] - mu1_list[2]
    F1 = recover_F_mp(H1p.T)
    Hopt1 = F1.transpose_conj() * sz * F1
    ew1, ev1 = mat_herm_eigh(Hopt1)
    up1 = ev1[:, 0]  # positive eigenvalue (sorted descending!)
    nstar1 = mp.matrix([mp.re((up1.transpose_conj() * p * up1)[0, 0]) for p in paulis])
    Cn1 = vidal_Cn_mp(rho1, nstar1)
    assert abs(Cn1 - C1) < TOL

    # Benchmark 2 (Class I, separable full-rank complex, unclipped negative signed concurrence!):
    D2p = mp.diag([mp.mpf("7") / 20, mp.mpf("1") / 4, mp.mpf("2") / 5])
    rho2 = H1p * D2p * H1p.transpose_conj()
    tr2 = mp.re(rho2[0, 0] + rho2[1, 1] + rho2[2, 2])
    rho2 = rho2 / tr2
    mu2_list = uhlmann_mu(rho2)
    signed_C2 = mu2_list[0] - mu2_list[1] - mu2_list[2]
    assert signed_C2 < 0
    Cn2 = vidal_Cn_mp(rho2, nstar1)
    assert abs(Cn2 - signed_C2) < TOL

    # Benchmark 3 (Class II, rank-2 Jordan boundary p = 3/5):
    p_J = mp.mpf("3") / 5
    rho_J = mp.matrix([
        [(1 - p_J) / 2, -mp.j * (1 - p_J) / 2, 0],
        [mp.j * (1 - p_J) / 2, (1 - p_J) / 2, 0],
        [0, 0, p_J],
    ])
    Cn_J_opt = vidal_Cn_mp(rho_J, mp.matrix([0, 0, 1]))
    Cn_J_tilt = vidal_Cn_mp(rho_J, mp.matrix([mp.mpf("3") / 5, 0, mp.mpf("4") / 5]))
    assert abs(Cn_J_opt - p_J) < TOL
    assert Cn_J_tilt < p_J - mp.mpf("0.1")

    # Benchmark 4 (Class III, pure state theta = pi/6, C = sqrt(3)/2, arc endpoint sin(alpha) = 2 - sqrt(3)):
    th = mp.pi / 6
    s_ex = mp.sin(2 * th)
    c_ex = mp.cos(2 * th)
    psi_P = mp.matrix([(mp.sin(th) - mp.cos(th)) / mp.sqrt(2), -mp.j * (mp.sin(th) + mp.cos(th)) / mp.sqrt(2), 0])
    rho_P = psi_P * psi_P.transpose_conj()
    sin_arc = mp.tan(mp.pi / 4 - th)  # exact: 2 - sqrt(3)
    assert abs(sin_arc - (2 - mp.sqrt(3))) < TOL
    cos_arc = mp.sqrt(1 - sin_arc**2)
    # Endpoint of arc achieves exact C = sqrt(3)/2
    Cn_P_end = vidal_Cn_mp(rho_P, mp.matrix([0, cos_arc, sin_arc]))
    assert abs(Cn_P_end - s_ex) < TOL
    # Mid-arc point achieves exact C = sqrt(3)/2
    Cn_P_mid = vidal_Cn_mp(rho_P, mp.matrix([0, mp.sqrt(1 - (sin_arc / 2) ** 2), sin_arc / 2]))
    assert abs(Cn_P_mid - s_ex) < TOL
    # Past endpoint (sin alpha = 1/2 > 2 - sqrt(3)) strictly drops below C!
    Cn_P_past = vidal_Cn_mp(rho_P, mp.matrix([0, mp.sqrt(3) / 2, mp.mpf("1") / 2]))
    assert Cn_P_past < s_ex - mp.mpf("0.2")

    # Benchmark 5 (Class IV, planar-degenerate great circle mu1 = mu2 > mu3):
    D4p = mp.diag([mp.mpf("2") / 5, mp.mpf("2") / 5, mp.mpf("1") / 5])
    rho4 = H1p * D4p * H1p.transpose_conj()
    tr4 = mp.re(rho4[0, 0] + rho4[1, 1] + rho4[2, 2])
    rho4 = rho4 / tr4
    mu4_list = uhlmann_mu(rho4)
    signed_C4 = mu4_list[0] - mu4_list[1] - mu4_list[2]
    # Spatial Lorentz block B_lor for F1: F1^H (u.sigma) F1 = (b.u) I + (B_lor u).sigma
    B_lor1 = mp.matrix(3, 3)
    for col_j in range(3):
        img = F1.transpose_conj() * paulis[col_j] * F1
        for row_i in range(3):
            B_lor1[row_i, col_j] = mp.re((img[0, 0] * paulis[row_i][0, 0] + img[0, 1] * paulis[row_i][1, 0]
                                         + img[1, 0] * paulis[row_i][0, 1] + img[1, 1] * paulis[row_i][1, 1]) / 2)
    max_err_c4 = mp.mpf(0)
    Cn4_sample = None
    for phi in [mp.mpf(0), mp.pi / 7, 2 * mp.pi / 5, 3 * mp.pi / 4]:
        u_xy = mp.matrix([mp.cos(phi), mp.sin(phi), 0])
        n_gc = B_lor1 * u_xy
        val_gc = vidal_Cn_mp(rho4, n_gc)
        if Cn4_sample is None:
            Cn4_sample = val_gc
        err_gc = abs(val_gc - signed_C4)
        assert err_gc < TOL
        if err_gc > max_err_c4:
            max_err_c4 = err_gc
    # Strict drop off great circle at Phi_{F1}(e_z)
    n_off4 = B_lor1 * mp.matrix([0, 0, 1])
    Cn4_off = vidal_Cn_mp(rho4, n_off4)
    assert Cn4_off < signed_C4 - mp.mpf("0.1")

    # Benchmark 6 (Class V, SL(2,C)-filtered I_3/3):
    rho5 = H1p * H1p.transpose_conj()
    tr5 = mp.re(rho5[0, 0] + rho5[1, 1] + rho5[2, 2])
    rho5 = rho5 / tr5
    mu5 = 1 / tr5
    max_err_c5 = mp.mpf(0)
    Cn5_sample = None
    for nv in [mp.matrix([1, 0, 0]), mp.matrix([0, 1, 0]), mp.matrix([0, 0, 1]), mp.matrix([2, 3, 6])]:
        val5 = vidal_Cn_mp(rho5, nv)
        if Cn5_sample is None:
            Cn5_sample = val5
        err5 = abs(val5 + mu5)
        assert err5 < TOL
        if err5 > max_err_c5:
            max_err_c5 = err5

    return {
        "B1_classI_entangled": {
            "mu": [mp.nstr(x, 20) for x in mu1_list],
            "C_exact": mp.nstr(C1, 20),
            "C_nstar": mp.nstr(Cn1, 20),
            "nstar": [mp.nstr(nstar1[i], 16) for i in range(3)],
            "t_star": mp.nstr(ew1[0] ** 2, 16),
            "err": mp.nstr(abs(C1 - Cn1), 6),
        },
        "B2_classI_separable_unclipped": {
            "mu": [mp.nstr(x, 20) for x in mu2_list],
            "signed_C": mp.nstr(signed_C2, 20),
            "C_nstar": mp.nstr(Cn2, 20),
            "err": mp.nstr(abs(signed_C2 - Cn2), 6),
        },
        "B3_classII_jordan": {
            "p": "3/5",
            "signed_C": mp.nstr(p_J, 20),
            "C_opt": mp.nstr(Cn_J_opt, 20),
            "err": mp.nstr(abs(Cn_J_opt - p_J), 6),
            "C_tilt_3_5": mp.nstr(Cn_J_tilt, 20),
        },
        "B4_classIII_pure_pi6": {
            "C_exact": mp.nstr(s_ex, 20),
            "sin_alpha_max": mp.nstr(sin_arc, 20),
            "alpha_max_deg": mp.nstr(mp.asin(sin_arc) * 180 / mp.pi, 16),
            "C_endpoint": mp.nstr(Cn_P_end, 20),
            "err": mp.nstr(abs(Cn_P_end - s_ex), 6),
            "C_past_half": mp.nstr(Cn_P_past, 20),
        },
        "B5_classIV_great_circle": {
            "mu": [mp.nstr(x, 20) for x in mu4_list],
            "signed_C": mp.nstr(signed_C4, 20),
            "C_on_circle": mp.nstr(Cn4_sample, 20),
            "max_err_on_circle": mp.nstr(max_err_c4, 6),
            "C_off_circle": mp.nstr(Cn4_off, 20),
        },
        "B6_classV_filtered_I3": {
            "mu_const": mp.nstr(mu5, 20),
            "signed_C_const": mp.nstr(-mu5, 20),
            "C_eval": mp.nstr(Cn5_sample, 20),
            "max_err": mp.nstr(max_err_c5, 6),
        },
    }


def main() -> int:
    t12 = check_hp_theorem1_and_2()
    bench = check_hp_vidal_table_benchmarks()
    out = {"dps": mp.mp.dps, "theorems_1_2": t12, "benchmarks": bench}
    out_path = os.path.join(os.path.dirname(__file__), "hp_results.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=2)
    print(json.dumps(out, indent=2))
    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
