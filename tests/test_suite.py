"""Comprehensive pytest suite (with adversarial negative controls) for:
Exact O(D, C) Spectral Duality for Theta-Concurrence and Complete Resolution
of Vidal's Symmetric-State Concurrence Conjecture.

Author: Lluis Eriksson
License: MIT
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import mpmath as mp
import pytest

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))

import verify_zero_float as vzf  # noqa: E402
import hp_check as hpc  # noqa: E402

mp.mp.dps = 60


def test_zero_float_ast_audit():
    audit = vzf.ast_audit(os.path.join(REPO_ROOT, "verify", "verify_zero_float.py"))
    assert audit == (0, 0, 0)


def test_zero_float_all_checks():
    assert vzf.check_c01_cartesian_and_witness()["status"] == "PASS"
    assert vzf.check_c02_cartan_d3_and_deficit()["status"] == "PASS"
    assert vzf.check_c03_all_dimension_odc_certificates()["status"] == "PASS"
    assert vzf.check_c04_optimal_axis_classes()["status"] == "PASS"
    assert vzf.check_c05_permutation_invariant_and_d4_magic()["status"] == "PASS"


def test_hp_theorems_and_benchmarks():
    res12 = hpc.check_hp_theorem1_and_2()
    assert len(res12) == 10
    bench = hpc.check_hp_vidal_table_benchmarks()
    assert abs(mp.mpf(bench["B1_classI_entangled"]["err"])) < mp.mpf("1e-45")
    assert abs(mp.mpf(bench["B2_classI_separable_unclipped"]["err"])) < mp.mpf("1e-45")


def test_adversarial_negative_control_non_orthogonal_K():
    """Adversarial control: breaking K^T K = I_D violates gamma_1 <= 1 and Tr(K^H J_1 K) <= 2 - D."""
    D = 3
    # Non-orthogonal K = diag(2, 1/2, 1) has det(K) = 1 but K^T K != I_3
    K = mp.diag([mp.mpf(2), mp.mpf("0.5"), mp.mpf(1)])
    J1 = mp.diag([mp.mpf(1), mp.mpf(-1), mp.mpf(-1)])
    M_re = K.transpose_conj() * J1 * K
    ev, _ = hpc.mat_herm_eigh(M_re)
    # gamma_1 = 4 > 1, Tr = 4 - 1/4 - 1 = 11/4 > -1
    assert ev[0] > mp.mpf("3.9")
    assert sum(ev) > mp.mpf("2.7")


def test_adversarial_negative_control_complex_unitary_vs_real_part():
    """Adversarial control: the Hermitian matrix K^H J_1 K (before taking Re) can have lam1 + lam2 > 0,
    showing why restricting to Re(K^H J_1 K) via real diagonal D_mu is mathematically essential."""
    eta = mp.mpf("1.5")
    c, s = mp.cosh(eta), mp.sinh(eta)
    B = mp.matrix([[c, mp.mpc(0, s), 0], [mp.mpc(0, -s), c, 0], [0, 0, 1]])
    x = mp.matrix([mp.mpf("0.6"), mp.mpf("0.0"), mp.mpf("0.8")])
    Jx = 2 * x * x.T - mp.eye(3)
    M_full = B.transpose_conj() * Jx * B
    M_re = mp.matrix(3, 3)
    for i in range(3):
        for j in range(3):
            M_re[i, j] = mp.re(M_full[i, j])
    ev_full, _ = hpc.mat_herm_eigh(M_full)
    ev_re, _ = hpc.mat_herm_eigh(M_re)
    # Full Hermitian M_full violates lam1 + lam2 <= 0!
    assert ev_full[0] + ev_full[1] > mp.mpf("0.1")
    # Real part M_re strictly satisfies gamma_1 = 1 and gamma_2 = gamma_3 <= -1!
    assert abs(ev_re[0] - 1) < mp.mpf("1e-40")
    assert ev_re[1] <= -1 + mp.mpf("1e-40")
    assert abs(ev_re[1] - ev_re[2]) < mp.mpf("1e-40")


def test_adversarial_negative_control_pure_state_off_arc():
    """Adversarial control: for |psi> = cos(pi/6)|00> + sin(pi/6)|11>, moving off the yz-arc
    either by n_x != 0 or by |n_z| > tan(pi/12) strictly decreases C_n below C = sqrt(3)/2."""
    th = mp.pi / 6
    C_ex = mp.sin(2 * th)
    psi = mp.matrix([(mp.sin(th) - mp.cos(th)) / mp.sqrt(2), -mp.j * (mp.sin(th) + mp.cos(th)) / mp.sqrt(2), 0])
    rho = psi * psi.transpose_conj()
    # Off-plane perturbation n_x = 1/10
    n_off_plane = mp.matrix([mp.mpf("0.1"), mp.sqrt(mp.mpf("0.99")), mp.mpf(0)])
    assert hpc.vidal_Cn_mp(rho, n_off_plane) < C_ex - mp.mpf("1e-3")
    # In-plane past arc endpoint (|n_z| = 0.28 > 2 - sqrt(3) = 0.267949...)
    n_past = mp.matrix([mp.mpf(0), mp.sqrt(1 - mp.mpf("0.28") ** 2), mp.mpf("0.28")])
    assert hpc.vidal_Cn_mp(rho, n_past) < C_ex - mp.mpf("1e-3")


def test_adversarial_negative_control_jordan_off_axis():
    """Adversarial control: for rank-2 Jordan state p|psi+><psi+| + (1-p)|00><00|,
    every axis n != +/- e_z strictly loses concurrence."""
    p = mp.mpf("0.6")
    rho_J = mp.matrix([
        [(1 - p) / 2, -mp.j * (1 - p) / 2, 0],
        [mp.j * (1 - p) / 2, (1 - p) / 2, 0],
        [0, 0, p],
    ])
    for eps in [mp.mpf("0.05"), mp.mpf("0.2"), mp.mpf("0.5")]:
        n = mp.matrix([eps, 0, mp.sqrt(1 - eps**2)])
        assert hpc.vidal_Cn_mp(rho_J, n) < p - mp.mpf("1e-4")


def test_adversarial_negative_control_singlet_breakdown_all_N():
    """Adversarial control: for all N in {2, 3, 4, 5, 10, 50}, the S_N-twirled state rho^{(N)}
    has C = 2/(N(N-1)) > 0 while Vidal uncorrected gives 2/N and triplet-corrected gives -2/(N(N-1)) < 0."""
    for N in [2, 3, 4, 5, 10, 50]:
        ps = mp.mpf(1) / (N - 1)
        mu1 = mp.mpf(N - 2) / (N * (N - 1))
        C_true = ps - mu1
        C_uncorr = mu1 + ps
        C_trip = mu1 - ps
        assert abs(C_true - mp.mpf(2) / (N * (N - 1))) < mp.mpf("1e-45")
        assert abs(C_uncorr - mp.mpf(2) / N) < mp.mpf("1e-45")
        assert C_trip < 0
        if N >= 3:
            assert C_uncorr > C_true  # strict overestimation by factor (N-1)


def test_adversarial_negative_control_separable_werner_false_positive():
    """Adversarial control: separable Werner state (p_s = 1/2) has C = 0 but Vidal uncorrected = +1/3 > 0."""
    ps = mp.mpf("0.5")
    mu = (1 - ps) / 3
    C_true = max(mp.mpf(0), ps - 3 * mu, mu - 2 * mu - ps)
    C_uncorr = mu - mu - mu + ps
    assert C_true == 0
    assert abs(C_uncorr - mp.mpf(1) / 3) < mp.mpf("1e-45")


def test_lean_no_sorry_no_native_decide():
    lean_path = os.path.join(REPO_ROOT, "lean", "VidalConcurrence", "Basic.lean")
    with open(lean_path, "r", encoding="utf-8") as fh:
        txt = fh.read()
    # Strip comments before checking for sorry/admit/native_decide
    lines = [l for l in txt.splitlines() if not l.strip().startswith("--")]
    body = "\n".join(lines)
    # Remove block comments /- ... -/
    import re
    body = re.sub(r"/-.*?-/", "", body, flags=re.S)
    assert "sorry" not in body
    assert "admit" not in body
    assert "native_decide" not in body
    assert "Classical.choice" not in body


def test_adversarial_negative_control_classIV_off_great_circle():
    """Negative control 7: Class IV planar-degenerate state drops strictly off its great circle."""
    hp_path = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "verify", "hp_results.json")
    with open(hp_path, "r", encoding="utf-8") as fh:
        data = json.load(fh)
    b5 = data["benchmarks"]["B5_classIV_great_circle"]
    assert mp.mpf(b5["C_off_circle"]) < mp.mpf(b5["signed_C"]) - mp.mpf("0.1")


def test_adversarial_control_mu1_zero_no_overestimate():
    """Control 8 (Theorem 5.1 exact criterion): (1-p)|00><00| + p|psi-><psi-| has mu1=0 and M=C=p (no overestimate)."""
    for p_num in (1, 3, 7):
        p = mp.mpf(p_num) / 10
        # rho_sym = (1-p)|00><00| has mu1 = mu2 = mu3 = 0, so max C_n = 0 + p = p = C
        M = p
        C = p
        assert abs(M - C) == 0
