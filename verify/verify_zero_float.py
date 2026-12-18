"""Zero-float exact symbolic and rational verifier for:
Exact O(D, C) Spectral Duality for Theta-Concurrence and Complete Resolution
of Vidal's Symmetric-State Concurrence Conjecture.

Author: Lluis Eriksson
License: MIT

Strict AST=(0, 0, 0) audit:
  - 0 floating-point literals (ast.Constant of type float or complex)
  - 0 calls to float()/complex()/np.*/math.*/scipy.*
  - 0 imports of numpy/scipy/math/mpmath/cmath
"""

from __future__ import annotations

import ast
import json
import os
import sys
from fractions import Fraction
import sympy as sp


FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "mpmath", "decimal"}
FORBIDDEN_CALLS = {"float", "complex", "evalf", "N"}


def ast_audit(path: str) -> tuple[int, int, int]:
    """Return (float_literals, forbidden_imports, forbidden_calls)."""
    with open(path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=path)
    float_lits = 0
    bad_imports = 0
    bad_calls = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                bad_imports += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                bad_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                bad_calls += 1
    return (float_lits, bad_imports, bad_calls)


def check_c01_cartesian_and_witness() -> dict:
    """C01: Exact Cartesian basis U_cart, spin-flip Y = I_3, and -H_{n,t} (x) H_{n,t} identity."""
    I = sp.I
    s2 = sp.sqrt(2)
    U_cart = sp.Matrix([
        [-1 / s2, I / s2, 0],
        [0, 0, 1 / s2],
        [0, 0, 1 / s2],
        [1 / s2, I / s2, 0],
    ])
    sx = sp.Matrix([[0, 1], [1, 0]])
    sy = sp.Matrix([[0, -I], [I, 0]])
    sz = sp.Matrix([[1, 0], [0, -1]])
    syy = sp.kronecker_product(sy, sy)
    szz = sp.kronecker_product(sz, sz)

    # 1. Orthonormality of U_cart
    assert sp.simplify(U_cart.H * U_cart - sp.eye(3)) == sp.zeros(3)
    # 2. Spin-flip in Cartesian basis is literally I_3
    Y_cart = sp.simplify(U_cart.H * syy * U_cart.conjugate())
    assert Y_cart == sp.eye(3)
    # 3. Restriction of -sigma_z (x) sigma_z to Sym^2(C^2) is diag(-1, -1, +1)
    J_cart = sp.simplify(U_cart.H * (-szz) * U_cart)
    assert J_cart == sp.diag(-1, -1, 1)

    # 4. General symbolic F in SL(2, C) maps to G in SO(3, C) with G^T G = I_3 and det(G) = 1
    a, b, c, d = sp.symbols("a b c d")
    # Parametrize SL(2, C) with a != 0: d = (1 + b*c)/a
    F = sp.Matrix([[a, b], [c, (1 + b * c) / a]])
    assert sp.simplify(F.det() - 1) == 0
    G = sp.simplify(U_cart.H * sp.kronecker_product(F, F) * U_cart)
    assert sp.simplify(G.T * G - sp.eye(3)) == sp.zeros(3)
    assert sp.simplify(G.det() - 1) == 0

    # 5. Exact identity for H_{e_z, t} = diag(sqrt(t), -1/sqrt(t))
    t = sp.symbols("t", positive=True)
    H_zt = sp.diag(sp.sqrt(t), -1 / sp.sqrt(t))
    assert sp.simplify(H_zt.det() + 1) == 0
    W_zt = sp.simplify(-sp.kronecker_product(H_zt, H_zt))
    # In triplet basis |00>, (|01>+|10>)/sqrt(2), |11>:
    B_trip = sp.Matrix([
        [1, 0, 0],
        [0, 1 / s2, 0],
        [0, 1 / s2, 0],
        [0, 0, 1],
    ])
    W_trip = sp.simplify(B_trip.H * W_zt * B_trip)
    assert W_trip == sp.diag(-t, 1, -1 / t)

    # 6. Exact Vidal N-cancellation identity
    N = sp.symbols("N", integer=True, positive=True)
    s2_exp, s1_exp = sp.symbols("s2_exp s1_exp", real=True)
    Sn2 = N / sp.Integer(4) + N * (N - 1) * s2_exp / sp.Integer(4)
    Sn1 = N * s1_exp / sp.Integer(2)
    assert sp.simplify(N**2 - 4 * Sn2 - N * (N - 1) * (1 - s2_exp)) == 0
    assert sp.simplify(N * (N - 2) + 4 * Sn2 - N * (N - 1) * (1 + s2_exp)) == 0
    assert sp.simplify(4 * (N - 1) * Sn1 - 2 * N * (N - 1) * s1_exp) == 0

    # 7. Exact axial-vector / Bloch-vector sign convention: 2*a_l = Tr(rho (sigma_l x I_2))
    # where A = Im(rho_cart) satisfies A_{jk} = -eps_{jkl} a_l, i.e., a = (A_{32}, A_{13}, A_{21})^T
    r11, r22, r33, r12, r13, r23, ax, ay, az = sp.symbols("r11 r22 r33 r12 r13 r23 ax ay az", real=True)
    R_sym = sp.Matrix([[r11, r12, r13], [r12, r22, r23], [r13, r23, r33]])
    A_sym = sp.Matrix([[0, -az, ay], [az, 0, -ax], [-ay, ax, 0]])
    rho_gen = U_cart * (R_sym + sp.I * A_sym) * U_cart.H
    for comp, pauli_mat in zip((ax, ay, az), (sx, sy, sz)):
        bloch_comp = sp.simplify(sp.trace(rho_gen * sp.kronecker_product(pauli_mat, sp.eye(2))))
        assert sp.simplify(bloch_comp - 2 * comp) == 0

    return {"status": "PASS", "checks": 7}


def check_c02_cartan_d3_and_deficit() -> dict:
    """C02: Exact D=3 Cartan real-part spectrum {+1, -(1+delta), -(1+delta)} and SOS deficit."""
    c, s, ct, st = sp.symbols("c s ct st", real=True)
    # Use c^2 - s^2 = 1 and ct^2 + st^2 = 1 via substitution
    B = sp.Matrix([
        [c, sp.I * s, 0],
        [-sp.I * s, c, 0],
        [0, 0, 1],
    ])
    # Verify B^T B = diag(c^2-s^2, c^2-s^2, 1)
    btb = sp.expand(B.T * B)
    assert btb.subs(c**2, 1 + s**2) == sp.eye(3)

    x = sp.Matrix([st, 0, ct])
    Jx = 2 * x * x.T - sp.eye(3)
    M = sp.expand(B.H * Jx * B)
    M_re = M.applyfunc(sp.re)

    # Verify block diagonal structure
    assert sp.simplify(M_re[0, 1]) == 0
    assert sp.simplify(M_re[1, 0]) == 0
    assert sp.simplify(M_re[1, 2]) == 0
    assert sp.simplify(M_re[2, 1]) == 0

    # Verify (2,2) eigenvalue equals -(1 + 2*s^2*ct^2)
    delta = 2 * s**2 * ct**2
    e22 = sp.simplify((M_re[1, 1] + 1 + delta).subs({c**2: 1 + s**2, st**2: 1 - ct**2}))
    assert e22 == 0

    # Verify 2x2 block P has det(P - I_2) == 0 and Tr(P) == -delta
    P = sp.Matrix([[M_re[0, 0], M_re[0, 2]], [M_re[2, 0], M_re[2, 2]]])
    det_PmI = sp.simplify((P - sp.eye(2)).det().subs({c**2: 1 + s**2, st**2: 1 - ct**2}))
    assert det_PmI == 0
    tr_P = sp.simplify((P.trace() + delta).subs({c**2: 1 + s**2, st**2: 1 - ct**2}))
    assert tr_P == 0

    # Verify characteristic polynomial of M_re is (lam - 1)*(lam + 1 + delta)^2
    lam = sp.symbols("lam")
    charpoly = sp.expand((lam * sp.eye(3) - M_re).det().subs({c**2: 1 + s**2, st**2: 1 - ct**2}))
    target_poly = sp.expand((lam - 1) * (lam + 1 + delta) ** 2)
    assert sp.simplify(charpoly - target_poly) == 0

    # Verify exact SOS deficit identity for all mu1, mu2, mu3, dlt, u1, u2, u3
    mu1, mu2, mu3, dlt, u1, u2, u3 = sp.symbols("mu1 mu2 mu3 dlt u1 u2 u3", real=True)
    lhs = (2 + dlt) * (mu1 * u1**2 + mu2 * u2**2 + mu3 * u3**2) - (1 + dlt) * (mu1 + mu2 + mu3)
    rhs = (mu1 - mu2 - mu3) - (2 + dlt) * ((mu1 - mu2) * u2**2 + (mu1 - mu3) * u3**2) - dlt * (mu2 + mu3)
    diff = sp.simplify((lhs - rhs).subs(u1**2, 1 - u2**2 - u3**2))
    assert diff == 0

    # Verify D=2 exact spectrum {+1, -1} for arbitrary O(2, C)
    B2 = sp.Matrix([[c, sp.I * s], [-sp.I * s, c]])
    x2 = sp.Matrix([st, ct])
    Jx2 = 2 * x2 * x2.T - sp.eye(2)
    M2 = sp.expand(B2.H * Jx2 * B2).applyfunc(sp.re)
    cp2 = sp.expand((lam * sp.eye(2) - M2).det().subs({c**2: 1 + s**2, st**2: 1 - ct**2}))
    assert sp.simplify(cp2 - (lam**2 - 1)) == 0

    # 9. Rational Remark 2.1 counterexample: c=5/3, s=4/3, x=(3/5, 0, 4/5)
    c_r, s_r = sp.Rational(5, 3), sp.Rational(4, 3)
    B_r = sp.Matrix([[c_r, sp.I * s_r, 0], [-sp.I * s_r, c_r, 0], [0, 0, 1]])
    x_r = sp.Matrix([sp.Rational(3, 5), 0, sp.Rational(4, 5)])
    Jx_r = 2 * x_r * x_r.T - sp.eye(3)
    H_r = sp.simplify(B_r.H * Jx_r * B_r)
    lam_r = sp.symbols("lam_r")
    cp_r = sp.expand(H_r.charpoly(lam_r).as_expr())
    exp_cp_r = sp.expand((lam_r - 1) * (225 * lam_r**2 + 1474 * lam_r + 225) / 225)
    assert sp.simplify(cp_r - exp_cp_r) == 0
    q_poly = lambda v: 225 * v**2 + 1474 * v + 225
    assert q_poly(sp.Rational(-1, 2)) < 0 and q_poly(0) > 0
    assert 2 * s_r**2 * (sp.Rational(4, 5)) ** 2 == sp.Rational(512, 225)

    return {"status": "PASS", "checks": 9}


def rational_cayley_ortho(D: int, seed_entries: list[tuple[int, int, Fraction]]) -> sp.Matrix:
    """Construct exact rational O in SO(D, Q) via Cayley transform (I-S)(I+S)^{-1}."""
    S = sp.zeros(D)
    for i, j, val in seed_entries:
        q = sp.Rational(val.numerator, val.denominator)
        S[i, j] = q
        S[j, i] = -q
    I_D = sp.eye(D)
    O = (I_D - S) * (I_D + S).inv()
    assert O.T * O == I_D
    assert O.det() == 1
    return O


def rational_boost(D: int, i: int, j: int, p: int, q: int) -> sp.Matrix:
    """Exact rational complex orthogonal boost in plane (i,j): c=(p^2+q^2)/(p^2-q^2), s=2pq/(p^2-q^2)."""
    c = sp.Rational(p * p + q * q, p * p - q * q)
    s = sp.Rational(2 * p * q, p * p - q * q)
    assert c**2 - s**2 == 1
    B = sp.eye(D)
    B[i, i] = c
    B[j, j] = c
    B[i, j] = sp.I * s
    B[j, i] = -sp.I * s
    assert B.T * B == sp.eye(D)
    assert B.det() == 1
    return B


def check_c03_all_dimension_odc_certificates() -> dict:
    """C03: Exact rational O(D, C) certificates for D = 2, 3, 4, 5, 6 (Theorem 1)."""
    results = {}
    for D in [2, 3, 4, 5, 6]:
        # Build non-trivial rational K = O1 * B1 * O2 * B2 in SO(D, Q(i))
        seeds1 = [(k, (k + 1) % D, Fraction(k + 1, k + 3)) for k in range(D - 1)]
        O1 = rational_cayley_ortho(D, seeds1)
        B1 = rational_boost(D, 0, 1, 3, 1)
        if D >= 4:
            B2 = rational_boost(D, 2, 3, 5, 2)
            seeds2 = [(0, D - 1, Fraction(1, 2)), (1, D - 2, Fraction(-1, 3))]
            O2 = rational_cayley_ortho(D, seeds2)
            K = O1 * B1 * O2 * B2
        else:
            K = O1 * B1
        assert sp.simplify(K.T * K - sp.eye(D)) == sp.zeros(D)
        assert sp.simplify(K.det() - 1) == 0

        J1 = sp.diag(*([1] + [-1] * (D - 1)))
        M = sp.simplify(K.H * J1 * K)
        M_re = M.applyfunc(sp.re)
        assert M_re == M_re.T

        # 1. Exact check: det(I_D - M_re) == 0 (confirms gamma_1 = 1 is an exact eigenvalue!)
        ImM = sp.eye(D) - M_re
        assert ImM.det() == 0
        # 2. Exact PSD check on I_D - M_re via Sylvester / LDL^T (exact rational pivots >= 0!)
        # Compute exact characteristic polynomial of M_re in Q[x]
        x = sp.symbols("x")
        cp = sp.Poly(M_re.charpoly(x).as_expr(), x)
        # Verify (x - 1) divides cp cleanly
        q_poly, rem = sp.div(cp, sp.Poly(x - 1, x), domain=sp.QQ)
        assert rem.is_zero
        # Verify ALL roots of q_poly are <= -1 by substituting y = -(x + 1) and verifying
        # all roots of q_poly(-1 - y) are >= 0 via Descartes / Sturm real root isolation!
        y = sp.symbols("y")
        shifted = sp.Poly(q_poly.as_expr().subs(x, -1 - y), y)
        # Sturm count of real roots strictly < 0 must be 0, and total real roots == D - 1!
        # Since M_re is real symmetric, all roots are real; check Sturm on (-oo, 0):
        # Count roots of shifted in (-oo, 0) using sympy.count_roots (exact Sturm!)
        neg_roots = shifted.count_roots(None, sp.Integer(0))
        # Note count_roots(None, 0) includes 0 if 0 is a root; factor out y^m first
        expr_s = shifted.as_expr()
        while sp.simplify(expr_s.subs(y, 0)) == 0:
            expr_s = sp.cancel(expr_s / y)
        strict_neg = sp.Poly(expr_s, y).count_roots(None, sp.Integer(0))
        assert strict_neg == 0, f"Found eigenvalue > -1 for D={D}"
        # 3. Exact trace bound: Tr(M_re) <= 2 - D
        tr_val = sp.simplify(M_re.trace())
        assert tr_val <= 2 - D
        results[f"D={D}"] = {"trace": str(tr_val), "bound": 2 - D, "gamma1": 1, "all_rest_le_neg1": True}

    return {"status": "PASS", "dimensions": results}


def check_c04_optimal_axis_classes() -> dict:
    """C04: Exact symbolic verification of all 5 optimal-axis classes (Theorem 4)."""
    # Class II (Jordan boundary): rho_J = p |psi+><psi+| + (1-p) |00><00|
    p, st, ct = sp.symbols("p st ct", real=True)
    r_J = (1 - p) * st**2 / 2 + p * ct**2
    a_J = (1 - p) * ct / 2
    diff_J = sp.simplify(((1 - r_J) ** 2 - 4 * a_J**2 - (r_J - p) ** 2).subs(ct**2, 1 - st**2))
    assert sp.simplify(diff_J - 2 * p * (1 - p) * st**2) == 0

    # Class II general SL(2,C) obstruction: H = [[0, b], [b^*, d]] with |b|=1 gives <h1|H x H|h1> = +1
    b_re, b_im, d_re, al_re, al_im = sp.symbols("b_re b_im d_re al_re al_im", real=True)
    b = b_re + sp.I * b_im
    al = al_re + sp.I * al_im
    H_mat = sp.Matrix([[0, b], [sp.conjugate(b), d_re]])
    ket_00 = sp.Matrix([1, 0, 0, 0])
    ket_pp = sp.Matrix([0, 1, 1, 0]) / sp.sqrt(2)
    ket_h1 = al * ket_00 + ket_pp
    val_h1 = sp.simplify((ket_h1.H * sp.kronecker_product(H_mat, H_mat) * ket_h1)[0, 0])
    assert sp.simplify(val_h1 - (b_re**2 + b_im**2)) == 0

    # Class III (Pure entangled): |psi> = cos(th)|00> + sin(th)|11>, s = sin(2*th)
    s_val, nx, ny, nz = sp.symbols("s_val nx ny nz", real=True)
    r_P = (1 - s_val) * nx**2 / 2 + (1 + s_val) * ny**2 / 2
    # a_z = cos(2*th)/2, so 4 * a_z^2 = cos^2(2*th) = 1 - s_val^2
    diff_P = sp.simplify(
        ((1 - r_P) ** 2 - (1 - s_val**2) * nz**2 - (r_P - s_val) ** 2).subs(nz**2, 1 - nx**2 - ny**2)
    )
    assert sp.simplify(diff_P - 2 * s_val * (1 - s_val) * nx**2) == 0

    # Verify exact arc endpoint: on nx = 0, r_P >= s_val <=> (1+s_val)*ny^2 >= 2*s_val
    # <=> nz^2 = 1 - ny^2 <= (1 - s_val)/(1 + s_val) = tan^2(pi/4 - th)
    th = sp.symbols("th", real=True)
    cs, sn = sp.symbols('cs sn', real=True)
    # tan(pi/4 - th) = (cos(th) - sin(th))/(cos(th) + sin(th)), sin(2*th) = 2*sin(th)*cos(th)
    tan_sq = ((cs - sn) / (cs + sn)) ** 2 - (1 - 2 * sn * cs) / (1 + 2 * sn * cs)
    assert sp.rem(sp.expand(sp.numer(sp.together(tan_sq))), cs**2 + sn**2 - 1, cs) == 0

    # Class V (SL(2,C)-filtered maximally mixed state I_3/3): verify C_n(rho) = -mu is constant on rational directions
    # Take exact rational boost H = B(3, 1) in SO(3, Q(i)): c = 5/4, s = 3/4
    H_mm = rational_boost(3, 0, 1, 3, 1)
    rho_mm = H_mm * H_mm.H
    tr_mm = sp.simplify(rho_mm.trace())
    rho_mm = rho_mm / tr_mm
    mu_mm = sp.Rational(1, 1) / tr_mm  # since H_mm D H_mm^H = rho_mm with D = (1/tr_mm) I_3
    R_mm = rho_mm.applyfunc(sp.re)
    Im_mm = rho_mm.applyfunc(sp.im)
    a_mm = sp.Matrix([Im_mm[2, 1], Im_mm[0, 2], Im_mm[1, 0]])
    # Check 6 distinct exact rational unit vectors on S^2!
    unit_vecs = [
        sp.Matrix([1, 0, 0]),
        sp.Matrix([0, 1, 0]),
        sp.Matrix([0, 0, 1]),
        sp.Matrix([sp.Rational(3, 5), sp.Rational(4, 5), 0]),
        sp.Matrix([sp.Rational(2, 3), sp.Rational(2, 3), sp.Rational(1, 3)]),
        sp.Matrix([sp.Rational(2, 7), sp.Rational(3, 7), sp.Rational(6, 7)]),
    ]
    for nv in unit_vecs:
        assert (nv.T * nv)[0, 0] == 1
        rn = (nv.T * R_mm * nv)[0, 0]
        an = (a_mm.T * nv)[0, 0]
        rad = sp.simplify((1 - rn) ** 2 - 4 * an**2)
        cn = sp.simplify(rn - sp.sqrt(rad))
        assert sp.simplify(cn + mu_mm) == 0

    # Class I exact rational full-rank example: rho = H_mm * diag(3/5, 1/4, 3/20) * H_mm^H / Tr
    D_ex = sp.diag(sp.Rational(3, 5), sp.Rational(1, 4), sp.Rational(3, 20))
    # Permute so largest mu1 is at index 2 (|z>)
    D_ex_z = sp.diag(sp.Rational(1, 4), sp.Rational(3, 20), sp.Rational(3, 5))
    rho_c1 = H_mm * D_ex_z * H_mm.H
    tr_c1 = sp.simplify(rho_c1.trace())
    rho_c1 = rho_c1 / tr_c1
    mu1, mu2, mu3 = sp.Rational(3, 5) / tr_c1, sp.Rational(1, 4) / tr_c1, sp.Rational(3, 20) / tr_c1
    C_c1_exact = mu1 - mu2 - mu3
    # Since H_mm is boost in (0,1)-plane, it fixes e_z, so n* = e_z!
    R_c1 = rho_c1.applyfunc(sp.re)
    Im_c1 = rho_c1.applyfunc(sp.im)
    a_c1 = sp.Matrix([Im_c1[2, 1], Im_c1[0, 2], Im_c1[1, 0]])
    nz_vec = sp.Matrix([0, 0, 1])
    rn = (nz_vec.T * R_c1 * nz_vec)[0, 0]
    an = (a_c1.T * nz_vec)[0, 0]
    cn_c1 = sp.simplify(rn - sp.sqrt((1 - rn) ** 2 - 4 * an**2))
    assert sp.simplify(cn_c1 - C_c1_exact) == 0

    # Class IV (Planar-degenerate great circle): exact rational filter F0 in SL(2, Q)
    F0_c4 = sp.Matrix([[sp.Rational(2, 1), sp.Rational(1, 2)], [sp.Rational(1, 1), sp.Rational(3, 4)]])
    assert sp.simplify(F0_c4.det() - 1) == 0
    sx_c4 = sp.Matrix([[0, 1], [1, 0]])
    sy_c4 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    sz_c4 = sp.Matrix([[1, 0], [0, -1]])
    paulis_c4 = [sx_c4, sy_c4, sz_c4]
    G0_c4 = sp.Matrix(3, 3, lambda a, b: sp.simplify(sp.trace(paulis_c4[a] * F0_c4 * paulis_c4[b] * F0_c4.inv()) / 2))
    assert sp.simplify(G0_c4.T * G0_c4 - sp.eye(3)) == sp.zeros(3, 3)
    H_c4 = sp.simplify(G0_c4.T)
    D_c4 = sp.diag(sp.Rational(2, 5), sp.Rational(2, 5), sp.Rational(1, 5))
    rho_c4 = sp.simplify(H_c4 * D_c4 * H_c4.H)
    tr_c4 = sp.simplify(rho_c4.trace())
    rho_c4 = sp.simplify(rho_c4 / tr_c4)
    signed_c4 = -sp.Rational(1, 5) / tr_c4
    # Spatial Lorentz block B_lor and time row b_lor: F0^H (u.sigma) F0 = (b_lor.u) I_2 + (B_lor u).sigma
    B_lor = sp.zeros(3, 3)
    b_lor = sp.zeros(3, 1)
    for j in range(3):
        img = sp.simplify(F0_c4.H * paulis_c4[j] * F0_c4)
        b_lor[j, 0] = sp.simplify(sp.trace(img) / 2)
        for i in range(3):
            B_lor[i, j] = sp.simplify(sp.trace(img * paulis_c4[i]) / 2)
    assert sp.simplify(B_lor.T * B_lor - (sp.eye(3) + b_lor * b_lor.T)) == sp.zeros(3, 3)
    # Symbolic verification across ENTIRE great circle Phi_{F0}(S^1_{xy}) via rational parameterization
    R_c4 = rho_c4.applyfunc(sp.re)
    Im_c4 = rho_c4.applyfunc(sp.im)
    a_c4 = sp.Matrix([Im_c4[2, 1], Im_c4[0, 2], Im_c4[1, 0]])
    m_param = sp.symbols("m_param", real=True)
    u_circ = sp.Matrix([1 - m_param**2, 2 * m_param, 0])
    v_circ = sp.simplify(B_lor * u_circ)
    vv = sp.simplify((v_circ.T * v_circ)[0, 0])
    vRv = sp.simplify((v_circ.T * R_c4 * v_circ)[0, 0])
    av = sp.simplify((a_c4.T * v_circ)[0, 0])
    lhs_c4 = sp.expand((vv - vRv) ** 2 - 4 * vv * av**2)
    rhs_c4 = sp.expand((vRv - signed_c4 * vv) ** 2)
    assert sp.simplify(lhs_c4 - rhs_c4) == 0
    for m_val in (0, 1, -2):
        assert (vRv - signed_c4 * vv).subs(m_param, m_val) > 0
    # Strict drop off the great circle at u = e_z
    v_off = sp.simplify(B_lor * sp.Matrix([0, 0, 1]))
    vv_off = (v_off.T * v_off)[0, 0]
    vRv_off = (v_off.T * R_c4 * v_off)[0, 0]
    av_off = (a_c4.T * v_off)[0, 0]
    assert sp.simplify(((vv_off - vRv_off) ** 2 - 4 * vv_off * av_off**2) - (vRv_off - signed_c4 * vv_off) ** 2) > 0

    return {
        "status": "PASS",
        "class_V_const_mu": str(mu_mm),
        "class_I_exact_C": str(C_c1_exact),
        "class_IV_exact_signed": str(signed_c4),
        "checks": 7,
    }


def check_c05_permutation_invariant_and_d4_magic() -> dict:
    """C05: Exact symbolic Theorem 5 (all-N PI states) and D=4 Magic Basis (Corollary 2.3)."""
    N = sp.symbols("N", integer=True, positive=True)
    # 1. All-N singlet-dominated family rho^{(N)} = Twirl(|psi-><psi-| x |0><0|^{N-2})
    binom_N2 = N * (N - 1) / 2
    ps = sp.simplify((1 + 2 * (N - 2) * sp.Rational(1, 4)) / binom_N2)
    two_w_sym = sp.simplify((2 * (N - 2) * sp.Rational(1, 4)) / binom_N2)
    v_plus = sp.simplify((2 * (N - 2) * sp.Rational(1, 2) + (N - 2) * (N - 3) / 2) / binom_N2)
    assert sp.simplify(ps - 1 / (N - 1)) == 0
    assert sp.simplify(two_w_sym - (N - 2) / (N * (N - 1))) == 0
    assert sp.simplify(v_plus - (N - 2) * (N - 1) / (N * (N - 1))) == 0
    assert sp.simplify(ps + two_w_sym + v_plus - 1) == 0

    # Exact concurrence, uncorrected Vidal, and triplet-corrected Vidal
    C_true = sp.simplify(ps - two_w_sym)
    C_vidal_uncorr = sp.simplify(two_w_sym + ps)
    C_triplet_corr = sp.simplify(two_w_sym - ps)
    assert sp.simplify(C_true - 2 / (N * (N - 1))) == 0
    assert sp.simplify(C_vidal_uncorr - 2 / N) == 0
    assert sp.simplify(C_triplet_corr + 2 / (N * (N - 1))) == 0

    # 2. Separable Werner false-positive family: (1-ps) I_sym/3 + ps |psi-><psi-| for ps in (1/4, 1/2]
    p_s = sp.symbols("p_s", real=True)
    mu_w = (1 - p_s) / 3
    vidal_uncorr_w = sp.simplify(mu_w - mu_w - mu_w + p_s)
    assert sp.simplify(vidal_uncorr_w - (4 * p_s - 1) / 3) == 0
    # At p_s = 1/2 (separable Werner state!): C = 0, but Vidal uncorrected gives +1/3 > 0!
    assert vidal_uncorr_w.subs(p_s, sp.Rational(1, 2)) == sp.Rational(1, 3)

    # 3. Exact D=4 Magic Basis U_M and SL(2,C) x SL(2,C) -> SO(4,C)
    I = sp.I
    s2 = sp.sqrt(2)
    UM = I * sp.Matrix([
        [1, I, 0, 0],
        [0, 0, I, 1],
        [0, 0, I, -1],
        [1, -I, 0, 0],
    ]) / s2
    sy = sp.Matrix([[0, -I], [I, 0]])
    syy = sp.kronecker_product(sy, sy)
    assert sp.simplify(UM.H * UM - sp.eye(4)) == sp.zeros(4)
    assert sp.simplify(UM.H * syy * UM.conjugate() - sp.eye(4)) == sp.zeros(4)
    # Test exact rational SL(2, Q(i)) x SL(2, Q(i)) matrices
    FA = sp.Matrix([[sp.Rational(2, 1), I], [sp.Rational(1, 1), (1 + I) / 2]])
    FB = sp.Matrix([[sp.Rational(3, 2), sp.Rational(1, 2) + I], [I, (1 + I * (sp.Rational(1, 2) + I)) * sp.Rational(2, 3)]])
    assert sp.simplify(FA.det() - 1) == 0
    assert sp.simplify(FB.det() - 1) == 0
    GM = sp.simplify(UM.H * sp.kronecker_product(FA, FB) * UM)
    assert sp.simplify(GM.T * GM - sp.eye(4)) == sp.zeros(4)
    assert sp.simplify(GM.det() - 1) == 0

    return {
        "status": "PASS",
        "werner_ps_half_false_positive": "1/3",
        "all_N_true_C": "2/(N*(N-1))",
        "all_N_vidal_uncorrected": "2/N",
        "checks": 5,
    }


def main() -> int:
    audit = ast_audit(__file__)
    assert audit == (0, 0, 0), f"AST_AUDIT failed: {audit}"
    report = {
        "ast_audit": list(audit),
        "C01_cartesian_witness": check_c01_cartesian_and_witness(),
        "C02_cartan_d3_deficit": check_c02_cartan_d3_and_deficit(),
        "C03_all_dim_odc": check_c03_all_dimension_odc_certificates(),
        "C04_optimal_axis_classes": check_c04_optimal_axis_classes(),
        "C05_pi_and_d4_magic": check_c05_permutation_invariant_and_d4_magic(),
    }
    print(f"AST_AUDIT={audit}")
    print(json.dumps(report, indent=2))
    print("ZERO_FLOAT_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
