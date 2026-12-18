# Exact O(D,C) Spectral Duality for Theta-Concurrence and Complete Resolution of Vidal's Symmetric-State Concurrence Conjecture

**Author:** Lluis Eriksson  
**License:** MIT

This repository contains the complete LaTeX manuscript, vector figures, zero-float exact symbolic verifier, 60-digit `mpmath` high-precision verifier, adversarial `pytest` test suite, LaTeX numerical parity auditor, and pure-`Init` Lean 4.36.0 formalization accompanying the paper:

> **Exact O(D,C) Spectral Duality for Theta-Concurrence and Complete Resolution of Vidal's Symmetric-State Concurrence Conjecture**

## Main Results

1. **Universal `O(D,C)` Spectral Real-Part Theorem (Theorem 2.1, all `D >= 2`):** For `J_1 = 2 e_1 e_1^T - I_D` and every `K in O(D,C)`, `Re(K^dag J_1 K)` has simple largest eigenvalue `+1` and all remaining eigenvalues `<= -1`, hence `Tr(K^dag J_1 K) <= 2 - D <= 0`, with exact closed-form Cartan spectra for `D = 2` and `D = 3`.
2. **All-Dimension `SO(D,C)` Duality for Uhlmann Theta-Concurrence (Theorem 2.2, all `D >= 2`):** `sup_{G in SO(D,C)} Tr(rho G^dag J_1 G) = mu_1(rho) - sum_{j>=2} mu_j(rho)` across all ranks and both entangled and separable states (with Corollary 2.3 giving `SL(2,C) x SL(2,C)` duality at `D = 4` in the Hill-Wootters magic basis).
3. **Unconditional Resolution of Vidal's Conjecture (Theorem 3.3, all `N >= 2`):** Proves Julien Vidal's 2006 conjecture (*Phys. Rev. A* **73**, 062318, Eq. (17)) in its strong unclipped form `max_{n in S^2} C_n(rho) = mu_1 - mu_2 - mu_3` and establishes the operational `U(1)` dephasing identity `C(rho_{12}) = max_n C(P_n(rho_{12}))`.
4. **Complete Five-Class Optimal-Axis Classification (Theorem 4.2):** Exhaustively classifies the optimal-axis locus `N*(rho) subset S^2` across all ranks and boundary Jordan forms (including the exact antipodal geodesic arcs `|sin alpha| <= tan(pi/4 - theta)` for pure states).
5. **General Permutation-Invariant `N`-Qubit Mixed States (Theorem 5.1):** Establishes the exact singlet shift `+p_s`, the exact two-branch concurrence formula, the separable Werner false-positive zone `p_s in (1/4, 1/2]`, and an explicit all-`N` (`N >= 2`) singlet-dominated family demonstrating necessity of the two-branch formula.

## Quick Verification

Run all verification layers locally (or inspect the GitHub Actions CI workflow in `.github/workflows/ci.yml`):

```bash
./check.sh
```

Individual layers:

```bash
# Layer 1: Zero-float exact symbolic verification (AST (0, 0, 0))
python verify/verify_zero_float.py

# Layer 2: 60-digit mpmath high-precision verification
python verify/hp_check.py

# Layer 3: Pytest suite with adversarial negative controls
pytest -v -W error tests/test_suite.py

# Layer 4: Lean 4.36.0 pure-Init build and axiom audit (axioms <= {propext, Quot.sound})
cd lean && lake build && lake env lean VidalConcurrence/AuditAxioms.lean && cd ..

# Layer 5: Figures and LaTeX parity audit
python figures/make_figures.py
python verify/check_tex_parity.py
```
