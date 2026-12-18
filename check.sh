#!/usr/bin/env bash
set -euo pipefail

echo "=== Layer 1: Zero-float symbolic verification ==="
python3 verify/verify_zero_float.py

echo "=== Layer 2: 60-digit mpmath verification ==="
python3 verify/hp_check.py

echo "=== Layer 3: Pytest suite (with adversarial negative controls) ==="
pytest -v -W error tests/test_suite.py

echo "=== Layer 4: Lean 4.36.0 pure-Init build and axiom audit ==="
(
  cd lean
  lake build
  AUDIT_OUT="$(lake env lean VidalConcurrence/AuditAxioms.lean 2>&1)"
  echo "$AUDIT_OUT"
  python3 -c '
import sys
txt = sys.argv[1]
for bad in ("Classical.choice", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
    if bad in txt:
        raise SystemExit(f"Forbidden axiom detected: {bad}")
assert "depends on axioms" in txt or "does not depend on any axioms" in txt
print("LEAN_AXIOM_AUDIT_CLEAN")
' "$AUDIT_OUT"
)

echo "=== Layer 5: Figures and LaTeX parity audit ==="
python3 figures/make_figures.py
python3 verify/check_tex_parity.py

echo "=== ALL_LAYERS_PASS ==="
