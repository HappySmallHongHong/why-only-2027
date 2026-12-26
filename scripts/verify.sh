#!/usr/bin/env bash
# Rebuild the formal proof, re-import it and check its reported trust dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ "$(uname -s)" == Darwin ]]; then
  export MACOSX_DEPLOYMENT_TARGET="${MACOSX_DEPLOYMENT_TARGET:-14.0}"
fi
lean --version | grep -F 'version 4.19.0,'
lake --version
# Avoid fetching all of mathlib's Git history on the first build.
if [[ ! -e .lake/packages/mathlib ]]; then
  mkdir -p .lake/packages
  git clone --quiet --depth 1 --branch v4.19.0 \
    https://github.com/leanprover-community/mathlib4.git .lake/packages/mathlib
fi
git -C .lake/packages/mathlib rev-parse HEAD | grep -Fx c44e0c8ee63ca166450922a373c7409c5d26b00b
lake exe cache get Mathlib.NumberTheory.ArithmeticFunction Mathlib.Data.Nat.Factorization.Basic Mathlib.Tactic
lake build
lake env lean lean/CheckImported.lean | tee .lake/theorem.txt
lake env lean lean/Audit.lean | tee .lake/audit.txt
grep -Fxq 'original_equation_unique (n : ℕ) : OriginalFinal2027.OriginalSol n ↔ n = 2027' .lake/theorem.txt
axioms='[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]'
grep -Fxq "'original_equation_unique' depends on axioms: $axioms" .lake/theorem.txt
grep -Fxq "'audit_quadruples' depends on axioms: $axioms" .lake/audit.txt
echo 'PASS · Proof2027'
