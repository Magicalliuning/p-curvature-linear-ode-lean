#!/usr/bin/env bash
# Verification script for Magicalliuning/p-curvature-linear-ode-lean (Lean 4.35.0 pure Mathlib)
set -euo pipefail

export LEAN_NUM_THREADS=1
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

echo "=== 1. Toolchain & static audit ==="
lean --version
for f in PCurvatureLinearODE/*.lean compatibility/*.lean Solution.lean; do
  if grep -nE '^\s*axiom\b|\b(sorry|admit|native_decide)\b' "$f"; then
    echo "FAIL: forbidden token found in $f"
    exit 1
  fi
done
echo "Static audit passed: 0 sorry, 0 admit, 0 native_decide, 0 custom axiom."

echo "=== 2. Build pure-Mathlib library, Challenge & Solution ==="
lake build PCurvatureLinearODE compatibility Challenge Solution

echo "=== 3. Axiom audit ==="
OUT=$(lake env lean scripts/CheckAxioms.lean 2>&1)
echo "$OUT"
if echo "$OUT" | grep -qE "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler"; then
  echo "FAIL: non-standard axiom detected!"
  exit 1
fi
echo "REPLAY VERIFIED OK (standard axioms only: [propext, Classical.choice, Quot.sound])."
