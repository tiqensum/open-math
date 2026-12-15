#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get $(grep -h 'import Mathlib' UTZT/*.lean | awk '{print $3}' |sort -u)
lake build
lake env lean Audit.lean
export LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD"
lean -DwarningAsError=true Invariant.lean | tee invariant.log
lean -DwarningAsError=true Review.lean | tee review.log
test "$(grep -c 'depends on axioms' review.log)" = 9
if grep -q sorryAx review.log; then exit 1; fi
