#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
{
  cat Target.txt
  tail -n +2 reductions/oeis-a177356.R1.H1.R1.H2.R2.lean
  echo '#print axioms OMA.R_oeis_a177356_R1_H1_R1_H2_R2.main'
} > "$temp/Descent.lean"
lean "$temp/Descent.lean"
lean Bulk.lean
python3 gap_audit.py
for test in frontier audit; do
  g++ -O3 -std=c++17 "$test.cpp" -o "$temp/$test"
  "$temp/$test"
done
