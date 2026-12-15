#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
{
  cat Target.txt
  tail -n +2 reductions/oeis-a177356.R1.H1.R1.H2.R2.lean
  echo '#print axioms OMA.R_oeis_a177356_R1_H1_R1_H2_R2.main'
} > "$tmp/Check.lean"
lean "$tmp/Check.lean"
python3 base.py
