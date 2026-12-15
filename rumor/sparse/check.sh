#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp ../erdos261/Criterion.lean ../balance/Inverse.lean ../balance/Endpoints.lean ../balance/Residues.lean ./*.lean "$tmp/"
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=../balance python3 growth.py > "$tmp/growth.txt"
diff -u growth.txt "$tmp/growth.txt"
g++ -O3 -std=c++17 Layer.cpp -o "$tmp/layer"
gcc -O3 -std=c11 ../balance/dates.c -o "$tmp/dates"
"$tmp/layer" > "$tmp/layer.txt"
diff -u layer.txt "$tmp/layer.txt"
"$tmp/dates" > "$tmp/dates.txt"
diff -u ../balance/dates.txt "$tmp/dates.txt"
cd "$tmp"
export LEAN_PATH=.
lean --version
for f in Criterion Inverse Endpoints Residues Free Link Lift Packing Front Layer Delay Contrast Twins Spacing Span All; do
  lean -o "$f.olean" "$f.lean" > "$f.log" || { cat "$f.log"; exit 1; }
  cat "$f.log"
  if grep -q sorry "$f.log"; then exit 1; fi
done
echo 'All checks passed'
