#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp ../erdos261/Criterion.lean *.lean "$work"/
python3 sieve.py > "$work/out"
diff -u sieve.txt "$work/out"
g++ -O3 -std=c++17 ../erdos261/positive.cpp -o "$work/layer"
"$work/layer" > "$work/layer.txt"
diff -u ../erdos261/positive.txt "$work/layer.txt"
gcc -O3 -std=c11 dates.c -o "$work/dates"
"$work/dates" > "$work/dates.txt"
diff -u dates.txt "$work/dates.txt"
cd "$work"
export LEAN_PATH=.
lean --version
for f in Criterion Partition Returns Residues Inverse Endpoints All; do
  lean -o "$f.olean" "$f.lean" > "$f.log" || { cat "$f.log"; exit 1; }
  cat "$f.log"
  if grep -q sorry "$f.log"; then exit 1; fi
done
echo 'All checks passed'
