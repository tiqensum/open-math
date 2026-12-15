#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean --version
for f in *.lean; do
  lean "$f" >"$tmp/out" || { cat "$tmp/out"; exit 1; }
  cat "$tmp/out"
  if grep -q sorry "$tmp/out"; then exit 1; fi
done
for f in frontier audit positive; do
  g++ -std=c++17 -O3 "$f.cpp" -o "$tmp/$f"
  "$tmp/$f" >"$tmp/$f.txt"
  diff -u "$f.txt" "$tmp/$f.txt"
done
gcc -std=c11 -O3 returns.c -o "$tmp/returns"
"$tmp/returns" >"$tmp/returns.txt"
diff -u returns.txt "$tmp/returns.txt"
echo 'All checks passed'
