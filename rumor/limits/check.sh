#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
for file in Unit.lean Triangle.lean Sharp.lean Trichotomy.lean; do
  echo "$file"
  log=$(lean "$file") || { printf '%s\n' "$log"; exit 1; }
  printf '%s\n' "$log"
  case "$log" in *sorryAx*) exit 1;; esac
done
python3 example.py
