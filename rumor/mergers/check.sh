#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
for src in Mergers.lean Strong.lean Carries.lean; do
  output=$(lean "$src") || { printf '%s\n' "$output"; exit 1; }
  printf '%s\n' "$output"
  case "$output" in *sorryAx*) exit 1;; esac
done
