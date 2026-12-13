#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp="$(mktemp -d)"
trap 'rm -f "$tmp/game.json" "$tmp/bellman.json" "$tmp/axioms.txt"; rmdir "$tmp"' EXIT
for name in game bellman; do
  python3 "verification/$name.py" > "$tmp/$name.json"
  diff -u "verification/$name.json" "$tmp/$name.json"
  echo "$name: exact output matches"
done
(
  cd lean
  lean --version | grep -F 'version 4.33.1,'
  lake build HiddenParity
  lake env lean -DwarningAsError=true HiddenParity.lean > "$tmp/axioms.txt"
)
python3 verification/audit.py "$tmp/axioms.txt"
