#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 tests/check_types.py
python3 tests/check_basis.py
python3 tests/check_five.py
python3 tests/family.py --out "$tmp"
for f in family.json balanced5.tsv core111.cnf private111.tsv; do cmp "evidence/$f" "$tmp/$f"; done
python3 tests/transfer.py
python3 tests/check_appendix.py
python3 tests/check_squares.py
python3 tests/detect.py proof/ColorPair207.cnf evidence/full-witness.json
python3 tests/detect.py evidence/core111.cnf evidence/thin-witness.json
for x in gm5-2 gm7-3 gm8-3 gm9-4; do
  python3 tests/squares.py "evidence/$x.cnf" "evidence/$x.json"
done
c++ -std=c++17 -O3 tests/degree5.cpp -o "$tmp/degree5"
"$tmp/degree5" >"$tmp/degree5.trace" 2>"$tmp/search.log"
cmp evidence/degree5.trace "$tmp/degree5.trace"
c++ -std=c++17 -O3 tests/check94.cpp -o "$tmp/check94"
"$tmp/check94" ../PNP210/evidence/gm94.basis
echo 'All finite proof and model checks passed.'
