#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 tests/verify.py
dest=$(mktemp -d)
trap 'rm -rf "$dest"' EXIT
c++ -std=c++17 -O3 tests/check94.cpp -o "$dest/check94"
"$dest/check94" ../PNP210/evidence/gm94.basis
