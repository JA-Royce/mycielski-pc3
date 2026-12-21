#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
python3 -B tests.py
python3 -B path.py
python3 -B check_local.py
