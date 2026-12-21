#!/usr/bin/env python3
"""Reproduce the English PC3 preprint. Run at the root of a clean checkout."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT / "tools"))
from batches import materialize
from rebuild import merged, audit, PC, STD

PY = [sys.executable, "-B"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(file):
    h = hashlib.sha256()
    with file.open("rb") as src:
        for chunk in iter(lambda: src.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def manifest(directory):
    directory = directory.resolve()
    seen = set()
    for line in (directory / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        sig, name = line.split("  ", 1)
        path = directory / name
        require(not Path(name).is_absolute() and Path(name).as_posix() == name
                and '..' not in Path(name).parts and path.resolve().is_relative_to(directory) and not path.is_symlink()
                and name not in seen and path.is_file(), "bad path: " + name)
        require(digest(path) == sig, "hash mismatch: " + name)
        seen.add(name)
    require(seen, "empty manifest")
    return seen


def receipts():
    declarations = set()
    for batch, group in (("pc", PC), ("std", STD)):
        code = merged(batch)
        require(not re.search(r"(?m)\b(sorry|admit|unsafe|native_decide)\b|^\s*(?:private\s+)?axiom\s+", code),
                "review trust boundary")
        log = (ROOT / "audit" / (batch + ".log")).read_text(encoding="utf-8")
        sha = hashlib.sha256(code.encode()).hexdigest()
        require(f"SOURCE {batch} {len(group)} {sha}" in log, "unmatched Lean receipt")
        rows = audit(log, code)
        for row in rows:
            declarations.add(row.split("'")[1])
        require(f"PASSED {batch} {len(rows)} axiom queries" in log, "incomplete audit")
        if batch == "pc":
            for pkg in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]:
                require(f"DEPENDENCY {pkg['name']} {pkg['rev']}" in log, "dependency mismatch")
    require(len(declarations) == 153, "unexpected declaration count")
    print("PASS stored source and axiom receipts for 153 distinct declarations")


def integrity():
    checked = manifest(ROOT)
    for name in ("Lean/MainTheorems.lean", "Mycielski-PC3-en.pdf",
                 "artifacts/PNP210/evidence/gm94.basis", "artifacts/PNP210/evidence/gb11_7.bin",
                 "artifacts/PNP212/checks/six.txt", "artifacts/PNP212/checks/deg6.bin"):
        require(name in checked, "missing manifest entry: " + name)
    print(f"PASS {len(checked)} SHA-256 checks")
    materialize()
    receipts()
    # Multiple checkers use copies under their own package. Bind each pair.
    for a, b in (("PNP209b/gm115.json", "PNP210/evidence/gm115.json"),
                 ("PNP211/checks/orbits.json", "PNP212/checks/orbits.json"),
                 ("PNP208/evidence/shift9.cnf", "PNP209/data/shift9.cnf")):
        require((ART / a).read_bytes() == (ART / b).read_bytes(), f"{a} differs from {b}")


def run(args, cwd=ROOT):
    print("+", " ".join(str(x) for x in args), flush=True)
    subprocess.run(args, cwd=cwd, check=True)


def census():
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "census"
        run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17", "-Wall", "-Wextra",
             ROOT / "tools/census.cpp", "-o", exe])
        result = subprocess.check_output([exe, ART / "PNP212/checks/deg6.bin"])
        require(result == (ROOT / "audit/census.log").read_bytes(), "independent census")
        print(result.decode(), end="")
        # Reject an incomplete leading-term record.
        bad = Path(tmp) / "truncated.bin"
        with (ART / "PNP212/checks/deg6.bin").open("rb") as f:
            bad.write_bytes(f.read(10))
        test = subprocess.run([exe, bad], capture_output=True)
        require(test.returncode == 1 and b"invalid input" in test.stderr, "census control")
        print("PASS rejected truncated census input")


def quick():
    run(PY + ["-m", "unittest", "discover", "-s", "tests"])
    run(PY + ["tests/check_types.py"], ART / "PNP208")
    run(PY + ["tests/verify.py"], ART / "PNP209")
    run(PY + ["tools/cnf.py"])
    run(PY + ["PNP212/checks/check_targets.py"], ART)


def numbers(lean):
    require(sys.byteorder == "little", "a little-endian platform is required")
    run(PY + ["PNP212/verify.py", "numbers"], ART)
    census()
    run(PY + ["PNP210/verify.py", "numbers" if lean else "fast"], ART)
    run(["sh", "PNP208/verify.sh"], ART)
    run(["sh", "PNP209/verify.sh"], ART)
    run(["sh", "PNP209b/run.sh"], ART)
    run(PY + ["PNP211/verify.py", "numbers"], ART)
    run(PY + ["PNP212-prior-check.py"], ART)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("check", choices=["integrity", "quick", "certificates", "numbers",
                                         "solve", "lean", "all"])
    parser.add_argument("--packages", type=Path, help="prepared Lake packages for the Lean replay")
    args = parser.parse_args()
    require(sys.version_info >= (3, 10) and __debug__, "use Python 3.10+ without -O")
    os.environ.pop("PYTHONOPTIMIZE", None)
    os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
    os.environ["ELAN_TOOLCHAIN"] = (ROOT / "lean-toolchain").read_text().strip()
    integrity()
    if args.check in ("quick", "certificates", "numbers", "all"):
        quick()
    if args.check in ("certificates", "numbers", "all"):
        numbers(lean=args.check != "certificates")
    if args.check in ("solve", "all"):
        run(PY + ["PNP212/verify.py", "solve"], ART)
    if args.check in ("lean", "all"):
        extra = ["--packages", args.packages.resolve()] if args.packages else []
        run(PY + ["tools/rebuild.py", "all", *extra])
    print("PASS release check", args.check)


if __name__ == "__main__":
    main()
