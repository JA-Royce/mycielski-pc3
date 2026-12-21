"""Recompute the three local sign-system tables and compare parsed JSON."""
from pathlib import Path
import json, subprocess, sys
D=Path(__file__).resolve().parent
def numbers():
    for inp,out in (('orbits.py','orbits.json'),('rank.py','representatives.json'),('local13.py','loc7.json')):
        a=subprocess.check_output([sys.executable,inp],cwd=D/'checks')
        if json.loads(a)!=json.loads((D/'checks'/out).read_text()):raise RuntimeError(inp)
        print('OK',inp,flush=True)

if __name__=='__main__':
    if not __debug__ or sys.argv[1:]!=['numbers']:
        raise SystemExit('Use python3 -B verify.py numbers without -O')
    numbers()
