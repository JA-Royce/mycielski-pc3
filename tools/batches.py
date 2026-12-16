"""Update the two Lake compilation units or check them against the sources."""
import argparse
from rebuild import ROOT, merged

def materialize(write=False):
    for part in ('std','pc'):
        path=ROOT/'Batches'/('Verify'+part.upper()+'.lean')
        data=merged(part).encode()
        if write:
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(data)
        if path.read_bytes()!=data:raise ValueError('stale compilation unit: '+part)
    print('PASS generated sources agree with Lean/')
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    materialize(ap.parse_args().write)
