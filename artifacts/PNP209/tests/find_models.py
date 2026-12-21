"""Optional regeneration only. The checker for the resulting assignment list is solver-free."""
from pathlib import Path
from detect import read
from pysat.solvers import Solver
base=Path(__file__).resolve().parents[1]/'data'
n,C=read((base/'core.cnf').read_bytes())
with (base/'private214.tsv').open('w') as o:
    for i in range(len(C)):
        with Solver(name='g4',bootstrap_with=C[:i]+C[i+1:]) as s:
            if not s.solve():raise ValueError('redundancy')
            w=set(s.get_model())
            print(i+1,''.join('1' if u in w else '0' for u in range(1,n+1)),sep='\t',file=o)
