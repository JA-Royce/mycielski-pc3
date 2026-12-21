"""Generate a kernel-checked instance. No oracle for UNSAT is used."""
from core import narrow,thin,dimacs
from pathlib import Path
from detect import need,read
from rect import detect
import sys
def write():
    raw=Path('data/shift9.cnf').read_bytes()
    c=detect(raw);B=narrow(c['boxes'])
    V,E,C=thin(raw,c,B)
    need(dimacs(230,read(raw)[1]).encode()==raw)
    need(dimacs(230,C).encode()==Path('data/core.cnf').read_bytes())
    need(c['bits']==[[i*2+1,i*2+2] for i in range(33)])
    s=['import Boxes209','namespace Boxes209','set_option maxRecDepth 32768',
       'set_option maxHeartbeats 6000000','set_option synthInstance.maxSize 16384']
    def a(z):s.append(z)
    for i,(l,r) in enumerate(B):
        a(f'def b{i} : Box := ({l},{r})')
    def w(i,j):return f'(crosses pr g{j} (a := b{i}) (by decide +kernel))'
    def pack(ps):return '⟨'+','.join(ps)+'⟩'
    def across(i,flip):return pack([w(j,i) if flip else w(i,j) for j in [2,3,4]])
    for z,v,e,A,full in [('771',list(range(33)),c['arcs'],read(raw)[1],'true'),('214',V,E,C,'false')]:
        a(f'def V{z} : List Nat := {v}')
        a(f'def E{z} : List Edge := ['+',\n  '.join(str(tuple(t)) for t in e)+']')
        a(f'def cnf{z} := build {full} V{z} E{z}')
        a(f'def raw{z} : List (List Int) := ['+',\n  '.join(str(list(t)) for t in A)+']')
        a(f'theorem identical{z} : signed cnf{z} = raw{z} := by rfl')
        a(f'theorem size{z} : cnf{z}.length = {z} := by decide +kernel')
        a(f'theorem unsat{z} : ¬ ∃ s, Sat s cnf{z} := by')
        a('  rintro ⟨s,h⟩')
        a(f'  have pr := projection (V := V{z}) (E := E{z}) (full := {full}) h (by decide +kernel)')
        for i in range(7):
            a(f'  have g{i} : Good V{z} E{z} b{i} := by decide +kernel')
            a(f'  have m{i} := goodMask pr g{i}')
        a('  apply impossible _ m2 _ m3 _ m4')
        ab=pack([w(2,3),w(2,4),w(3,4)])
        pre=pack(['_','m0',across(0,False),'_','m1',across(1,False),w(0,1)])
        post=pack(['_','m5',across(5,True),'_','m6',across(6,True),w(5,6)])
        a('  exact ⟨'+ab+',\n    '+pre+',\n    '+post+'⟩')
    a('end Boxes209')
    return '\n'.join(s)+'\n'
if __name__=='__main__':
    target=Path(__file__).resolve().parents[3]/'Lean/Raw209.lean'
    need(target.read_text()==write())
    print('Both raw clause lists matched.')
