"""Run from the extracted directory. Python 3, C++17, Lean 4.36.0."""
from pathlib import Path
import sys, subprocess as sp, tempfile, os

ROOT = Path(__file__).resolve().parent
PROOF = ROOT.parents[1]
DATA = ROOT/'evidence'
CHECK = ROOT/'check'
CXX = os.environ.get('CXX','c++')

def run(argv, cwd, **opts):
    print('+', Path(argv[0]).name, ' '.join(map(str,argv[1:])), flush=True)
    sp.run(argv, cwd=cwd, check=True, **opts)

def compare(a,b):
    if a.read_bytes()!=b.read_bytes():
        raise ValueError('mismatch: '+str(a))
    print('MATCH', b.name, flush=True)

def compile_cxx(temp,src,binname,*flags):
    run([CXX,'-std=c++17','-O3',*flags,src,'-o',temp/binname],temp)

def generate(temp):
    for src,width in [('trace',9),('fast',11)]:
        compile_cxx(temp,ROOT/'search'/(src+'.cpp'),src,'-DW='+str(width))
    run([temp/'trace'],temp)
    compare(temp/'steps9.txt',DATA/'steps9.txt')
    run([temp/'fast','7'],temp)
    compare(temp/'gb11_7.bin',DATA/'gb11_7.bin')

def version():
    v=sp.check_output(['lean','--version'],cwd=PROOF,text=True)
    if 'version 4.36.0,' not in v:raise ValueError(v)
    print(v.strip(),flush=True)

def negative(cmd,cwd,why):
    r=sp.run(cmd,cwd=cwd,capture_output=True,text=True)
    if r.returncode==0 or why not in r.stderr + r.stdout:
        raise ValueError('wrong rejection '+why+' '+r.stderr[:300])
    print('NEGATIVE CONTROL OK',why,flush=True)

def numbers(temp,lean):
    if lean:version()
    for x in ['verify94','verify11','check_trace']:
        compile_cxx(temp,CHECK/(x+'.cpp'),x)
    h94=temp/'h94.bin'
    table=temp/'multiples.bin'
    hints=temp/'steps.bin'
    run([temp/'verify94',DATA/'gm94.basis',h94],temp)
    run([temp/'check_trace','9',DATA/'steps9.txt'],temp)
    run([temp/'verify11',DATA/'gb11_7.bin',table,hints],temp)
    if not lean:return
    for name,args in [('Prior210',[DATA/'gm94.basis',h94]),('Short210',[DATA/'steps9.txt']),
                      ('Addendum210',[DATA/'gm115.json']),('Replay210',[DATA/'gb11_7.bin',table,hints])]:
        src=CHECK/(name+'.lean')
        c=temp/(name+'.c')
        run(['lean','-DwarningAsError=true','-R',CHECK,'-c',c,src],PROOF)
        run(['leanc','-O3','-o',temp/name,c],PROOF)
        run([temp/name,*args],temp)
    bad=temp/'bad'
    bad.write_text('1 0 1 1 0\n')
    negative([temp/'Short210',bad],temp,'factor')
    import json
    k,rows,j=json.loads((DATA/'gm115.json').read_text())
    rows[0]=['edge',0,2]
    bad.write_text(json.dumps([k,rows,j]))
    negative([temp/'Addendum210',bad],temp,'invalid edge')
    bad.write_bytes((DATA/'gb11_7.bin').read_bytes()[:16])
    negative([temp/'Replay210',bad,table,hints],temp,'row end')
    with hints.open('r+b') as f:
        x=f.read(1)[0]; f.seek(0);f.write(bytes([x^1]))
    negative([temp/'Replay210',DATA/'gb11_7.bin',table,hints],temp,'nonzero residue')
    with h94.open('r+b') as f:
        x=f.read(1)[0]; f.seek(0);f.write(bytes([x^1]))
    negative([temp/'Prior210',DATA/'gm94.basis',h94],temp,'nonzero residue')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    from argparse import ArgumentParser
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['numbers','fast','generate'])
    mode=parser.parse_args().mode
    with tempfile.TemporaryDirectory() as tmp:
        folder=Path(tmp).resolve()
        if mode=='generate':
            generate(folder)
        else:
            numbers(folder,mode=='numbers')
    print('PASS',mode)
