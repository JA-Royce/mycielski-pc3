"""Re-elaborate all Lean source bodies in clean, dependency-ordered batches.

Only mathlib and the Lean distribution are external dependencies. The split
of Audit209 moves its Std-only print/check commands into the Std batch.
Use lake build Mycielski to check the per-file import boundaries separately.
"""
import argparse, os, pathlib, re, subprocess, tempfile, hashlib, json
P = pathlib.Path
ROOT=P(__file__).resolve().parents[1]
S=ROOT/'Lean'
STD='Projection205 ColorPair207 PairCNF207 Residual208 Tight208 Audit207 Audit208 Boxes209 Raw209 Weight209 Lower209 Upper209'.split()
PC='PEqualNP.Defs.ProofComplexityPC3 PC208 Quartic208 Winding208 AuditPC Base209 Column209 Moments209 Four209 Pin209 Bridge209 Transfer209 Audit209 Walk210 Cubic210 Five210 Move210 Layers210 Grid210 Seed210 Correction210 Cancel210 Local210 Raise210 Family210 Criterion210 Transfer210 Lift210 Height210 Audit210 Upper211 Cycle211 Bridge211 Steps212 Results212 Next212 Parity212 MainTheorems'.split()
SRC={'.'.join(p.relative_to(S).with_suffix('').parts):p.read_text(encoding='utf8') for p in S.rglob('*.lean')}
if set(STD+PC)!=set(SRC) or len(STD+PC)!=len(SRC):raise RuntimeError('module inventory changed')
def std_query(s):
    return s.startswith('#') and ('Boxes209.' in s or 'Balance209.' in s)
def merged(batch):
    group=PC if batch=='pc' else STD
    imports,units,seen=[],[],set()
    for mod in group:
        body=[]
        for line in SRC[mod].splitlines():
            if line.startswith('import '):
                target=line.split()[1]
                if target in SRC:
                    if target not in seen and (mod,target)!=('Audit209','Upper209'):
                        raise RuntimeError('bad order '+target+' in '+mod)
                elif line not in imports:imports.append(line)
            elif mod!='Audit209' or not std_query(line):body.append(line)
        units.extend(['-- source '+mod,'section',*body,'end',''])
        seen.add(mod)
    if batch=='std':units.extend(x for x in SRC['Audit209'].splitlines() if std_query(x))
    return '\n'.join(imports+units)+'\n'
def audit(log,code):
    rows=[s for s in log.splitlines() if 'depends on axioms:' in s or 'does not depend on any axioms' in s]
    need=len(re.findall(r'(?m)^#print axioms ',code))
    if len(rows)!=need:raise ValueError(('audit count',len(rows),need))
    for row in rows:
        if 'does not depend' in row:continue
        ids=set(row.split('axioms: [')[-1].rstrip(']').split(', '))
        if ids-{'propext','Classical.choice','Quot.sound'}:raise ValueError(row)
    return rows
def run(batch,env,wd):
    code=merged(batch)
    name='Verify'+batch.upper()
    (wd/(name+'.lean')).write_text(code,encoding='utf8')
    print('SOURCE',batch,len(PC if batch=='pc' else STD),hashlib.sha256(code.encode()).hexdigest(),flush=True)
    args=['lean','-j2','-s65536','-DwarningAsError=true','-DElab.async=false','-o',name+'.olean',name+'.lean']
    p=subprocess.run(args,cwd=wd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(p.stdout,flush=True)
    p.check_returncode()
    print('PASSED',batch,len(audit(p.stdout,code)),'axiom queries',flush=True)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('batch',choices=['pc','std','all'],default='all',nargs='?')
    ap.add_argument('--packages',type=P,default=ROOT/'.lake/packages')
    args=ap.parse_args()
    version=subprocess.check_output(['lean','--version'],text=True,cwd=ROOT)
    if 'version 4.36.0,' not in version: raise ValueError(version)
    print(version,flush=True)
    env=dict(os.environ)
    env['ELAN_TOOLCHAIN']=(ROOT/'lean-toolchain').read_text().strip()
    env['LEAN_PATH']=''
    env['LEAN_NUM_THREADS']='2'
    if args.batch!='std':
        paths=[]
        for pkg in json.loads((ROOT/'lake-manifest.json').read_text())['packages']:
            d=args.packages.resolve()/pkg['name']
            actual=subprocess.check_output(['git','-C',d,'rev-parse','HEAD'],text=True).strip()
            if actual!=pkg['rev']:raise ValueError(pkg['name'])
            paths.append(str(d/'.lake/build/lib/lean'))
            print('DEPENDENCY',pkg['name'],actual,flush=True)
        env['LEAN_PATH']=os.pathsep.join(paths)
    with tempfile.TemporaryDirectory(prefix='gmclean-') as tmp:
        for part in ['pc','std'] if args.batch=='all' else [args.batch]:run(part,env,P(tmp))
if __name__=='__main__':main()
