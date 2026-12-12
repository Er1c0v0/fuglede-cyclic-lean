#!/usr/bin/env python3
"""Verify the shorter proof in an empty build directory, without importing the longer proof."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess as sp
import sys
import tempfile

root = Path(__file__).resolve().parent
src = root/'compact'
allowed = {'propext','Classical.choice','Quot.sound'}

def need(ok, message):
    if not ok:
        raise SystemExit(message)

def run(cmd, cwd, env, *, quiet=False, output=None):
    print('$',' '.join(cmd),flush=True)
    proc = sp.run(cmd,cwd=cwd,env=env,stdout=output or sp.PIPE,stderr=sp.PIPE,text=True)
    if (proc.returncode or not quiet) and proc.stdout:
        print(proc.stdout.rstrip(),flush=True)
    if proc.stderr:
        print(proc.stderr.rstrip(),file=sys.stderr,flush=True)
    proc.check_returncode()
    return proc.stdout

def exports(tmp, env, names):
    data = tmp/'compact.ndjson'
    with data.open('w',encoding='utf-8') as dest:
        run(['leanexport','Bundle','--',*names],tmp,env,output=dest)
    need(data.stat().st_size>10000, 'Unexpectedly small export')
    digest = hashlib.sha256()
    with data.open('rb') as f:
        for block in iter(lambda:f.read(1<<20),b''):
            digest.update(block)
    print('Export SHA-256',digest.hexdigest(),'bytes',data.stat().st_size,flush=True)
    config={'export_file_path':str(data),'use_stdin':False,'permitted_axioms':sorted(allowed),
            'unpermitted_axiom_hard_error':True,'nat_extension':True,'string_extension':True,
            'num_threads':2,'print_success_message':True,'pp_to_stdout':True,'pp_declars':[]}
    (tmp/'nanoda.json').write_text(json.dumps(config))
    for cmd in [['leanchecker','--from-export',data.name],
                ['leanchecker-paranoid','--from-export',data.name],
                ['nanoda_bin','nanoda.json'],['lean4lean','--import',data.name],
                ['con-leche',data.name],['con-ron',data.name]]:
        run(cmd,tmp,env)
    print('All six checks passed on the same compact export.',flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all-kernels',action='store_true')
    opts=parser.parse_args()
    env=dict(os.environ)
    env.setdefault('LEAN_NUM_THREADS','2')
    env.pop('LEAN_PATH',None)
    env.pop('LEAN_SRC_PATH',None)
    env['PYTHONDONTWRITEBYTECODE']='1'
    get=lambda c:run(c,root,env,quiet=True).strip()
    need((src/'lean-toolchain').read_bytes()==(root/'lean-toolchain').read_bytes(),'Toolchains differ')
    tool=(src/'lean-toolchain').read_text().strip().split(':v')[-1]
    need('version '+tool+',' in get(['lake','env','lean','--version']),'Lean version mismatch')
    locked=json.loads((root/'lake-manifest.json').read_text())
    need(json.loads((src/'lake-manifest.json').read_text())['packages']==locked['packages'],
         'The compact proof requires different third-party revisions')
    graph=get([sys.executable,'-B','compact/check_sources.py'])
    need(graph==(src/'ImportGraph.txt').read_text().strip(),'Unexpected import graph')
    print(graph,flush=True)
    order={}
    external=set()
    def visit(name):
        if name in order:return
        if name.startswith(('FugledeCyclic.','Mathlib.')):
            external.add(name)
            return
        need(re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*',name),'Invalid local module name')
        path=Path(*name.split('.')).with_suffix('.lean')
        txt=(src/path).read_text(encoding='utf8')
        for m in re.findall(r'(?m)^\s*(?:public\s+)?import\s+(\S+)',txt):
            visit(m)
        order[name]=path
    for name in ('Statement','Fuglede','Interfaces','PowersInterfaces','Boundary','CheckStatement','CheckPowers','Bundle'):
        visit(name)
    need({'Fuglede.Main','Fuglede.AllPowers','Restriction','CarryShort'}<=set(order),'Missing short-proof inputs')
    need(not {'Fuglede.MultiResidual','Fuglede.CofCommon','Fuglede.SizeResidual',
              'Fuglede.AllPrimes','Fuglede.Complete'} & set(order),'Unexpected earlier result')
    run(['lake','build',*sorted(external)],root,env)
    for pkg in locked['packages']:
        repo=root/locked['packagesDir']/pkg['name']
        got=sp.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip()
        need(got==pkg['rev'],pkg['name']+' revision mismatch')
        need(not sp.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=repo),
             pkg['name']+' contains tracked changes')
    deps=get(['lake','env','printenv','LEAN_PATH']).split(os.pathsep)
    paths=[str(Path(d).resolve())for d in deps if Path(d).is_absolute() and
           Path(d).resolve()!=(root/'.lake/build/lib/lean').resolve()]
    need(len(paths)<len(deps),'Did not exclude the long build directory')
    need(not any((Path(d)/'Fuglede/Main.olean').exists() or
                 (Path(d)/'Fuglede/Complete.olean').exists() for d in paths),
         'A local proof was found on the external dependency path')
    env['PATH']=get(['lake','env','printenv','PATH'])
    with tempfile.TemporaryDirectory(prefix='compact-',dir=root/'.lake')as temp:
        tmp=Path(temp)
        (tmp/'build').mkdir()
        env['LEAN_PATH']=os.pathsep.join([str(tmp/'build')]+paths)
        names=[]
        for name,p in order.items():
            (tmp/p).parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(src/p,tmp/p)
            o=Path('build')/p.with_suffix('.olean')
            (tmp/o).parent.mkdir(parents=True,exist_ok=True)
            report=run(['lean','-j1','-R','.',str(p),'-o',str(o)],tmp,env)
            need('declaration uses'+" 'sorry'" not in report, 'Placeholder in '+name)
            if name=='Bundle':
                wanted=re.findall(r'(?m)^#print axioms\s+(\S+)',(src/p).read_text())
                need(len(wanted)==28,'Unexpected companion axiom list')
                names.extend(wanted)
                for item in wanted:
                    m=re.search(re.escape(item)+r"' depends on axioms:\s*\[([^\]]*)\]",report)
                    if m:need(set(x.strip()for x in m[1].split(','))<=allowed,'Unexpected axiom in '+item)
                    else:need("'"+item+"' does not depend on any axioms" in report,'Missing report '+item)
        for kind in ('Types','Audit'):
            q=kind+'.lean'
            shutil.copyfile(src/q,tmp/q)
            val=run(['lean','-j1',q],tmp,env,quiet=True)
            record='Verified-'+('types' if kind=='Types' else 'axioms')+'.txt'
            need(val==(src/record).read_text(),'Report differs from '+record)
        names+=re.findall(r'(?m)^#print axioms\s+(\S+)',(src/'Audit.lean').read_text())
        need(len(names)==len(set(names))==254,'Missing or duplicate theorem')
        replay=run(['leanchecker','-v','Fuglede','Restriction','CarryShort','Bundle','Statement','CheckStatement','CheckPowers','Boundary','Interfaces','PowersInterfaces'],tmp,env)
        seen={s.split()[1]for s in replay.splitlines()if s.startswith('replaying ')}
        need({'Bundle','Fuglede','CarryShort','Restriction'}<=seen,'Incomplete module replay')
        need(all(m in seen for m in order if m.startswith('Fuglede.')),'Missing compact module')
        print('Verified the short proof, its statements and 254 axiom reports.',flush=True)
        if opts.all_kernels:exports(tmp,env,names)
if __name__=='__main__':
    main()
