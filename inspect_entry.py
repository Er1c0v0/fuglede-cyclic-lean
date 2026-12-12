#!/usr/bin/env python3
"""Audit one public theorem in isolation. Run after 'lake build Fuglede'."""
from pathlib import Path
import argparse, hashlib, json, os, subprocess as sp, tempfile
ROOT=Path(__file__).resolve().parent
allowed={'propext','Classical.choice','Quot.sound'}

def check(cond,reason):
    if not cond:
        raise SystemExit(reason)

def examine(file,entry):
    names={0:''}
    list_thms=set()
    got=set()
    dig=hashlib.sha256()
    with file.open('rb') as f:
        for row in f:
            dig.update(row)
            if row.startswith(b'{"in":'):
                entry_name=json.loads(row)
                ref=entry_name.get('str',entry_name.get('num'))
                parent=names[ref['pre']]
                suffix=ref.get('str',str(ref.get('i')))
                names[entry_name['in']]=parent+'.'+suffix if parent else suffix
            elif row.startswith(b'{"axiom":'):
                got.add(names[json.loads(row)['axiom']['name']])
            elif row.startswith(b'{"thm":'):
                list_thms.add(names[json.loads(row)['thm']['name']])
    print('Entry',entry,'bytes',file.stat().st_size,flush=True)
    print('SHA-256',dig.hexdigest(),flush=True)
    check(entry in list_thms,'Main theorem absent from export')
    check(got<=allowed,'Extra axioms '+str(got-allowed))
    print('Axioms',sorted(got))
    for prefix in ['Independent.','Cofactor.','FugledeCyclic.']:
        group=sorted(n for n in list_thms if n.startswith(prefix))
        print('Named theorem records starting with',prefix,len(group))
        for n in group:print(n)
    print('Other libraries, generated declarations and private names are not itemized.')
    for name in ['Independent.remaining_size','Independent.three_prime_tiles',
                 'Cofactor.exclude_cofactor','Cofactor.three_prime_all',
                 'Independent.remaining_narrow','Independent.Case210.no_210',
                 'Independent.Case210.all_three','FugledeCyclic.transfer',
                 'Independent.Case210.structural_all','Independent.Case210.structural_unitary',
                 'Independent.three_prime_all_unitary','Cofactor.Shared.common_unitary',
                 'Cofactor.Shared.three_prime_common','Cofactor.Shared.tail_power_common',
                 'Independent.Sizes.gram_unitary','Independent.Sizes.gram_all',
                 'Cofactor.Cubic.flexible_common','Cofactor.Cubic.transfer_common']:
        print('Export membership',name,name in list_thms)
    print('Entries describe the leanexport output. They are not a count of original results.',flush=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--entry',default='Independent.three_prime_all_unitary')
    p.add_argument('--strict',action='store_true')
    opts=p.parse_args()
    env=os.environ.copy()
    env.setdefault('LEAN_NUM_THREADS','1')
    with tempfile.TemporaryDirectory(prefix='entry-',dir=ROOT/'.lake') as d:
        data=Path(d)/'entry.ndjson'
        with data.open('wb') as out:
            sp.run(['lake','env','leanexport','Fuglede','--',opts.entry],
                   cwd=ROOT,env=env,stdout=out,check=True)
        examine(data,opts.entry)
        if opts.strict:
            sp.run(['lake','env','leanchecker-paranoid','--from-export',str(data)],
                   cwd=ROOT,env=env,check=True)
            print('Single-entry strict replay passed.')
if __name__=='__main__':
    main()
