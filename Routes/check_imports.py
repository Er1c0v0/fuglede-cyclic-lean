"""Check local module reachability for three proofs and an extension.
Run from the source package with python3 Routes/check_imports.py.
"""
from pathlib import Path
import re

root = Path(__file__).resolve().parent.parent
def closure(file):
    pending, seen = [root / file], set()
    while pending:
        file = pending.pop()
        if file in seen:
            continue
        seen.add(file)
        content = file.read_text(encoding='utf-8')
        for name in re.findall(r'^(?:public )?import (Fuglede(?:\.\w+)*)\s*$', content, re.M):
            path = root / (name.replace('.', '/') + '.lean')
            if not path.is_file():
                raise RuntimeError(f'Local source missing for {name}')
            if name=='Fuglede':
                raise RuntimeError(f'Entry imports every proof through root in {file}')
            pending.append(path)
    return set(p.stem for p in seen if p.parent == root / 'Fuglede')

shared=closure('Fuglede/MultiResidual.lean')
if 'SizeResidual' not in shared or len(shared)!=66:
    raise RuntimeError('Unexpected shared dependency set')
print('Shared local modules',len(shared))
expected={
    'ByAxes':('Complete',8),
    'ByGram':('Case210Complete',15),
    'ByThird':('GramAll',22),
    'ByPowers':('CubicMain',8)
}
seen=set()
statements=set()
for route,(entry,count) in expected.items():
    file=Path('Routes',route+'.lean')
    data=(root/file).read_text(encoding='utf-8')
    if re.findall(r'^(?:public )?import (\S+)',data,re.M)!=['Fuglede.'+entry]:
        raise RuntimeError(f'Unexpected test import in {file}')
    if route!='ByPowers':
        statements.add(data[data.index('example '):data.index(' :=\n  Independent.')])
    mods=closure(file)
    unique=mods-shared
    if not shared <= mods or entry not in unique or len(unique)!=count:
        raise RuntimeError(f'Incomplete or unexpected chain in {file}')
    if seen & unique:
        raise RuntimeError(f'Proof tails intersect in {sorted(seen & unique)}')
    seen.update(unique)
    print(route,'only',len(unique),' '.join(sorted(unique)))
if len(statements)!=1:
    raise RuntimeError('The three matrix-to-bijection tests state different propositions')
print('The three square-order route tests have byte-identical theorem statements')
