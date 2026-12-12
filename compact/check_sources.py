"""Check local Lean import closure and the recorded declaration lists.

Run at the package root. This checks provenance and the source index.
The Lean compiler and leanchecker perform the mathematical checks.
"""
from pathlib import Path
import re

root = Path(__file__).resolve().parent
packages = {'Fuglede.' + path.stem: path for path in (root/'Fuglede').glob('*.lean')}
packages['Fuglede'] = root/'Fuglede.lean'
def require(ok,message):
    if not ok:
        raise ValueError(message)
graph = {}
index = []
for name, path in sorted(packages.items()):
    pathtext = path.read_text(encoding='utf-8')
    graph[name] = []
    stack = []
    for i,line in enumerate(pathtext.splitlines(),1):
        if line.startswith(('public import ','import ')):
            dep=line.split()[-1]
            if not dep.startswith('FugledeCyclic.'):
                require(dep in packages, f'Unexpected local import {dep}')
                graph[name].append(dep)
        if line.startswith('namespace '):
            stack.append(line.split()[1])
        if line.startswith('end '):
            require(stack.pop()==line.split()[1], f'Unbalanced namespace in {path.name}')
        if line.startswith('theorem '):
            index.append(('.'.join(stack+[line.split()[1]]),str(path.relative_to(root)),i))
        if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',line):
            raise ValueError(f'Check restricted term in {path}:{i}')
    require(not stack,f'Namespace not closed in {path.name}')
def closure(entry):
    pending=[entry]
    seen=set()
    while pending:
        node=pending.pop()
        if node not in seen:
            seen.add(node)
            pending.extend(graph[node])
    return seen

proof=closure('Fuglede.Main')
powers=closure('Fuglede.AllPowers')
extra={'Fuglede.'+x for x in ['MiddleCount','MiddleGap','MiddleOrth','MiddleCap','MiddleUnique','AllPowers']}
require(graph['Fuglede']==['Fuglede.Main','Fuglede.AllPowers'],'Unexpected library root')
require(len(proof)==33 and powers-proof==extra, 'Unexpected extra proof modules')
require('Fuglede.Main' not in powers and 'Fuglede.Classify' not in powers and
        'Fuglede.CubicMain' not in powers and 'Fuglede.CofAll' not in powers,
        'The unrestricted-exponent proof imports another global result')
require(powers==closure('Fuglede.CubicPosition')|extra, 'Unexpected power-case imports')
require(proof|powers==set(packages)-{'Fuglede'}, 'Unused local proof module or unexpected import')
require(closure('Fuglede')==set(packages),'Root misses a module')
axes=closure('Fuglede.CofAll')
digit=closure('Fuglede.CubicMain')
odd=closure('Fuglede.OddPowerCommon')
require('Fuglede.Classify' not in axes|digit|odd,'A branch imports the final classification')
require(not any(n.startswith('Fuglede.Cubic') for n in axes),'Axes use the one-digit theorem')
require(not any(n.startswith('Fuglede.Cof') for n in digit|odd),'Digit reduction uses the axes')
require(not any(n in packages for n in [
    'Fuglede.MultiResidual','Fuglede.SizeResidual','Fuglede.AllPrimes',
    'Fuglede.BinaryAll','Fuglede.Complete','Fuglede.CofCommon']),
    'An earlier global implication was imported')
recorded=(root/'DeclarationIndex.tsv').read_text(encoding='utf-8').splitlines()[1:]
require(sorted(recorded)==sorted(f'{n}\t{path}\t{i}' for n,path,i in index),'Declaration index differs')
names={n for n,path,i in index}
listed=[line.split()[2] for line in (root/'Audit.lean').read_text().splitlines()
        if line.startswith('#print axioms ')]
require(set(listed)==names and len(listed)==len(names)==len(index),'Incomplete theorem audit')
audit=(root/'Verified-axioms.txt').read_text().splitlines()
require(len(audit)==len(listed),'Different number of theorem checks')
for expected, line in zip(listed,audit):
    if line == f"'{expected}' does not depend on any axioms":
        continue
    m=re.fullmatch(r"'(.*)' depends on axioms: \[(.*)\]",line)
    require(m is not None and m.group(1)==expected,'Unexpected audit result for '+expected)
    require(set(m.group(2).split(', ')) <= {'propext','Classical.choice','Quot.sound'},
            'Unexpected axioms for '+expected)
checks=[line.split()[1].lstrip('@') for line in (root/'Types.lean').read_text().splitlines()
        if line.startswith('#check ')]
reported=[line.split()[0].lstrip('@') for line in (root/'Verified-types.txt').read_text().splitlines()
        if re.match(r'^@?(Fuglede|Independent|Cofactor|Short)\.',line)]
require(reported==checks and set(checks)<=names,'Type list differs')
print('Local modules including root',len(packages))
print('Theorem declarations and axiom queries',len(names))
print('Explicit theorem types',len(checks))
for title,branch in [('Axis argument',axes),('One digit',digit),('Odd sizes',odd),('All powers',powers)]:
    print(title, ' '.join(sorted(x.removeprefix('Fuglede.') for x in branch)))
