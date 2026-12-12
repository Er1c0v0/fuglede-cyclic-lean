#!/usr/bin/env python3
"""从交付的 Lean 源码重编译项目，检查定理、公理并选择性复核导出的证明。"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ENV = os.environ.copy()
ENV.setdefault('LEAN_NUM_THREADS', '2')
AXIOMS = {'propext','Classical.choice','Quot.sound'}


def sha256(path):
    digest = hashlib.sha256()
    with open(path,'rb') as stream:
        for block in iter(lambda:stream.read(1048576), b''):
            digest.update(block)
    return digest.hexdigest()


def check(ok, detail):
    if not ok:
        raise SystemExit('未通过　' + detail)


def execute(args, *, directory=ROOT, env=ENV, show=True, to=None, expected=True):
    args = list(map(str, args))
    if show:
        print('$ ' + ' '.join(args), flush=True)
    p = subprocess.run(args, cwd=directory, env=env, stdout=(to if to else subprocess.PIPE),
                       stderr=subprocess.PIPE, text=True, encoding='utf-8', errors='replace')
    if p.stderr and (show or p.returncode != 0):
        print(p.stderr.rstrip(), file=sys.stderr, flush=True)
    if show and p.stdout:
        print(p.stdout.rstrip(), flush=True)
    if expected:
        check(p.returncode == 0, '命令退出码 ' + str(p.returncode) + '，命令为 ' + args[0])
    return p


def modules(root='Fuglede'):
    result = {}
    def visit(module):
        if module in result or not (module == root or module.startswith(root+'.')):
            return
        path=Path(*module.split('.')).with_suffix('.lean')
        text=(ROOT/path).read_text(encoding='utf8')
        for name in re.findall(r'(?m)^\s*(?:public\s+)?import\s+(\S+)',text):
            visit(name)
        result[module]=path
    visit(root)
    return result


def check_export(tmp, env, names):
    data=tmp/'proof.ndjson'
    with data.open('w',encoding='utf8') as f:
        execute(['leanexport','Fuglede','--',*names],env=env, directory=tmp,to=f)
    print('SHA-256',sha256(data),'bytes',data.stat().st_size,flush=True)
    check(data.stat().st_size > 10000,'证明对象为空或异常小')
    opts={'export_file_path':str(data),'use_stdin':False,'permitted_axioms':sorted(AXIOMS),
          'unpermitted_axiom_hard_error':True,'nat_extension':True,'string_extension':True,
          'num_threads':2,'print_success_message':True,'pp_to_stdout':True,'pp_declars':[]}
    (tmp/'nanoda.json').write_text(json.dumps(opts,ensure_ascii=False),encoding='utf8')
    commands=[['leanchecker','--from-export',data.name],
              ['leanchecker-paranoid','--from-export',data.name],
              ['nanoda_bin','nanoda.json'],['lean4lean','--import',data.name],
              ['con-leche',data.name],['con-ron',data.name]]
    fails=[]
    for cmd in commands:
        if not shutil.which(cmd[0],path=env['PATH']):
            print('缺少检查器',cmd[0])
            fails.append(cmd[0])
            continue
        result=execute(cmd,directory=tmp,env=env,expected=False)
        if result.returncode != 0:
            fails.append(cmd[0])
        else:
            print('通过　'+cmd[0],flush=True)
    check(not fails,'未成功的检查器 '+', '.join(fails))
    print('同一份证明对象已通过 6 种检查配置。')


def main():
    opts=argparse.ArgumentParser(description=__doc__)
    opts.add_argument('--all-kernels',action='store_true',help='附加证明导出并运行六种检查配置')
    args=opts.parse_args()
    check(shutil.which('lake') is not None,'找不到 Lake，请先启用项目要求的 Lean 工具链')
    tool=(ROOT/'lean-toolchain').read_text().strip().split(':v')[-1]
    ver=execute(['lake','env','lean','--version'])
    check('version '+tool+',' in ver.stdout,'Lean 版本和 lean-toolchain 不一致')
    manifest=json.loads((ROOT/'lake-manifest.json').read_text(encoding='utf8'))
    pkgs=ROOT/manifest['packagesDir']
    for pkg in manifest['packages']:
        folder=pkgs/pkg['name']
        if pkg.get('type')!='git': continue
        got=execute(['git','rev-parse','HEAD'],directory=folder,show=False).stdout.strip()
        check(got==pkg['rev'],pkg['name']+' 依赖版本不符')
        dirty=execute(['git','status','--porcelain','--untracked-files=no'],directory=folder,show=False).stdout
        check(not dirty.strip(),pkg['name']+' 已跟踪的依赖文件有改动')
        print('版本匹配',pkg['name'],got,flush=True)
    execute(['lake','build','Fuglede'])
    env=ENV.copy()
    paths=execute(['lake','env','printenv','LEAN_PATH'],show=False).stdout.strip().split(os.pathsep)
    deps=[str(Path(d).resolve()) for d in paths if Path(d).resolve()!=(ROOT/'.lake/build/lib/lean').resolve()]
    check(len(deps)<len(paths),'未能从 LEAN_PATH 剔除项目原有编译目录')
    env['PATH']=execute(['lake','env','printenv','PATH'],show=False).stdout.strip()
    with tempfile.TemporaryDirectory(prefix='replay-',dir=ROOT/'.lake') as temp:
        tmp=Path(temp)
        env['LEAN_PATH']=os.pathsep.join([str(tmp/'build')]+deps)
        # Compile the exact user-facing specification before any submitted module.
        # No code, notation or local instance from the submission is imported here.
        (tmp/'build').mkdir()
        spec=ROOT/'review/ReviewSpec.lean'
        shutil.copyfile(spec,tmp/spec.name)
        execute(['lean','-j2','-R','.',spec.name,'-o','build/ReviewSpec.olean'],directory=tmp,env=env)
        print('已独立编译仅用 Mathlib 表述的目标命题。')
        own=modules()
        for module,path in own.items():
            (tmp/path).parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(ROOT/path,tmp/path)
            out=Path('build')/path.with_suffix('.olean')
            (tmp/out).parent.mkdir(parents=True,exist_ok=True)
            print(sha256(tmp/path),str(path))
            r=execute(['lean','-j2','-R','.',path,'-o',out],directory=tmp,env=env)
            check('declaration uses'+' \x27sorry\x27' not in r.stdout+r.stderr,'存在未完成的声明')
        audit=(ROOT/'Audit.lean').read_text(encoding='utf8')
        names=list(dict.fromkeys(re.findall(r'(?m)^\s*#print\s+axioms\s+([\w.\u0080-\uffff]+)',audit)))
        check('Independent.large_prime' in names,'未找到预期基线定理')
        (tmp/'Scope.lean').write_text('import Fuglede\n'+'\n'.join('#check '+n+'\n#print axioms '+n for n in names)+'\n',encoding='utf8')
        report=execute(['lean','-j2','Scope.lean'],directory=tmp,env=env).stdout
        for n in names:
            got=re.search(re.escape(n)+r"' depends on axioms:\s*\[([^\]]*)\]",report)
            if got is None:
                check("'"+n+"' does not depend on any axioms" in report,'公理检查无结果 '+n)
            else:
                ax={a.strip() for a in got.group(1).split(',')}
                check(ax<=AXIOMS,'额外公理 '+n+' '+str(ax-AXIOMS))
        print('公理检查通过，入口数',len(names))
        for expected in sorted((ROOT/'review').glob('Expected*.lean')):
            shutil.copyfile(expected,tmp/expected.name)
            execute(['lean','-j2',expected.name],directory=tmp,env=env)
        if (ROOT / 'Routes').is_dir():
            shutil.copytree(ROOT / 'Routes',tmp / 'Routes')
            execute(['python3','Routes/check_imports.py'],directory=tmp,env=env)
            for entry in sorted((tmp/'Routes').glob('By*.lean')):
                execute(['lean','-j1','Routes/'+entry.name],directory=tmp,env=env)
            print('复验通过，各个矩阵入口与导入关系均已核对。')
        # The negative control uses a different set size, with all other inputs unchanged.
        shutil.copyfile(ROOT/'review/AbnormalCardinality.txt',tmp/'Negative.lean')
        bad=execute(['lean','-j2','Negative.lean'],directory=tmp,env=env,show=False,expected=False)
        err=bad.stdout+bad.stderr
        check(bad.returncode!=0 and 'Type mismatch' in err and
              'Independent.two_odd_primes' in err and '2 * q * r + 1' in err,
              '未能观察到预设的基数不匹配')
        print('反向测试通过。把集合大小改成 2qr+1 后，原定理出现预期的类型不匹配。')
        # A separate audit file checks both directions of the basic representation equivalences.
        roots=['Fuglede']
        referee=ROOT/'review/RefereeCheck.lean'
        if referee.exists():
            shutil.copyfile(referee,tmp/referee.name)
            rr=execute(['lean','-j1','-R','.',referee.name,'-o','build/RefereeCheck.olean'],directory=tmp,env=env)
            for nm in ('column_iff','row_iff','paves_iff','all_sizes','two_sides','residual_for_pair','propagate','unequal_values'):
                test=re.search(r"'FugledeReferee\."+nm+r"' depends on axioms:\s*\[([^\]]*)\]",rr.stdout)
                check(test is not None and set(y.strip() for y in test.group(1).split(','))<=AXIOMS,
                      '独立审稿文件的公理检查异常 '+nm)
            roots.append('RefereeCheck')
        # Read the independent acceptance argument separately from the proof being checked.
        if (ROOT/'Fuglede/CofAll.lean').exists():
            interfaces={'ExampleChecks':['Examples.check12','Examples.image4500','Examples.check4500','Examples.divide_by_five'],
                        'CofactorInterface':['Interface.exact_reduction'],
                        'CofactorAcceptance':['Acceptance.fills_exclusion','Acceptance.from_exclusion','Acceptance.direct','Acceptance.no_210']}
            for key,checks in interfaces.items():
                reviewer=ROOT/'review'/(key+'.lean')
                shutil.copyfile(reviewer,tmp/reviewer.name)
                rr=execute(['lean','-j1','-R','.',reviewer.name,'-o','build/'+key+'.olean'],directory=tmp,env=env)
                for nm in checks:
                    test=re.search(r"'FugledeReferee\."+re.escape(nm)+r"' depends on axioms:\s*\[([^\]]*)\]",rr.stdout)
                    check(test is not None and set(y.strip() for y in test.group(1).split(','))<=AXIOMS,
                          '独立归约的公理检查异常 '+nm)
                roots.append(key)
        log=execute(['leanchecker','-v',*roots],directory=tmp,env=env)
        replayed={ln.split()[1] for ln in (log.stdout+log.stderr).splitlines() if ln.startswith('replaying ')}
        check(set(own)<=replayed,'有本地模块未重放 '+str(set(own)-replayed))
        print('隔离重编译及内核重放通过，模块数',len(own))
        check(set(roots)<=replayed,'未成功重放全部入口')
        if args.all_kernels:
            check_export(tmp,env,names)
    print('验收脚本运行结束，学术原创性仍需文献比对。')


if __name__=='__main__':
    main()
