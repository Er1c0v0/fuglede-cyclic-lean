#!/usr/bin/env python3
"""复验可选反向与三素数平方阶等价命题。下载模式仅读取固定版本的研究源码。"""
from pathlib import Path
import argparse, hashlib, io, json, os, re, shutil, subprocess, sys, tempfile, urllib.request, zipfile
sys.dont_write_bytecode = True
from verify import ROOT, check, execute, sha256, AXIOMS

reverse = ROOT/'reverse'
pin='46d697305f341e62fa11aa3f5deee20bbf3e4914'
repository='https://github.com/infinityscroll/coven-meyerowitz-t2'
source_manifest=json.loads((reverse/'sources.json').read_text(encoding='utf8'))
check(source_manifest['repository']==repository and source_manifest['commit']==pin,'上游版本未锁定')
check(len(source_manifest['modules'])==30,'循环 T2 清单不完整')

def original_sources(folder):
    """Extract exactly 30 allowlisted UTF-8 source files. No upstream script is run."""
    expected={}
    for m in source_manifest['modules']:
        path=m['path']
        check(re.fullmatch(r'formal/[A-Za-z0-9_]+\.lean',path) is not None,'来源目录异常')
        expected['coven-meyerowitz-t2-'+pin+'/'+path]=m
    folder.mkdir()
    print('获取 Prajapati 固定版的循环 T2 源码。',flush=True)
    u='https://codeload.github.com/infinityscroll/coven-meyerowitz-t2/zip/'+pin
    failure=None
    for _ in range(2):
        try:
            with urllib.request.urlopen(u,timeout=60) as stream:
                data=stream.read(32000001)
            check(len(data)<=32000000,'源码存档大小异常')
            with zipfile.ZipFile(io.BytesIO(data)) as z:
                archive=set(z.namelist())
                check(expected.keys()<=archive,'找不到原始文件')
                for name,m in expected.items():
                    check(z.getinfo(name).file_size<2000000,'单文件超出合理大小')
                    content=z.read(name)
                    check(hashlib.sha256(content).hexdigest()==m['source_sha256'],'下载的模块与清单不符')
                    (folder/Path(name).name).write_bytes(content)
            print('30 个原始文件的 SHA-256 全部相符。',flush=True)
            return folder
        except (OSError,zipfile.BadZipFile) as err:
            failure=err
    raise SystemExit('无法读取公开归档，可用 --source 指定固定版的原始目录。'+str(failure))

def six_checks(base,env,names):
    def run(args,**kw): return execute(args,directory=base,env=env,**kw)
    data=base/'equivalence.ndjson'
    with data.open('w',encoding='utf8') as dest:
        run(['leanexport','CyclicEquivalence','--',*names],to=dest)
    digest=sha256(data)
    print('SHA-256',digest,'bytes',data.stat().st_size,flush=True)
    check(data.stat().st_size>10000,'证明导出不完整')
    cfg={'export_file_path':str(data),'use_stdin':False,'permitted_axioms':sorted(AXIOMS),
         'unpermitted_axiom_hard_error':True,'nat_extension':True,'string_extension':True,
         'num_threads':2,'print_success_message':True,'pp_to_stdout':True,'pp_declars':[]}
    (base/'nanoda.json').write_text(json.dumps(cfg),encoding='utf8')
    checks=[['leanchecker','--from-export',data.name],
            ['leanchecker-paranoid','--from-export',data.name],
            ['nanoda_bin','nanoda.json'],['lean4lean','--import',data.name],
            ['con-leche',data.name],['con-ron',data.name]]
    for cmd in checks:
        run(cmd)
        print('通过　'+cmd[0],flush=True)
    print('双向入口的同一份证明对象已通过 6 种检查配置。',flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    src=parser.add_mutually_exclusive_group(required=True)
    src.add_argument('--fetch',action='store_true',help='临时下载已固定的 Prajapati 上游源码')
    src.add_argument('--source',type=Path,help='已固定的上游目录或其中的 formal 目录')
    parser.add_argument('--all-kernels',action='store_true')
    opt=parser.parse_args()
    check(shutil.which('lake') is not None,'需要 Lake')
    execute(['lake','build','Fuglede'])
    env=os.environ.copy()
    env.update(LEAN_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
    env['LEAN_PATH']=execute(['lake','env','printenv','LEAN_PATH'],show=False).stdout.strip()
    env['PATH']=execute(['lake','env','printenv','PATH'],show=False).stdout.strip()
    deps=json.loads((ROOT/'lake-manifest.json').read_text(encoding='utf8'))
    for p in deps['packages']:
        repo=ROOT/'.lake/packages'/p['name']
        got=execute(['git','rev-parse','HEAD'],directory=repo,show=False).stdout.strip()
        check(got==p['rev'],'依赖版本有误 '+p['name'])
        check(not execute(['git','status','--porcelain','--untracked-files=no'],directory=repo,show=False).stdout.strip(),'依赖文件变更')
    with tempfile.TemporaryDirectory(prefix='equiv-',dir=ROOT/'.lake') as new:
        tmp=Path(new).resolve()
        origin=opt.source.resolve() if opt.source else original_sources(tmp/'original')
        run=tmp/'work'
        print('锁定上游版本',pin,flush=True)
        print('开始复编反向模块。',flush=True)
        r=execute([sys.executable,'-B',reverse/'verify.py','--source',origin,
                   '--forward-build',ROOT/'.lake/build/lib/lean','--keep',run],
                  env=env,show=False,expected=False)
        print(r.stdout,flush=True)
        check(r.returncode==0,'反向复编未通过')
        local=run/'compiled'
        env['LEAN_PATH']=str(local)+os.pathsep+env['LEAN_PATH']
        for stem in ('SpecEquivalence','ExpectedEquivalence'):
            shutil.copyfile(ROOT/'review/equivalence'/(stem+'.lean'),tmp/(stem+'.lean'))
            execute(['lean','-j1','-R','.',stem+'.lean','-o','work/compiled/'+stem+'.olean'],env=env,directory=tmp)
        modules=[Path(m['path']).stem for m in source_manifest['modules']]
        modules+=['TileMasks','TileSpectrum','CyclicReverse','CyclicEquivalence']
        replay=execute(['leanchecker','-v',*modules],env=env,directory=tmp)
        for m in modules:check('replaying '+m in replay.stdout,'缺少模块重放 '+m)
        print('复验通过，30 个外部适配模块与 4 个桥接模块已重放。',flush=True)
        if opt.all_kernels:
            six_checks(tmp,env,['Independent.Reverse.'+n for n in
                     ('cyclic_common','cyclic_orthogonal','explicit_pair','tile_to_spectral',
                      'tile_to_unitary','three_square_iff','three_square_holds','literal_equivalence')])
        print('已核验一般阶反向和三素数平方阶等价命题。',flush=True)

if __name__=='__main__':
    main()
