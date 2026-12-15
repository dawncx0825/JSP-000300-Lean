"""Check a transitive Lean target from source, retaining only private build outputs.
Run in the mathlib Lake environment. Does not read any sibling project's build.
"""
import argparse, fcntl, hashlib, json, os, resource, subprocess, sys, time
from pathlib import Path
import re

parser=argparse.ArgumentParser()
parser.add_argument('targets',nargs='+')
parser.add_argument('--output',type=Path,default=Path('build/standalone'))
parser.add_argument('--inventory',action='store_true')
args=parser.parse_args()
project=Path(__file__).resolve().parents[1]
os.chdir(project)
src=[project,project/'relative',project/'vendor']
out=args.output.resolve()
if not out.is_relative_to(project/'build'):sys.exit('choose an output directory under build/')
out.mkdir(exist_ok=True,parents=True)
lock=(out/'lock').open('w')
fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
deps={}
roots={}
pattern=re.compile(r'^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)',re.M)
ordered=[]
visiting=set()
def visit(mod):
 if mod in visiting:raise RuntimeError('import cycle at '+mod)
 if mod in deps:return
 visiting.add(mod)
 p=Path(*mod.split('.')).with_suffix('.lean')
 folders=[root for root in src if (root/p).is_file()]
 if not folders:
  if mod.split('.')[0] in {'Mathlib','Lean','Init','Std','Qq','Batteries','Aesop'}:
   visiting.remove(mod)
   return
  raise FileNotFoundError(mod)
 if len(folders)!=1:raise RuntimeError('duplicate source '+mod)
 root=roots[mod]=folders[0]
 deps[mod]=pattern.findall((root/p).read_text())
 for m in deps[mod]: visit(m)
 visiting.remove(mod)
 ordered.append(mod)
for m in args.targets:visit(m)
# Vendor modules have no imports from the application. Keep their internal order.
ordered.sort(key=lambda m: not m.startswith('OAI.'))
assert all(all(d.startswith('OAI.') or d not in deps for d in deps[m])
           for m in ordered if m.startswith('OAI.'))
print('source order:',len(ordered),'modules',flush=True)
(out/'order.txt').write_text('\n'.join(ordered)+'\n')
if args.inventory:sys.exit(0)
os.nice(14)
os.environ['LEAN_NUM_THREADS']='1'
# Keep Lake's dependency search paths but exclude project output directories.
libs=sorted((project/'.lake/packages').glob('*/.lake/build/lib/lean'))
prefix=Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())
if not (project/'.lake/packages/mathlib/.lake/build/lib/lean/Mathlib').is_dir():
 raise RuntimeError('mathlib cache missing, run lake exe cache get first')
os.environ['LEAN_PATH']=os.pathsep.join(str(p) for p in [out,*libs,prefix/'lib/lean'])
sha=lambda b:hashlib.sha256(b).hexdigest()
version=subprocess.check_output(['lean','--version'])
salt=version+(project/'lake-manifest.json').read_bytes()+Path(__file__).read_bytes()
digest={}
start=time.monotonic()
for i,m in enumerate(ordered,1):
 fp=Path(*m.split('.'))
 srcpath=roots[m]/fp.with_suffix('.lean')
 obj=out/fp.with_suffix('.olean')
 obj.parent.mkdir(parents=True,exist_ok=True)
 stamp=obj.with_suffix('.checked')
 digest[m]=sha(salt+srcpath.read_bytes()+''.join(digest[d] for d in deps[m] if d in digest).encode())
 if obj.exists() and stamp.exists() and stamp.read_text().splitlines()==[digest[m],sha(obj.read_bytes())]:
  print('reuse',i,m,flush=True)
  continue
 stamp.unlink(missing_ok=True)
 t=time.monotonic()
 print('start',i,m,flush=True)
 cmd=['lean','-j1','-R',str(roots[m]),'-o',str(obj)]
 if roots[m]==project/'vendor':cmd.append('-DautoImplicit=false')
 cmd.append(str(srcpath))
 log=obj.with_suffix('.log')
 with log.open('w') as f:
  rc=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT).returncode
 info=resource.getrusage(resource.RUSAGE_CHILDREN)
 print('finish',i,m,rc,round(time.monotonic()-t,2),round(info.ru_utime,2),info.ru_maxrss,flush=True)
 if rc:
  print(log.read_text()[:8000],file=sys.stderr)
  sys.exit(rc)
 stamp.write_text(digest[m]+'\n'+sha(obj.read_bytes())+'\n')
print('success',len(ordered),round(time.monotonic()-start,1),flush=True)
