"""Check the vendored sources and the complete import graph of a given Lean target.
Use --compiled to check the private source-build receipts against current sources.
No files in the proof or build directory are modified.
"""
import argparse, hashlib, os, re, subprocess
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument('--compiled',action='store_true')
parser.add_argument('--output',type=Path,default=Path('build/standalone'))
parser.add_argument('targets',nargs='+')
args = parser.parse_args()
base = Path(__file__).resolve().parents[1]
os.chdir(base)
sha = lambda b:hashlib.sha256(b).hexdigest()

def require(ok,where):
    if not ok: raise SystemExit(f'Verification failed at {where}')

pin = {}
for line in Path('logs/upstream-deps.tsv').read_text().splitlines():
    rel,oid,digest = line.split('\t')
    f = Path('vendor',rel)
    require(f not in pin and f.resolve().is_relative_to(base/'vendor/OAI'),f)
    data = f.read_bytes()
    require(sha(data)==digest,f)
    require(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==oid,f)
    pin[f]=digest
require(len(pin)==736 and set(pin)==set(Path('vendor/OAI').rglob('*.lean')),'upstream source list')
print('verified vendored source hashes',len(pin))

pattern = re.compile(r'^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)',re.M)
forbidden = re.compile(rb'\b(?:axiom|sorry|admit|native_decide|unsafe|extern|implemented_by|sorryAx|ofReduceBool|ofReduceNat)\b')
flags = set(Path('logs/upstream-flags.tsv').read_text().splitlines())
require(len(flags)==2,'upstream comment list')
version=subprocess.check_output(['lean','--version'])
salt=version+Path('lake-manifest.json').read_bytes()+Path('scripts/source-build.py').read_bytes()
receipts={}
visiting=set()
stats={'bytes':0,'local':0,'vendor':0}
def visit(mod):
    if mod in receipts: return receipts[mod]
    require(mod not in visiting,mod)
    fp = Path(*mod.split('.')).with_suffix('.lean')
    sources=[root/fp for root in (Path('.'),Path('relative'),Path('vendor')) if (root/fp).is_file()]
    if not sources:
        require(mod.split('.')[0] in {'Mathlib','Lean','Std','Init','Qq','Aesop','Batteries'},mod)
        return ''
    require(len(sources)==1,mod)
    f=sources[0]
    visiting.add(mod)
    data=f.read_bytes()
    stats['bytes']+=len(data)
    stats['vendor' if f in pin else 'local']+=1
    for m in forbidden.finditer(data):
        i=data.count(b'\n',0,m.start())+1
        line=data.splitlines()[i-1].decode().strip()
        require(f in pin and f'{f.relative_to("vendor")}\t{i}\t{line}' in flags,f'{f}:{i}')
    imports=pattern.findall(data.decode())
    deps=''.join(visit(x) for x in imports)
    visiting.remove(mod)
    tag=sha(salt+data+deps.encode())
    if args.compiled:
        obj=args.output/fp.with_suffix('.olean')
        stamp=obj.with_suffix('.checked')
        require(stamp.exists() and obj.exists(),obj)
        require(stamp.read_text().splitlines()==[tag,sha(obj.read_bytes())],stamp)
        log=obj.with_suffix('.log').read_text()
        require(not re.search('error[:(]|sorryAx|declaration uses .sorry.',log),obj)
    receipts[mod]=tag
    return tag

for m in args.targets:
    require(visit(m),m)
    print('target',m,receipts[m])
print('import closure',len(receipts),stats,'compiled receipts checked',args.compiled)
