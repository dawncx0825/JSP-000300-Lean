"""Serial, resumable replay of a compact head interval.

Run inside the project with its LEAN_PATH and toolchain active. Existing Lean
sources are compared with the deterministic emitter before they can be reused.
"""
from contextlib import redirect_stdout,redirect_stderr
from io import StringIO
import argparse,fcntl,hashlib,json,os,re,subprocess,sys,time
from pathlib import Path
from sieve_heads import generate,SPECIALS

SRC=Path('JSP300')
OUT=Path('build/JSP300')
LOG=Path('logs')

def merge(lo,hi,starts):
    for start in starts:print(f'import JSP300.SieveHeads{start}Part')
    print(f'''
namespace Erdos364.Sieve.Approx.Band.Heads{lo}

theorem checked {{b : ℕ}} (hl : {lo} ≤ b) (hu : b < {hi}) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd''')
    left='hl'
    for i,(start,stop) in enumerate(zip(starts,starts[1:])):
        right='h'+"'"*i
        print(f'  rcases lt_or_ge b {stop} with {right} | {right}')
        print(f'  · exact Heads{start}Part.checked {left} {right} hs ht ha hc hh hd')
        left=right
    prefix='  · ' if len(starts)>1 else '  '
    print(f'''{prefix}exact Heads{starts[-1]}Part.checked {left} hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads{lo}''')

def emit(name,fn,*args,**kwargs):
    src=SRC/(name+'.lean')
    out=StringIO()
    err=StringIO()
    with redirect_stdout(out),redirect_stderr(err):fn(*args,**kwargs)
    if src.exists() and src.read_text()!=out.getvalue():
        raise RuntimeError(f'Existing source differs from the emitter: {src}')
    if not src.exists():src.write_text(out.getvalue())
    if err.getvalue():(LOG/('sieve'+name[5:]+'Data.log')).write_text(err.getvalue())

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def check(name,tool,deps):
    src=SRC/(name+'.lean')
    obj=OUT/(name+'.olean')
    base=LOG/('sieve'+name[5:])
    log=base.with_suffix('.log')
    stamp=base.with_suffix('.json')
    key={'source':digest(src),'dependencies':{d:digest(OUT/(d+'.olean')) for d in deps},
         'tool':tool,'threads':1}
    old=json.loads(stamp.read_text()) if stamp.exists() else {}
    if old.get('key')==key and old.get('exit')==0 and obj.exists() and old.get('object')==digest(obj):
        print('skip',name,flush=True)
        return
    print('start',name,time.strftime('%F %T'),flush=True)
    cmd=['lean','-j1','-o',str(obj),str(src)]
    if sys.platform=='darwin':cmd=['/usr/bin/time','-l']+cmd
    if log.exists():log.replace(base.with_suffix('.previous.log'))
    t=time.monotonic()
    with log.open('w') as f:
        p=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT)
    data=log.read_text(errors='replace')
    record={'key':key,'exit':p.returncode,'elapsed':round(time.monotonic()-t,3)}
    m=re.search(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys',data)
    if m:record.update(user=float(m[2]),system=float(m[3]))
    if p.returncode==0:
        record['object']=digest(obj)
    tmp=stamp.with_suffix('.tmp')
    tmp.write_text(json.dumps(record,sort_keys=True,indent=2)+'\n')
    tmp.replace(stamp)
    print('finish',name,record['exit'],record['elapsed'],record.get('user'),record.get('system'),flush=True)
    if p.returncode:raise SystemExit('Inspect '+str(log))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('lo',type=int)
    p.add_argument('hi',type=int)
    p.add_argument('--stride',type=int,default=10)
    p.add_argument('--width',type=int,default=256)
    p.add_argument('--group',type=int,default=2048)
    p.add_argument('--generate-only',action='store_true')
    a=p.parse_args()
    if not 2<=a.lo<a.hi or min(a.width,a.group,a.stride)<=0:p.error('Invalid interval or block length')
    os.environ['LEAN_NUM_THREADS']='1'
    if os.nice(0)<15:os.nice(15-os.nice(0))
    starts=list(range(a.lo,a.hi,a.stride))
    with (LOG/'sieveHeads.lock').open('a+') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        tool=subprocess.check_output(['lean','--version'],text=True).strip()
        parts=[]
        for start in starts:
            name=f'SieveHeads{start}Part'
            parts.append(name)
            emit(name,generate,start,min(a.hi,start+a.stride),width=a.width,group=a.group,
                 compact=True,suffix='Part')
            deps=['SieveThreshold','SieveApproxCompact']
            if any(start<=b<min(a.hi,start+a.stride) for b in SPECIALS):
                deps.append('SieveApproxExceptions')
            if not a.generate_only:check(name,tool,deps)
        name=f'SieveHeads{a.lo}'
        emit(name,merge,a.lo,a.hi,starts)
        if not a.generate_only:check(name,tool,parts)
if __name__=='__main__':main()
