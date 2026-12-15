"""Generate and replay the square-case certificates serially with resumable logs.

Run from the project root after sourcing scripts/env.sh with the local Lean
toolchain active. The algebraic prerequisites must already have been built.
Only a matching source chain and matching olean digest permit a skip.
"""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

from sieve_partition import segmented,tailcuts,audit,endlane

T=2816
WIDTH=16
EFFORT=14000
LOGS=Path('logs')
SRC=Path('JSP300')
OUT=Path('build/JSP300')

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def put_json(path,record):
    tmp=path.with_suffix('.tmp')
    tmp.write_text(json.dumps(record,sort_keys=True,indent=2)+'\n')
    tmp.replace(path)

def prepare(modules):
    for name,source in modules.items():
        path=SRC/(name+'.lean')
        if not path.exists():
            path.write_text(source)
        elif path.read_text()!=source:
            raise RuntimeError('Unexpected source differs from emitter: '+str(path))
    parts=tailcuts(T,EFFORT)
    plan={'threshold':T,'width':WIDTH,'effort':EFFORT,
          'head_tiles':audit(T,WIDTH),'tail_lanes':endlane(T),
          'tail_tests':sum(q for _,_,q in parts),'tail_parts':parts,
          'modules':[{'name':name,'sha256':digest(SRC/(name+'.lean')),
                      'bundles':source.count(' : Bundle '),'tiles':source.count(' : cross '),
                      'lots':source.count(' : lot ')} for name,source in modules.items()]}
    assert sum(m['tiles'] for m in plan['modules'])==plan['head_tiles']
    assert sum(m['lots'] for m in plan['modules'])==len(parts)
    put_json(LOGS/'sieveSquarePlan.json',plan)
    print('plan',T,len(modules),'modules',plan['head_tiles'],'tiles',len(parts),
          'tail parts',plan['tail_tests'],'tail tests',flush=True)

def replay(modules,stop):
    tool=subprocess.check_output(['lean','--version'],text=True).strip()
    chain=hashlib.sha256(tool.encode())
    for name in ('SieveSquareBlocks','SieveSquareFilter'):
        chain.update((OUT/(name+'.olean')).read_bytes())
    for i,name in enumerate(modules):
        if stop is not None and i>stop:break
        src=SRC/(name+'.lean')
        obj=OUT/(name+'.olean')
        log=LOGS/('sieve'+name[5:]+'.log')
        stamp=log.with_suffix('.json')
        chain.update(src.read_bytes())
        key=chain.hexdigest()
        record=json.loads(stamp.read_text()) if stamp.exists() else {}
        if (obj.exists() and record.get('key')==key and record.get('exit')==0
                and record.get('olean_sha256')==digest(obj)):
            print('skip',name,record.get('elapsed'),flush=True)
            chain.update(record['olean_sha256'].encode())
            continue
        print('start',name,time.strftime('%F %T'),flush=True)
        start=time.monotonic()
        if log.exists():
            log.replace(log.with_name(log.stem+'.previous.log'))
        cmd=['lean','-j1','-o',str(obj),str(src)]
        if sys.platform=='darwin':cmd=['/usr/bin/time','-l']+cmd
        with log.open('w') as out:
            proc=subprocess.run(cmd,stdout=out,stderr=subprocess.STDOUT)
        seconds=round(time.monotonic()-start,3)
        record={'key':key,'elapsed':seconds,'exit':proc.returncode,'source':str(src),'tool':tool}
        data=log.read_text(errors='replace')
        cpu=re.search(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys',data)
        if cpu:record.update(user=float(cpu[2]),system=float(cpu[3]))
        rss=re.search(r'(\d+) +maximum resident set size',data)
        if rss:record['max_rss']=int(rss[1])
        if proc.returncode==0:
            record['olean_sha256']=digest(obj)
            chain.update(record['olean_sha256'].encode())
        put_json(stamp,record)
        print('finish',name,seconds,record.get('user'),record.get('system'),record.get('max_rss'),proc.returncode,flush=True)
        if proc.returncode:raise SystemExit('Lean failure; inspect '+str(log))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--generate-only',action='store_true')
    p.add_argument('--through',type=int,help='Stop after the specified zero-based module')
    a=p.parse_args()
    os.environ['LEAN_NUM_THREADS']='1'
    cur=os.getpriority(os.PRIO_PROCESS,0)
    if cur<15:os.nice(15-cur)
    with (LOGS/'sieveSquareRun.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        modules=segmented(T,WIDTH,EFFORT)
        prepare(modules)
        if not a.generate_only:replay(modules,a.through)

if __name__=='__main__':main()
