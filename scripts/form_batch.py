"""Compose a checked form census. Writers only create new deterministic sources."""
from pathlib import Path
import argparse, importlib.util, os, subprocess, sys, fcntl
from form_rows import forms,emit,merge,save,lib

spec=importlib.util.spec_from_file_location('interval',Path(__file__).with_name('interval-run.py'))
driver=importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)

def compose(b):
    data=['import JSP300.FractionReflect','import JSP300.SieveThreshold','import JSP300.ThreeTight','']
    for a,x,c in forms(b):
        for h in range(3):
            name,part=emit(b,a,x,h)
            data.append('section\n'+part[part.index('namespace '):]+'end\n')
    name,final=merge(b)
    data.append(final[final.index('namespace '):])
    return name,'\n'.join(data)

def join(lo,hi):
    vals=[b for b in range(lo,hi) if lib['sf'](b)]
    lines=[f'import JSP300.FormB{b}' for b in vals]
    lines+=['import JSP300.Partition','import JSP300.ThreeHeadSmall',f'''
namespace Erdos364.Finite
open Sieve.Approx.Band

theorem forms{lo} (budget : Three.Budget) : Block {lo} {hi} := by
  intro b hl hu n a ht f hh
  obtain ⟨c,d,s⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact ThreeHead.small (by omega) (by omega) f.sf ht f s hh hd
  interval_cases b''']
    for b in range(lo,hi):
        if lib['sf'](b):
            lines.append(f'  · exact Fraction.FormB{b}.checked budget ht f s hh hd')
        else:
            p=next(p for p in range(2,b) if b%(p*p)==0)
            lines.append(f'  · exact squareFactor (p:={p}) (b:={b}) (by decide) (by decide) ht f hh')
    lines+=['end Erdos364.Finite',f'#print axioms Erdos364.Finite.forms{lo}']
    return f'PartitionForms{lo}','\n'.join(lines)+'\n'

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('lo',type=int)
    p.add_argument('hi',type=int)
    p.add_argument('--generate-only',action='store_true')
    p.add_argument('--join',action='store_true')
    args=driver.args=p.parse_args()
    assert 5<=args.lo<args.hi<=64
    os.environ['LEAN_NUM_THREADS']='1'
    os.nice(max(0,15-os.nice(0)))
    lock=(driver.logs/('form-batch-emit.lock' if args.generate_only else 'form-batch.lock')).open('a+')
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    driver.tool=subprocess.check_output(['lean','--version'],text=True).strip()
    for b in range(args.lo,args.hi):
        if not lib['sf'](b):continue
        if b==15:
            for a,x,y in forms(b):
                for h in range(3):driver.run(save(emit(b,a,x,h)))
            driver.run(save(merge(b)))
        else:driver.run(save(compose(b)))
    if args.join:driver.run(save(join(args.lo,args.hi)))
