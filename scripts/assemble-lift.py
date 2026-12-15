"""Emit the exact finite partition between two bounds after both halves compile."""
from math import isqrt
from pathlib import Path
import sys
l,u=map(int,sys.argv[1:3])
lines=[f'''import JSP300.Partition
import JSP300.LiftRun{l}
import JSP300.SieveHeads{l}

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block{l} (budget : Three.Budget) : Block {l} {u} := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads{l}.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b''']
for b in range(l,u):
    p=next((p for p in range(2,isqrt(b)+1) if b%(p*p)==0),None)
    if p:
        lines.append(f'  · exact squareFactor (p:={p}) (b:={b}) (by decide) (by decide) ht hf hh')
    else:
        lines.append(f'  · exact Lift.B{b}.checked budget ht hf hs hh hd')
lines+=['','end Erdos364.Finite',f'#print axioms Erdos364.Finite.block{l}',f'#check Erdos364.Finite.block{l}']
Path(f'JSP300/Partition{l}.lean').write_text('\n'.join(lines)+'\n')
