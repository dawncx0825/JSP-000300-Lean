"""Generate independent batches of kernel checks for JSP300.Sieve14.

Compile Sieve14Run0 through Sieve14Run9 in order, followed by Sieve14 and
Sieve14Audit. This script generates source only.
"""
from pathlib import Path
from sieve14 import bands

root=Path('JSP300')
previous='Sieve14Base'
for idx,row in enumerate(bands):
    name=f'Sieve14Run{idx}'
    w=','.join(map(str,row))
    top=(row[3]+7)//8
    s=f"""import JSP300.{previous}
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Mid
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

"""
    for k in range(0,top,12):
        s+=f"""private theorem chunk{k} (i : ℕ) (hl : {k} ≤ i) (hh : i < {min(k+12,top)}) :
    Low.grid ⟨{w}⟩ i = true := by
  interval_cases i <;> decide +kernel

"""
    s+=f"""theorem runs{idx} (i : ℕ) (hi : i < {top}) : Low.grid ⟨{w}⟩ i = true := by
"""
    for k in range(0,top-12,12):
        s+=f"""  by_cases h{k} : i < {k+12}
  · exact chunk{k} i (by omega) h{k}
"""
    s+=f"""  exact chunk{(top-1)//12*12} i (by omega) hi

end Erdos364.Sieve.Mid
"""
    (root/f'{name}.lean').write_text(s)
    previous=name
