"""Generate sequentially imported kernel checks, with a separate declaration per block."""
from pathlib import Path
from sieve15 import bands
previous='Sieve15Base'
for idx,row in enumerate(bands):
    name=f'Sieve15Run{idx}'
    w=','.join(map(str,row))
    top=(row[3]+7)//8
    s=f"""import JSP300.{previous}
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Low
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

"""
    for k in range(0,top,12):
        s+=f"""private theorem chunk{k} (i : ℕ) (hl : {k} ≤ i) (hh : i < {min(k+12,top)}) :
    grid ⟨{w}⟩ i = true := by
  interval_cases i <;> decide +kernel

"""
    s+=f"""theorem runs{idx} (i : ℕ) (hi : i < {top}) : grid ⟨{w}⟩ i = true := by
"""
    for k in range(0,top-12,12):
        s+=f"""  by_cases h{k} : i < {k+12}
  · exact chunk{k} i (by omega) h{k}
"""
    s+=f"""  exact chunk{(top-1)//12*12} i (by omega) hi

end Erdos364.Sieve.Low
"""
    Path(f'JSP300/{name}.lean').write_text(s)
    previous=name
