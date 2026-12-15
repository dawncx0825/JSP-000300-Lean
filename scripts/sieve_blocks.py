"""Emit the small grid-index split used by Lean. All decisions are kernel reductions."""
from pathlib import Path
rows = [(65536,73728,108,192,54),(73728,82944,81,128,36),(82944,98304,54,96,27),
        (98304,110592,32,54,16),(110592,124416,24,36,12),(124416,131072,16,24,8)]
s = """import JSP300.SieveGrid
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

"""
for idx,row in enumerate(rows):
    w=','.join(map(str,row))
    s+=f"""private theorem runs{idx} (i : ℕ) (hi : i < {(row[3]+7)//8}) :
    grid ⟨{w}⟩ i = true := by
  interval_cases i <;> decide +kernel

"""
s+="""theorem grids_ok {w : Band} (hw : w ∈ bands) :
    ∀ i, i < (w.odd+7)/8 → grid w i = true := by
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
"""
for idx in range(len(rows)):
    s+=f'  · exact runs{idx}\n'
s+="\nend Erdos364.Sieve\n"
Path('JSP300/SieveRun.lean').write_text(s)
