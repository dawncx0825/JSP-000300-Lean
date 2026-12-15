"""Generate finite [8192,16384) checks in 512-value blocks.
Every calculation is reduced by Lean's kernel. No external certificate is assumed.
"""
from pathlib import Path
root=Path('JSP300')
previous='Sieve13Base'
for idx in range(16):
    name=f'Sieve13Run{idx:02}'
    lo=idx*128
    hi=lo+128
    step=4 if idx<4 else 8 if idx<10 else 16
    s=f"""import JSP300.{previous}
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Lower
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

"""
    for k in range(lo,hi,step):
        s+=f"""private theorem chunk{k} (i : ℕ) (hl : {k} ≤ i) (hh : i < {k+step}) :
    grid i = true := by
  interval_cases i <;> decide +kernel

"""
    s+=f"""theorem runs{idx} (i : ℕ) (hl : {lo} ≤ i) (hi : i < {hi}) : grid i = true := by
"""
    for k in range(lo,hi-step,step):
        s+=f"""  by_cases h{k} : i < {k+step}
  · exact chunk{k} i (by omega) h{k}
"""
    s+=f"""  exact chunk{hi-step} i (by omega) hi

end Erdos364.Sieve.Lower
"""
    (root/f'{name}.lean').write_text(s)
    previous=name

s=f'''import JSP300.{previous}
import JSP300.Sieve13Bridge

namespace Erdos364.Sieve
namespace Lower

theorem grids_ok : Grids := by
  intro i hi
'''
for idx in range(15):
    s+=f'  by_cases h{idx} : i < {(idx+1)*128}\n  · exact runs{idx} i (by omega) h{idx}\n'
s+='''  exact runs15 i (by omega) hi

end Lower

theorem cap13 {n a b : ℕ} (budget : Budget14) (frame : Score.FrameEstimate)
    (ht : Triple n) (f : Rep n a b) : b < 2^13 :=
  cap13_of_grids budget Lower.grids_ok frame ht f

theorem Mid.conditional13 (cmp : Score.Comparison) (budget : Budget14)
    (all : Mid.FineCensus (2^13)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  Mid.conditional13_of_grids cmp budget Lower.grids_ok all

theorem conditional13 (cmp : Score.Comparison) (budget : Budget14)
    (all : FineCensus (2^13)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  Mid.conditional13 cmp budget (Mid.of_old all)

theorem Square.conditional13 (cmp : Score.Comparison) (budget : Budget14)
    (sq : Square.NoSquare) (other : Square.Others (2^13)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) := by
  apply Square.conditional cmp sq
  intro n a b ht f hb _
  exact other n a b ht f hb (cap13 budget
    (Score.frame_of_interval (Score.interval_of_comparison cmp)) ht f)

end Erdos364.Sieve
'''
(root/'Sieve13.lean').write_text(s)
