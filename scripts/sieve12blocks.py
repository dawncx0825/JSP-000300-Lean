"""Produce kernel proof leaves for the mod-108 sieve, in ascending b order."""
from pathlib import Path
root=Path('JSP300')
previous='Sieve12Base'
for idx in range(16):
    name=f'Sieve12Run{idx:02}'
    lo=4096+idx*256
    hi=lo+256
    step=8 if idx<6 else 16 if idx<12 else 32
    s=f"""import JSP300.{previous}
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Twelve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

"""
    for k in range(lo,hi,step):
        s+=f"""private theorem chunk{k} (b : ℕ) (hl : {k} ≤ b) (hh : b < {k+step}) :
    row b = true := by
  interval_cases b <;> decide +kernel

"""
    s+=f"""theorem runs{idx} (b : ℕ) (hl : {lo} ≤ b) (hi : b < {hi}) : row b = true := by
"""
    for k in range(lo,hi-step,step):
        s+=f"""  by_cases h{k} : b < {k+step}
  · exact chunk{k} b (by omega) h{k}
"""
    s+=f"""  exact chunk{hi-step} b (by omega) hi

end Erdos364.Sieve.Twelve
"""
    (root/f'{name}.lean').write_text(s)
    previous=name

s=f'''import JSP300.{previous}
import JSP300.Sieve12Bridge

namespace Erdos364.Sieve
namespace Twelve

theorem grids_ok : Grids := by
  intro b hl hi
'''
for idx in range(15):
    s+=f'  by_cases h{idx} : b < {4096+(idx+1)*256}\n  · exact runs{idx} b (by omega) h{idx}\n'
s+='''  exact runs15 b (by omega) hi

end Twelve

theorem cap12 {n a b : ℕ} (budget : Three.Budget) (frame : Score.FrameEstimate)
    (ht : Triple n) (f : Rep n a b) : b < 2^12 :=
  cap12_of_grids budget Twelve.grids_ok frame ht f

theorem Mid.conditional12 (cmp : Score.Comparison) (budget : Three.Budget)
    (all : Mid.FineCensus (2^12)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  Mid.conditional12_of_grids cmp budget Twelve.grids_ok all

theorem conditional12 (cmp : Score.Comparison) (budget : Three.Budget)
    (all : FineCensus (2^12)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  Mid.conditional12 cmp budget (Mid.of_old all)

theorem Square.conditional12 (cmp : Score.Comparison) (budget : Three.Budget)
    (sq : Square.NoSquare) (other : Square.Others (2^12)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) := by
  apply Square.conditional cmp sq
  intro n a b ht f hb _
  exact other n a b ht f hb (cap12 budget
    (Score.frame_of_interval (Score.interval_of_comparison cmp)) ht f)

end Erdos364.Sieve
'''
(root/'Sieve12.lean').write_text(s)
