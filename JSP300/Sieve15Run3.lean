import JSP300.Sieve15Run2
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Low
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem chunk0 (i : ℕ) (hl : 0 ≤ i) (hh : i < 12) :
    grid ⟨49152,55296,288,432,128,12⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk12 (i : ℕ) (hl : 12 ≤ i) (hh : i < 24) :
    grid ⟨49152,55296,288,432,128,12⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk24 (i : ℕ) (hl : 24 ≤ i) (hh : i < 36) :
    grid ⟨49152,55296,288,432,128,12⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk36 (i : ℕ) (hl : 36 ≤ i) (hh : i < 48) :
    grid ⟨49152,55296,288,432,128,12⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk48 (i : ℕ) (hl : 48 ≤ i) (hh : i < 54) :
    grid ⟨49152,55296,288,432,128,12⟩ i = true := by
  interval_cases i <;> decide +kernel

theorem runs3 (i : ℕ) (hi : i < 54) : grid ⟨49152,55296,288,432,128,12⟩ i = true := by
  by_cases h0 : i < 12
  · exact chunk0 i (by omega) h0
  by_cases h12 : i < 24
  · exact chunk12 i (by omega) h12
  by_cases h24 : i < 36
  · exact chunk24 i (by omega) h24
  by_cases h36 : i < 48
  · exact chunk36 i (by omega) h36
  exact chunk48 i (by omega) hi

end Erdos364.Sieve.Low
