import JSP300.Sieve15Run1
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Low
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem chunk0 (i : ℕ) (hl : 0 ≤ i) (hh : i < 12) :
    grid ⟨41472,49152,486,729,216,24⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk12 (i : ℕ) (hl : 12 ≤ i) (hh : i < 24) :
    grid ⟨41472,49152,486,729,216,24⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk24 (i : ℕ) (hl : 24 ≤ i) (hh : i < 36) :
    grid ⟨41472,49152,486,729,216,24⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk36 (i : ℕ) (hl : 36 ≤ i) (hh : i < 48) :
    grid ⟨41472,49152,486,729,216,24⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk48 (i : ℕ) (hl : 48 ≤ i) (hh : i < 60) :
    grid ⟨41472,49152,486,729,216,24⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk60 (i : ℕ) (hl : 60 ≤ i) (hh : i < 72) :
    grid ⟨41472,49152,486,729,216,24⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk72 (i : ℕ) (hl : 72 ≤ i) (hh : i < 84) :
    grid ⟨41472,49152,486,729,216,24⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk84 (i : ℕ) (hl : 84 ≤ i) (hh : i < 92) :
    grid ⟨41472,49152,486,729,216,24⟩ i = true := by
  interval_cases i <;> decide +kernel

theorem runs2 (i : ℕ) (hi : i < 92) : grid ⟨41472,49152,486,729,216,24⟩ i = true := by
  by_cases h0 : i < 12
  · exact chunk0 i (by omega) h0
  by_cases h12 : i < 24
  · exact chunk12 i (by omega) h12
  by_cases h24 : i < 36
  · exact chunk24 i (by omega) h24
  by_cases h36 : i < 48
  · exact chunk36 i (by omega) h36
  by_cases h48 : i < 60
  · exact chunk48 i (by omega) h48
  by_cases h60 : i < 72
  · exact chunk60 i (by omega) h60
  by_cases h72 : i < 84
  · exact chunk72 i (by omega) h72
  exact chunk84 i (by omega) hi

end Erdos364.Sieve.Low
