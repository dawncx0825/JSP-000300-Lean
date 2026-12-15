import JSP300.Sieve15Run3
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Low
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem chunk0 (i : ℕ) (hl : 0 ≤ i) (hh : i < 12) :
    grid ⟨55296,62208,192,288,96,9⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk12 (i : ℕ) (hl : 12 ≤ i) (hh : i < 24) :
    grid ⟨55296,62208,192,288,96,9⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk24 (i : ℕ) (hl : 24 ≤ i) (hh : i < 36) :
    grid ⟨55296,62208,192,288,96,9⟩ i = true := by
  interval_cases i <;> decide +kernel

theorem runs4 (i : ℕ) (hi : i < 36) : grid ⟨55296,62208,192,288,96,9⟩ i = true := by
  by_cases h0 : i < 12
  · exact chunk0 i (by omega) h0
  by_cases h12 : i < 24
  · exact chunk12 i (by omega) h12
  exact chunk24 i (by omega) hi

end Erdos364.Sieve.Low
