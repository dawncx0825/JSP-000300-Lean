import JSP300.Sieve12Run11
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Twelve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

private theorem chunk7168 (b : ℕ) (hl : 7168 ≤ b) (hh : b < 7200) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7200 (b : ℕ) (hl : 7200 ≤ b) (hh : b < 7232) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7232 (b : ℕ) (hl : 7232 ≤ b) (hh : b < 7264) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7264 (b : ℕ) (hl : 7264 ≤ b) (hh : b < 7296) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7296 (b : ℕ) (hl : 7296 ≤ b) (hh : b < 7328) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7328 (b : ℕ) (hl : 7328 ≤ b) (hh : b < 7360) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7360 (b : ℕ) (hl : 7360 ≤ b) (hh : b < 7392) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7392 (b : ℕ) (hl : 7392 ≤ b) (hh : b < 7424) :
    row b = true := by
  interval_cases b <;> decide +kernel

theorem runs12 (b : ℕ) (hl : 7168 ≤ b) (hi : b < 7424) : row b = true := by
  by_cases h7168 : b < 7200
  · exact chunk7168 b (by omega) h7168
  by_cases h7200 : b < 7232
  · exact chunk7200 b (by omega) h7200
  by_cases h7232 : b < 7264
  · exact chunk7232 b (by omega) h7232
  by_cases h7264 : b < 7296
  · exact chunk7264 b (by omega) h7264
  by_cases h7296 : b < 7328
  · exact chunk7296 b (by omega) h7296
  by_cases h7328 : b < 7360
  · exact chunk7328 b (by omega) h7328
  by_cases h7360 : b < 7392
  · exact chunk7360 b (by omega) h7360
  exact chunk7392 b (by omega) hi

end Erdos364.Sieve.Twelve
