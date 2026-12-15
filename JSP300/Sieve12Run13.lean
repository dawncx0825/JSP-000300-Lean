import JSP300.Sieve12Run12
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Twelve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

private theorem chunk7424 (b : ℕ) (hl : 7424 ≤ b) (hh : b < 7456) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7456 (b : ℕ) (hl : 7456 ≤ b) (hh : b < 7488) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7488 (b : ℕ) (hl : 7488 ≤ b) (hh : b < 7520) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7520 (b : ℕ) (hl : 7520 ≤ b) (hh : b < 7552) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7552 (b : ℕ) (hl : 7552 ≤ b) (hh : b < 7584) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7584 (b : ℕ) (hl : 7584 ≤ b) (hh : b < 7616) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7616 (b : ℕ) (hl : 7616 ≤ b) (hh : b < 7648) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7648 (b : ℕ) (hl : 7648 ≤ b) (hh : b < 7680) :
    row b = true := by
  interval_cases b <;> decide +kernel

theorem runs13 (b : ℕ) (hl : 7424 ≤ b) (hi : b < 7680) : row b = true := by
  by_cases h7424 : b < 7456
  · exact chunk7424 b (by omega) h7424
  by_cases h7456 : b < 7488
  · exact chunk7456 b (by omega) h7456
  by_cases h7488 : b < 7520
  · exact chunk7488 b (by omega) h7488
  by_cases h7520 : b < 7552
  · exact chunk7520 b (by omega) h7520
  by_cases h7552 : b < 7584
  · exact chunk7552 b (by omega) h7552
  by_cases h7584 : b < 7616
  · exact chunk7584 b (by omega) h7584
  by_cases h7616 : b < 7648
  · exact chunk7616 b (by omega) h7616
  exact chunk7648 b (by omega) hi

end Erdos364.Sieve.Twelve
