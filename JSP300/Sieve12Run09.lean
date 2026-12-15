import JSP300.Sieve12Run08
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Twelve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

private theorem chunk6400 (b : ℕ) (hl : 6400 ≤ b) (hh : b < 6416) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6416 (b : ℕ) (hl : 6416 ≤ b) (hh : b < 6432) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6432 (b : ℕ) (hl : 6432 ≤ b) (hh : b < 6448) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6448 (b : ℕ) (hl : 6448 ≤ b) (hh : b < 6464) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6464 (b : ℕ) (hl : 6464 ≤ b) (hh : b < 6480) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6480 (b : ℕ) (hl : 6480 ≤ b) (hh : b < 6496) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6496 (b : ℕ) (hl : 6496 ≤ b) (hh : b < 6512) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6512 (b : ℕ) (hl : 6512 ≤ b) (hh : b < 6528) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6528 (b : ℕ) (hl : 6528 ≤ b) (hh : b < 6544) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6544 (b : ℕ) (hl : 6544 ≤ b) (hh : b < 6560) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6560 (b : ℕ) (hl : 6560 ≤ b) (hh : b < 6576) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6576 (b : ℕ) (hl : 6576 ≤ b) (hh : b < 6592) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6592 (b : ℕ) (hl : 6592 ≤ b) (hh : b < 6608) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6608 (b : ℕ) (hl : 6608 ≤ b) (hh : b < 6624) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6624 (b : ℕ) (hl : 6624 ≤ b) (hh : b < 6640) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6640 (b : ℕ) (hl : 6640 ≤ b) (hh : b < 6656) :
    row b = true := by
  interval_cases b <;> decide +kernel

theorem runs9 (b : ℕ) (hl : 6400 ≤ b) (hi : b < 6656) : row b = true := by
  by_cases h6400 : b < 6416
  · exact chunk6400 b (by omega) h6400
  by_cases h6416 : b < 6432
  · exact chunk6416 b (by omega) h6416
  by_cases h6432 : b < 6448
  · exact chunk6432 b (by omega) h6432
  by_cases h6448 : b < 6464
  · exact chunk6448 b (by omega) h6448
  by_cases h6464 : b < 6480
  · exact chunk6464 b (by omega) h6464
  by_cases h6480 : b < 6496
  · exact chunk6480 b (by omega) h6480
  by_cases h6496 : b < 6512
  · exact chunk6496 b (by omega) h6496
  by_cases h6512 : b < 6528
  · exact chunk6512 b (by omega) h6512
  by_cases h6528 : b < 6544
  · exact chunk6528 b (by omega) h6528
  by_cases h6544 : b < 6560
  · exact chunk6544 b (by omega) h6544
  by_cases h6560 : b < 6576
  · exact chunk6560 b (by omega) h6560
  by_cases h6576 : b < 6592
  · exact chunk6576 b (by omega) h6576
  by_cases h6592 : b < 6608
  · exact chunk6592 b (by omega) h6592
  by_cases h6608 : b < 6624
  · exact chunk6608 b (by omega) h6608
  by_cases h6624 : b < 6640
  · exact chunk6624 b (by omega) h6624
  exact chunk6640 b (by omega) hi

end Erdos364.Sieve.Twelve
