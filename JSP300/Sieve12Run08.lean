import JSP300.Sieve12Run07
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Twelve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

private theorem chunk6144 (b : ℕ) (hl : 6144 ≤ b) (hh : b < 6160) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6160 (b : ℕ) (hl : 6160 ≤ b) (hh : b < 6176) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6176 (b : ℕ) (hl : 6176 ≤ b) (hh : b < 6192) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6192 (b : ℕ) (hl : 6192 ≤ b) (hh : b < 6208) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6208 (b : ℕ) (hl : 6208 ≤ b) (hh : b < 6224) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6224 (b : ℕ) (hl : 6224 ≤ b) (hh : b < 6240) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6240 (b : ℕ) (hl : 6240 ≤ b) (hh : b < 6256) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6256 (b : ℕ) (hl : 6256 ≤ b) (hh : b < 6272) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6272 (b : ℕ) (hl : 6272 ≤ b) (hh : b < 6288) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6288 (b : ℕ) (hl : 6288 ≤ b) (hh : b < 6304) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6304 (b : ℕ) (hl : 6304 ≤ b) (hh : b < 6320) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6320 (b : ℕ) (hl : 6320 ≤ b) (hh : b < 6336) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6336 (b : ℕ) (hl : 6336 ≤ b) (hh : b < 6352) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6352 (b : ℕ) (hl : 6352 ≤ b) (hh : b < 6368) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6368 (b : ℕ) (hl : 6368 ≤ b) (hh : b < 6384) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6384 (b : ℕ) (hl : 6384 ≤ b) (hh : b < 6400) :
    row b = true := by
  interval_cases b <;> decide +kernel

theorem runs8 (b : ℕ) (hl : 6144 ≤ b) (hi : b < 6400) : row b = true := by
  by_cases h6144 : b < 6160
  · exact chunk6144 b (by omega) h6144
  by_cases h6160 : b < 6176
  · exact chunk6160 b (by omega) h6160
  by_cases h6176 : b < 6192
  · exact chunk6176 b (by omega) h6176
  by_cases h6192 : b < 6208
  · exact chunk6192 b (by omega) h6192
  by_cases h6208 : b < 6224
  · exact chunk6208 b (by omega) h6208
  by_cases h6224 : b < 6240
  · exact chunk6224 b (by omega) h6224
  by_cases h6240 : b < 6256
  · exact chunk6240 b (by omega) h6240
  by_cases h6256 : b < 6272
  · exact chunk6256 b (by omega) h6256
  by_cases h6272 : b < 6288
  · exact chunk6272 b (by omega) h6272
  by_cases h6288 : b < 6304
  · exact chunk6288 b (by omega) h6288
  by_cases h6304 : b < 6320
  · exact chunk6304 b (by omega) h6304
  by_cases h6320 : b < 6336
  · exact chunk6320 b (by omega) h6320
  by_cases h6336 : b < 6352
  · exact chunk6336 b (by omega) h6336
  by_cases h6352 : b < 6368
  · exact chunk6352 b (by omega) h6352
  by_cases h6368 : b < 6384
  · exact chunk6368 b (by omega) h6368
  exact chunk6384 b (by omega) hi

end Erdos364.Sieve.Twelve
