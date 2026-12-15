import JSP300.Sieve12Run14
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Twelve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

private theorem chunk7936 (b : ℕ) (hl : 7936 ≤ b) (hh : b < 7968) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7968 (b : ℕ) (hl : 7968 ≤ b) (hh : b < 8000) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk8000 (b : ℕ) (hl : 8000 ≤ b) (hh : b < 8032) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk8032 (b : ℕ) (hl : 8032 ≤ b) (hh : b < 8064) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk8064 (b : ℕ) (hl : 8064 ≤ b) (hh : b < 8096) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk8096 (b : ℕ) (hl : 8096 ≤ b) (hh : b < 8128) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk8128 (b : ℕ) (hl : 8128 ≤ b) (hh : b < 8160) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk8160 (b : ℕ) (hl : 8160 ≤ b) (hh : b < 8192) :
    row b = true := by
  interval_cases b <;> decide +kernel

theorem runs15 (b : ℕ) (hl : 7936 ≤ b) (hi : b < 8192) : row b = true := by
  by_cases h7936 : b < 7968
  · exact chunk7936 b (by omega) h7936
  by_cases h7968 : b < 8000
  · exact chunk7968 b (by omega) h7968
  by_cases h8000 : b < 8032
  · exact chunk8000 b (by omega) h8000
  by_cases h8032 : b < 8064
  · exact chunk8032 b (by omega) h8032
  by_cases h8064 : b < 8096
  · exact chunk8064 b (by omega) h8064
  by_cases h8096 : b < 8128
  · exact chunk8096 b (by omega) h8096
  by_cases h8128 : b < 8160
  · exact chunk8128 b (by omega) h8128
  exact chunk8160 b (by omega) hi

end Erdos364.Sieve.Twelve
