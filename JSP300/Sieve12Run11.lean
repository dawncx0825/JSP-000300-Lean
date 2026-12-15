import JSP300.Sieve12Run10
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Twelve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

private theorem chunk6912 (b : ℕ) (hl : 6912 ≤ b) (hh : b < 6928) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6928 (b : ℕ) (hl : 6928 ≤ b) (hh : b < 6944) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6944 (b : ℕ) (hl : 6944 ≤ b) (hh : b < 6960) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6960 (b : ℕ) (hl : 6960 ≤ b) (hh : b < 6976) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6976 (b : ℕ) (hl : 6976 ≤ b) (hh : b < 6992) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6992 (b : ℕ) (hl : 6992 ≤ b) (hh : b < 7008) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7008 (b : ℕ) (hl : 7008 ≤ b) (hh : b < 7024) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7024 (b : ℕ) (hl : 7024 ≤ b) (hh : b < 7040) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7040 (b : ℕ) (hl : 7040 ≤ b) (hh : b < 7056) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7056 (b : ℕ) (hl : 7056 ≤ b) (hh : b < 7072) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7072 (b : ℕ) (hl : 7072 ≤ b) (hh : b < 7088) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7088 (b : ℕ) (hl : 7088 ≤ b) (hh : b < 7104) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7104 (b : ℕ) (hl : 7104 ≤ b) (hh : b < 7120) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7120 (b : ℕ) (hl : 7120 ≤ b) (hh : b < 7136) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7136 (b : ℕ) (hl : 7136 ≤ b) (hh : b < 7152) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7152 (b : ℕ) (hl : 7152 ≤ b) (hh : b < 7168) :
    row b = true := by
  interval_cases b <;> decide +kernel

theorem runs11 (b : ℕ) (hl : 6912 ≤ b) (hi : b < 7168) : row b = true := by
  by_cases h6912 : b < 6928
  · exact chunk6912 b (by omega) h6912
  by_cases h6928 : b < 6944
  · exact chunk6928 b (by omega) h6928
  by_cases h6944 : b < 6960
  · exact chunk6944 b (by omega) h6944
  by_cases h6960 : b < 6976
  · exact chunk6960 b (by omega) h6960
  by_cases h6976 : b < 6992
  · exact chunk6976 b (by omega) h6976
  by_cases h6992 : b < 7008
  · exact chunk6992 b (by omega) h6992
  by_cases h7008 : b < 7024
  · exact chunk7008 b (by omega) h7008
  by_cases h7024 : b < 7040
  · exact chunk7024 b (by omega) h7024
  by_cases h7040 : b < 7056
  · exact chunk7040 b (by omega) h7040
  by_cases h7056 : b < 7072
  · exact chunk7056 b (by omega) h7056
  by_cases h7072 : b < 7088
  · exact chunk7072 b (by omega) h7072
  by_cases h7088 : b < 7104
  · exact chunk7088 b (by omega) h7088
  by_cases h7104 : b < 7120
  · exact chunk7104 b (by omega) h7104
  by_cases h7120 : b < 7136
  · exact chunk7120 b (by omega) h7120
  by_cases h7136 : b < 7152
  · exact chunk7136 b (by omega) h7136
  exact chunk7152 b (by omega) hi

end Erdos364.Sieve.Twelve
