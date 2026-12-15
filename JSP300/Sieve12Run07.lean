import JSP300.Sieve12Run06
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Twelve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

private theorem chunk5888 (b : ℕ) (hl : 5888 ≤ b) (hh : b < 5904) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5904 (b : ℕ) (hl : 5904 ≤ b) (hh : b < 5920) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5920 (b : ℕ) (hl : 5920 ≤ b) (hh : b < 5936) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5936 (b : ℕ) (hl : 5936 ≤ b) (hh : b < 5952) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5952 (b : ℕ) (hl : 5952 ≤ b) (hh : b < 5968) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5968 (b : ℕ) (hl : 5968 ≤ b) (hh : b < 5984) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5984 (b : ℕ) (hl : 5984 ≤ b) (hh : b < 6000) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6000 (b : ℕ) (hl : 6000 ≤ b) (hh : b < 6016) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6016 (b : ℕ) (hl : 6016 ≤ b) (hh : b < 6032) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6032 (b : ℕ) (hl : 6032 ≤ b) (hh : b < 6048) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6048 (b : ℕ) (hl : 6048 ≤ b) (hh : b < 6064) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6064 (b : ℕ) (hl : 6064 ≤ b) (hh : b < 6080) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6080 (b : ℕ) (hl : 6080 ≤ b) (hh : b < 6096) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6096 (b : ℕ) (hl : 6096 ≤ b) (hh : b < 6112) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6112 (b : ℕ) (hl : 6112 ≤ b) (hh : b < 6128) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6128 (b : ℕ) (hl : 6128 ≤ b) (hh : b < 6144) :
    row b = true := by
  interval_cases b <;> decide +kernel

theorem runs7 (b : ℕ) (hl : 5888 ≤ b) (hi : b < 6144) : row b = true := by
  by_cases h5888 : b < 5904
  · exact chunk5888 b (by omega) h5888
  by_cases h5904 : b < 5920
  · exact chunk5904 b (by omega) h5904
  by_cases h5920 : b < 5936
  · exact chunk5920 b (by omega) h5920
  by_cases h5936 : b < 5952
  · exact chunk5936 b (by omega) h5936
  by_cases h5952 : b < 5968
  · exact chunk5952 b (by omega) h5952
  by_cases h5968 : b < 5984
  · exact chunk5968 b (by omega) h5968
  by_cases h5984 : b < 6000
  · exact chunk5984 b (by omega) h5984
  by_cases h6000 : b < 6016
  · exact chunk6000 b (by omega) h6000
  by_cases h6016 : b < 6032
  · exact chunk6016 b (by omega) h6016
  by_cases h6032 : b < 6048
  · exact chunk6032 b (by omega) h6032
  by_cases h6048 : b < 6064
  · exact chunk6048 b (by omega) h6048
  by_cases h6064 : b < 6080
  · exact chunk6064 b (by omega) h6064
  by_cases h6080 : b < 6096
  · exact chunk6080 b (by omega) h6080
  by_cases h6096 : b < 6112
  · exact chunk6096 b (by omega) h6096
  by_cases h6112 : b < 6128
  · exact chunk6112 b (by omega) h6112
  exact chunk6128 b (by omega) hi

end Erdos364.Sieve.Twelve
