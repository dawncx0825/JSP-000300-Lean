import JSP300.Sieve13Run07
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Lower
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private theorem chunk1024 (i : ℕ) (hl : 1024 ≤ i) (hh : i < 1032) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1032 (i : ℕ) (hl : 1032 ≤ i) (hh : i < 1040) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1040 (i : ℕ) (hl : 1040 ≤ i) (hh : i < 1048) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1048 (i : ℕ) (hl : 1048 ≤ i) (hh : i < 1056) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1056 (i : ℕ) (hl : 1056 ≤ i) (hh : i < 1064) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1064 (i : ℕ) (hl : 1064 ≤ i) (hh : i < 1072) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1072 (i : ℕ) (hl : 1072 ≤ i) (hh : i < 1080) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1080 (i : ℕ) (hl : 1080 ≤ i) (hh : i < 1088) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1088 (i : ℕ) (hl : 1088 ≤ i) (hh : i < 1096) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1096 (i : ℕ) (hl : 1096 ≤ i) (hh : i < 1104) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1104 (i : ℕ) (hl : 1104 ≤ i) (hh : i < 1112) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1112 (i : ℕ) (hl : 1112 ≤ i) (hh : i < 1120) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1120 (i : ℕ) (hl : 1120 ≤ i) (hh : i < 1128) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1128 (i : ℕ) (hl : 1128 ≤ i) (hh : i < 1136) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1136 (i : ℕ) (hl : 1136 ≤ i) (hh : i < 1144) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1144 (i : ℕ) (hl : 1144 ≤ i) (hh : i < 1152) :
    grid i = true := by
  interval_cases i <;> decide +kernel

theorem runs8 (i : ℕ) (hl : 1024 ≤ i) (hi : i < 1152) : grid i = true := by
  by_cases h1024 : i < 1032
  · exact chunk1024 i (by omega) h1024
  by_cases h1032 : i < 1040
  · exact chunk1032 i (by omega) h1032
  by_cases h1040 : i < 1048
  · exact chunk1040 i (by omega) h1040
  by_cases h1048 : i < 1056
  · exact chunk1048 i (by omega) h1048
  by_cases h1056 : i < 1064
  · exact chunk1056 i (by omega) h1056
  by_cases h1064 : i < 1072
  · exact chunk1064 i (by omega) h1064
  by_cases h1072 : i < 1080
  · exact chunk1072 i (by omega) h1072
  by_cases h1080 : i < 1088
  · exact chunk1080 i (by omega) h1080
  by_cases h1088 : i < 1096
  · exact chunk1088 i (by omega) h1088
  by_cases h1096 : i < 1104
  · exact chunk1096 i (by omega) h1096
  by_cases h1104 : i < 1112
  · exact chunk1104 i (by omega) h1104
  by_cases h1112 : i < 1120
  · exact chunk1112 i (by omega) h1112
  by_cases h1120 : i < 1128
  · exact chunk1120 i (by omega) h1120
  by_cases h1128 : i < 1136
  · exact chunk1128 i (by omega) h1128
  by_cases h1136 : i < 1144
  · exact chunk1136 i (by omega) h1136
  exact chunk1144 i (by omega) hi

end Erdos364.Sieve.Lower
