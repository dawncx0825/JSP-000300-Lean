import JSP300.Sieve13Run08
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Lower
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private theorem chunk1152 (i : ℕ) (hl : 1152 ≤ i) (hh : i < 1160) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1160 (i : ℕ) (hl : 1160 ≤ i) (hh : i < 1168) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1168 (i : ℕ) (hl : 1168 ≤ i) (hh : i < 1176) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1176 (i : ℕ) (hl : 1176 ≤ i) (hh : i < 1184) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1184 (i : ℕ) (hl : 1184 ≤ i) (hh : i < 1192) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1192 (i : ℕ) (hl : 1192 ≤ i) (hh : i < 1200) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1200 (i : ℕ) (hl : 1200 ≤ i) (hh : i < 1208) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1208 (i : ℕ) (hl : 1208 ≤ i) (hh : i < 1216) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1216 (i : ℕ) (hl : 1216 ≤ i) (hh : i < 1224) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1224 (i : ℕ) (hl : 1224 ≤ i) (hh : i < 1232) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1232 (i : ℕ) (hl : 1232 ≤ i) (hh : i < 1240) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1240 (i : ℕ) (hl : 1240 ≤ i) (hh : i < 1248) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1248 (i : ℕ) (hl : 1248 ≤ i) (hh : i < 1256) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1256 (i : ℕ) (hl : 1256 ≤ i) (hh : i < 1264) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1264 (i : ℕ) (hl : 1264 ≤ i) (hh : i < 1272) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1272 (i : ℕ) (hl : 1272 ≤ i) (hh : i < 1280) :
    grid i = true := by
  interval_cases i <;> decide +kernel

theorem runs9 (i : ℕ) (hl : 1152 ≤ i) (hi : i < 1280) : grid i = true := by
  by_cases h1152 : i < 1160
  · exact chunk1152 i (by omega) h1152
  by_cases h1160 : i < 1168
  · exact chunk1160 i (by omega) h1160
  by_cases h1168 : i < 1176
  · exact chunk1168 i (by omega) h1168
  by_cases h1176 : i < 1184
  · exact chunk1176 i (by omega) h1176
  by_cases h1184 : i < 1192
  · exact chunk1184 i (by omega) h1184
  by_cases h1192 : i < 1200
  · exact chunk1192 i (by omega) h1192
  by_cases h1200 : i < 1208
  · exact chunk1200 i (by omega) h1200
  by_cases h1208 : i < 1216
  · exact chunk1208 i (by omega) h1208
  by_cases h1216 : i < 1224
  · exact chunk1216 i (by omega) h1216
  by_cases h1224 : i < 1232
  · exact chunk1224 i (by omega) h1224
  by_cases h1232 : i < 1240
  · exact chunk1232 i (by omega) h1232
  by_cases h1240 : i < 1248
  · exact chunk1240 i (by omega) h1240
  by_cases h1248 : i < 1256
  · exact chunk1248 i (by omega) h1248
  by_cases h1256 : i < 1264
  · exact chunk1256 i (by omega) h1256
  by_cases h1264 : i < 1272
  · exact chunk1264 i (by omega) h1264
  exact chunk1272 i (by omega) hi

end Erdos364.Sieve.Lower
