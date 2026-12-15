import JSP300.Sieve13Run09
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Lower
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private theorem chunk1280 (i : ℕ) (hl : 1280 ≤ i) (hh : i < 1296) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1296 (i : ℕ) (hl : 1296 ≤ i) (hh : i < 1312) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1312 (i : ℕ) (hl : 1312 ≤ i) (hh : i < 1328) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1328 (i : ℕ) (hl : 1328 ≤ i) (hh : i < 1344) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1344 (i : ℕ) (hl : 1344 ≤ i) (hh : i < 1360) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1360 (i : ℕ) (hl : 1360 ≤ i) (hh : i < 1376) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1376 (i : ℕ) (hl : 1376 ≤ i) (hh : i < 1392) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1392 (i : ℕ) (hl : 1392 ≤ i) (hh : i < 1408) :
    grid i = true := by
  interval_cases i <;> decide +kernel

theorem runs10 (i : ℕ) (hl : 1280 ≤ i) (hi : i < 1408) : grid i = true := by
  by_cases h1280 : i < 1296
  · exact chunk1280 i (by omega) h1280
  by_cases h1296 : i < 1312
  · exact chunk1296 i (by omega) h1296
  by_cases h1312 : i < 1328
  · exact chunk1312 i (by omega) h1312
  by_cases h1328 : i < 1344
  · exact chunk1328 i (by omega) h1328
  by_cases h1344 : i < 1360
  · exact chunk1344 i (by omega) h1344
  by_cases h1360 : i < 1376
  · exact chunk1360 i (by omega) h1360
  by_cases h1376 : i < 1392
  · exact chunk1376 i (by omega) h1376
  exact chunk1392 i (by omega) hi

end Erdos364.Sieve.Lower
