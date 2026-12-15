import JSP300.Sieve13Run10
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Lower
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private theorem chunk1408 (i : ℕ) (hl : 1408 ≤ i) (hh : i < 1424) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1424 (i : ℕ) (hl : 1424 ≤ i) (hh : i < 1440) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1440 (i : ℕ) (hl : 1440 ≤ i) (hh : i < 1456) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1456 (i : ℕ) (hl : 1456 ≤ i) (hh : i < 1472) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1472 (i : ℕ) (hl : 1472 ≤ i) (hh : i < 1488) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1488 (i : ℕ) (hl : 1488 ≤ i) (hh : i < 1504) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1504 (i : ℕ) (hl : 1504 ≤ i) (hh : i < 1520) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1520 (i : ℕ) (hl : 1520 ≤ i) (hh : i < 1536) :
    grid i = true := by
  interval_cases i <;> decide +kernel

theorem runs11 (i : ℕ) (hl : 1408 ≤ i) (hi : i < 1536) : grid i = true := by
  by_cases h1408 : i < 1424
  · exact chunk1408 i (by omega) h1408
  by_cases h1424 : i < 1440
  · exact chunk1424 i (by omega) h1424
  by_cases h1440 : i < 1456
  · exact chunk1440 i (by omega) h1440
  by_cases h1456 : i < 1472
  · exact chunk1456 i (by omega) h1456
  by_cases h1472 : i < 1488
  · exact chunk1472 i (by omega) h1472
  by_cases h1488 : i < 1504
  · exact chunk1488 i (by omega) h1488
  by_cases h1504 : i < 1520
  · exact chunk1504 i (by omega) h1504
  exact chunk1520 i (by omega) hi

end Erdos364.Sieve.Lower
