import JSP300.Sieve13Run11
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Lower
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private theorem chunk1536 (i : ℕ) (hl : 1536 ≤ i) (hh : i < 1552) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1552 (i : ℕ) (hl : 1552 ≤ i) (hh : i < 1568) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1568 (i : ℕ) (hl : 1568 ≤ i) (hh : i < 1584) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1584 (i : ℕ) (hl : 1584 ≤ i) (hh : i < 1600) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1600 (i : ℕ) (hl : 1600 ≤ i) (hh : i < 1616) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1616 (i : ℕ) (hl : 1616 ≤ i) (hh : i < 1632) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1632 (i : ℕ) (hl : 1632 ≤ i) (hh : i < 1648) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1648 (i : ℕ) (hl : 1648 ≤ i) (hh : i < 1664) :
    grid i = true := by
  interval_cases i <;> decide +kernel

theorem runs12 (i : ℕ) (hl : 1536 ≤ i) (hi : i < 1664) : grid i = true := by
  by_cases h1536 : i < 1552
  · exact chunk1536 i (by omega) h1536
  by_cases h1552 : i < 1568
  · exact chunk1552 i (by omega) h1552
  by_cases h1568 : i < 1584
  · exact chunk1568 i (by omega) h1568
  by_cases h1584 : i < 1600
  · exact chunk1584 i (by omega) h1584
  by_cases h1600 : i < 1616
  · exact chunk1600 i (by omega) h1600
  by_cases h1616 : i < 1632
  · exact chunk1616 i (by omega) h1616
  by_cases h1632 : i < 1648
  · exact chunk1632 i (by omega) h1632
  exact chunk1648 i (by omega) hi

end Erdos364.Sieve.Lower
