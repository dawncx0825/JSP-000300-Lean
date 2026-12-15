import JSP300.Sieve13Run12
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Lower
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private theorem chunk1664 (i : ℕ) (hl : 1664 ≤ i) (hh : i < 1680) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1680 (i : ℕ) (hl : 1680 ≤ i) (hh : i < 1696) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1696 (i : ℕ) (hl : 1696 ≤ i) (hh : i < 1712) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1712 (i : ℕ) (hl : 1712 ≤ i) (hh : i < 1728) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1728 (i : ℕ) (hl : 1728 ≤ i) (hh : i < 1744) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1744 (i : ℕ) (hl : 1744 ≤ i) (hh : i < 1760) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1760 (i : ℕ) (hl : 1760 ≤ i) (hh : i < 1776) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1776 (i : ℕ) (hl : 1776 ≤ i) (hh : i < 1792) :
    grid i = true := by
  interval_cases i <;> decide +kernel

theorem runs13 (i : ℕ) (hl : 1664 ≤ i) (hi : i < 1792) : grid i = true := by
  by_cases h1664 : i < 1680
  · exact chunk1664 i (by omega) h1664
  by_cases h1680 : i < 1696
  · exact chunk1680 i (by omega) h1680
  by_cases h1696 : i < 1712
  · exact chunk1696 i (by omega) h1696
  by_cases h1712 : i < 1728
  · exact chunk1712 i (by omega) h1712
  by_cases h1728 : i < 1744
  · exact chunk1728 i (by omega) h1728
  by_cases h1744 : i < 1760
  · exact chunk1744 i (by omega) h1744
  by_cases h1760 : i < 1776
  · exact chunk1760 i (by omega) h1760
  exact chunk1776 i (by omega) hi

end Erdos364.Sieve.Lower
