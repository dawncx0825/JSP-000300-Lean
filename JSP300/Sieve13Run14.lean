import JSP300.Sieve13Run13
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Lower
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private theorem chunk1792 (i : ℕ) (hl : 1792 ≤ i) (hh : i < 1808) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1808 (i : ℕ) (hl : 1808 ≤ i) (hh : i < 1824) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1824 (i : ℕ) (hl : 1824 ≤ i) (hh : i < 1840) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1840 (i : ℕ) (hl : 1840 ≤ i) (hh : i < 1856) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1856 (i : ℕ) (hl : 1856 ≤ i) (hh : i < 1872) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1872 (i : ℕ) (hl : 1872 ≤ i) (hh : i < 1888) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1888 (i : ℕ) (hl : 1888 ≤ i) (hh : i < 1904) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1904 (i : ℕ) (hl : 1904 ≤ i) (hh : i < 1920) :
    grid i = true := by
  interval_cases i <;> decide +kernel

theorem runs14 (i : ℕ) (hl : 1792 ≤ i) (hi : i < 1920) : grid i = true := by
  by_cases h1792 : i < 1808
  · exact chunk1792 i (by omega) h1792
  by_cases h1808 : i < 1824
  · exact chunk1808 i (by omega) h1808
  by_cases h1824 : i < 1840
  · exact chunk1824 i (by omega) h1824
  by_cases h1840 : i < 1856
  · exact chunk1840 i (by omega) h1840
  by_cases h1856 : i < 1872
  · exact chunk1856 i (by omega) h1856
  by_cases h1872 : i < 1888
  · exact chunk1872 i (by omega) h1872
  by_cases h1888 : i < 1904
  · exact chunk1888 i (by omega) h1888
  exact chunk1904 i (by omega) hi

end Erdos364.Sieve.Lower
