import JSP300.Sieve13Run14
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Lower
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private theorem chunk1920 (i : ℕ) (hl : 1920 ≤ i) (hh : i < 1936) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1936 (i : ℕ) (hl : 1936 ≤ i) (hh : i < 1952) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1952 (i : ℕ) (hl : 1952 ≤ i) (hh : i < 1968) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1968 (i : ℕ) (hl : 1968 ≤ i) (hh : i < 1984) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1984 (i : ℕ) (hl : 1984 ≤ i) (hh : i < 2000) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk2000 (i : ℕ) (hl : 2000 ≤ i) (hh : i < 2016) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk2016 (i : ℕ) (hl : 2016 ≤ i) (hh : i < 2032) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk2032 (i : ℕ) (hl : 2032 ≤ i) (hh : i < 2048) :
    grid i = true := by
  interval_cases i <;> decide +kernel

theorem runs15 (i : ℕ) (hl : 1920 ≤ i) (hi : i < 2048) : grid i = true := by
  by_cases h1920 : i < 1936
  · exact chunk1920 i (by omega) h1920
  by_cases h1936 : i < 1952
  · exact chunk1936 i (by omega) h1936
  by_cases h1952 : i < 1968
  · exact chunk1952 i (by omega) h1952
  by_cases h1968 : i < 1984
  · exact chunk1968 i (by omega) h1968
  by_cases h1984 : i < 2000
  · exact chunk1984 i (by omega) h1984
  by_cases h2000 : i < 2016
  · exact chunk2000 i (by omega) h2000
  by_cases h2016 : i < 2032
  · exact chunk2016 i (by omega) h2016
  exact chunk2032 i (by omega) hi

end Erdos364.Sieve.Lower
