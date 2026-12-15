import JSP300.Sieve13Run05
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Lower
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private theorem chunk768 (i : ℕ) (hl : 768 ≤ i) (hh : i < 776) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk776 (i : ℕ) (hl : 776 ≤ i) (hh : i < 784) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk784 (i : ℕ) (hl : 784 ≤ i) (hh : i < 792) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk792 (i : ℕ) (hl : 792 ≤ i) (hh : i < 800) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk800 (i : ℕ) (hl : 800 ≤ i) (hh : i < 808) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk808 (i : ℕ) (hl : 808 ≤ i) (hh : i < 816) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk816 (i : ℕ) (hl : 816 ≤ i) (hh : i < 824) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk824 (i : ℕ) (hl : 824 ≤ i) (hh : i < 832) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk832 (i : ℕ) (hl : 832 ≤ i) (hh : i < 840) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk840 (i : ℕ) (hl : 840 ≤ i) (hh : i < 848) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk848 (i : ℕ) (hl : 848 ≤ i) (hh : i < 856) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk856 (i : ℕ) (hl : 856 ≤ i) (hh : i < 864) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk864 (i : ℕ) (hl : 864 ≤ i) (hh : i < 872) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk872 (i : ℕ) (hl : 872 ≤ i) (hh : i < 880) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk880 (i : ℕ) (hl : 880 ≤ i) (hh : i < 888) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk888 (i : ℕ) (hl : 888 ≤ i) (hh : i < 896) :
    grid i = true := by
  interval_cases i <;> decide +kernel

theorem runs6 (i : ℕ) (hl : 768 ≤ i) (hi : i < 896) : grid i = true := by
  by_cases h768 : i < 776
  · exact chunk768 i (by omega) h768
  by_cases h776 : i < 784
  · exact chunk776 i (by omega) h776
  by_cases h784 : i < 792
  · exact chunk784 i (by omega) h784
  by_cases h792 : i < 800
  · exact chunk792 i (by omega) h792
  by_cases h800 : i < 808
  · exact chunk800 i (by omega) h800
  by_cases h808 : i < 816
  · exact chunk808 i (by omega) h808
  by_cases h816 : i < 824
  · exact chunk816 i (by omega) h816
  by_cases h824 : i < 832
  · exact chunk824 i (by omega) h824
  by_cases h832 : i < 840
  · exact chunk832 i (by omega) h832
  by_cases h840 : i < 848
  · exact chunk840 i (by omega) h840
  by_cases h848 : i < 856
  · exact chunk848 i (by omega) h848
  by_cases h856 : i < 864
  · exact chunk856 i (by omega) h856
  by_cases h864 : i < 872
  · exact chunk864 i (by omega) h864
  by_cases h872 : i < 880
  · exact chunk872 i (by omega) h872
  by_cases h880 : i < 888
  · exact chunk880 i (by omega) h880
  exact chunk888 i (by omega) hi

end Erdos364.Sieve.Lower
