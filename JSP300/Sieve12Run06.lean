import JSP300.Sieve12Run05
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Twelve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

private theorem chunk5632 (b : ℕ) (hl : 5632 ≤ b) (hh : b < 5648) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5648 (b : ℕ) (hl : 5648 ≤ b) (hh : b < 5664) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5664 (b : ℕ) (hl : 5664 ≤ b) (hh : b < 5680) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5680 (b : ℕ) (hl : 5680 ≤ b) (hh : b < 5696) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5696 (b : ℕ) (hl : 5696 ≤ b) (hh : b < 5712) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5712 (b : ℕ) (hl : 5712 ≤ b) (hh : b < 5728) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5728 (b : ℕ) (hl : 5728 ≤ b) (hh : b < 5744) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5744 (b : ℕ) (hl : 5744 ≤ b) (hh : b < 5760) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5760 (b : ℕ) (hl : 5760 ≤ b) (hh : b < 5776) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5776 (b : ℕ) (hl : 5776 ≤ b) (hh : b < 5792) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5792 (b : ℕ) (hl : 5792 ≤ b) (hh : b < 5808) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5808 (b : ℕ) (hl : 5808 ≤ b) (hh : b < 5824) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5824 (b : ℕ) (hl : 5824 ≤ b) (hh : b < 5840) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5840 (b : ℕ) (hl : 5840 ≤ b) (hh : b < 5856) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5856 (b : ℕ) (hl : 5856 ≤ b) (hh : b < 5872) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5872 (b : ℕ) (hl : 5872 ≤ b) (hh : b < 5888) :
    row b = true := by
  interval_cases b <;> decide +kernel

theorem runs6 (b : ℕ) (hl : 5632 ≤ b) (hi : b < 5888) : row b = true := by
  by_cases h5632 : b < 5648
  · exact chunk5632 b (by omega) h5632
  by_cases h5648 : b < 5664
  · exact chunk5648 b (by omega) h5648
  by_cases h5664 : b < 5680
  · exact chunk5664 b (by omega) h5664
  by_cases h5680 : b < 5696
  · exact chunk5680 b (by omega) h5680
  by_cases h5696 : b < 5712
  · exact chunk5696 b (by omega) h5696
  by_cases h5712 : b < 5728
  · exact chunk5712 b (by omega) h5712
  by_cases h5728 : b < 5744
  · exact chunk5728 b (by omega) h5728
  by_cases h5744 : b < 5760
  · exact chunk5744 b (by omega) h5744
  by_cases h5760 : b < 5776
  · exact chunk5760 b (by omega) h5760
  by_cases h5776 : b < 5792
  · exact chunk5776 b (by omega) h5776
  by_cases h5792 : b < 5808
  · exact chunk5792 b (by omega) h5792
  by_cases h5808 : b < 5824
  · exact chunk5808 b (by omega) h5808
  by_cases h5824 : b < 5840
  · exact chunk5824 b (by omega) h5824
  by_cases h5840 : b < 5856
  · exact chunk5840 b (by omega) h5840
  by_cases h5856 : b < 5872
  · exact chunk5856 b (by omega) h5856
  exact chunk5872 b (by omega) hi

end Erdos364.Sieve.Twelve
