import JSP300.Sieve12Run13
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Twelve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

private theorem chunk7680 (b : ℕ) (hl : 7680 ≤ b) (hh : b < 7712) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7712 (b : ℕ) (hl : 7712 ≤ b) (hh : b < 7744) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7744 (b : ℕ) (hl : 7744 ≤ b) (hh : b < 7776) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7776 (b : ℕ) (hl : 7776 ≤ b) (hh : b < 7808) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7808 (b : ℕ) (hl : 7808 ≤ b) (hh : b < 7840) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7840 (b : ℕ) (hl : 7840 ≤ b) (hh : b < 7872) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7872 (b : ℕ) (hl : 7872 ≤ b) (hh : b < 7904) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk7904 (b : ℕ) (hl : 7904 ≤ b) (hh : b < 7936) :
    row b = true := by
  interval_cases b <;> decide +kernel

theorem runs14 (b : ℕ) (hl : 7680 ≤ b) (hi : b < 7936) : row b = true := by
  by_cases h7680 : b < 7712
  · exact chunk7680 b (by omega) h7680
  by_cases h7712 : b < 7744
  · exact chunk7712 b (by omega) h7712
  by_cases h7744 : b < 7776
  · exact chunk7744 b (by omega) h7744
  by_cases h7776 : b < 7808
  · exact chunk7776 b (by omega) h7776
  by_cases h7808 : b < 7840
  · exact chunk7808 b (by omega) h7808
  by_cases h7840 : b < 7872
  · exact chunk7840 b (by omega) h7840
  by_cases h7872 : b < 7904
  · exact chunk7872 b (by omega) h7872
  exact chunk7904 b (by omega) hi

end Erdos364.Sieve.Twelve
