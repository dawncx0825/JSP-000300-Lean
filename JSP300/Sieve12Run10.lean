import JSP300.Sieve12Run09
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Twelve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

private theorem chunk6656 (b : ℕ) (hl : 6656 ≤ b) (hh : b < 6672) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6672 (b : ℕ) (hl : 6672 ≤ b) (hh : b < 6688) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6688 (b : ℕ) (hl : 6688 ≤ b) (hh : b < 6704) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6704 (b : ℕ) (hl : 6704 ≤ b) (hh : b < 6720) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6720 (b : ℕ) (hl : 6720 ≤ b) (hh : b < 6736) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6736 (b : ℕ) (hl : 6736 ≤ b) (hh : b < 6752) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6752 (b : ℕ) (hl : 6752 ≤ b) (hh : b < 6768) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6768 (b : ℕ) (hl : 6768 ≤ b) (hh : b < 6784) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6784 (b : ℕ) (hl : 6784 ≤ b) (hh : b < 6800) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6800 (b : ℕ) (hl : 6800 ≤ b) (hh : b < 6816) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6816 (b : ℕ) (hl : 6816 ≤ b) (hh : b < 6832) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6832 (b : ℕ) (hl : 6832 ≤ b) (hh : b < 6848) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6848 (b : ℕ) (hl : 6848 ≤ b) (hh : b < 6864) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6864 (b : ℕ) (hl : 6864 ≤ b) (hh : b < 6880) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6880 (b : ℕ) (hl : 6880 ≤ b) (hh : b < 6896) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk6896 (b : ℕ) (hl : 6896 ≤ b) (hh : b < 6912) :
    row b = true := by
  interval_cases b <;> decide +kernel

theorem runs10 (b : ℕ) (hl : 6656 ≤ b) (hi : b < 6912) : row b = true := by
  by_cases h6656 : b < 6672
  · exact chunk6656 b (by omega) h6656
  by_cases h6672 : b < 6688
  · exact chunk6672 b (by omega) h6672
  by_cases h6688 : b < 6704
  · exact chunk6688 b (by omega) h6688
  by_cases h6704 : b < 6720
  · exact chunk6704 b (by omega) h6704
  by_cases h6720 : b < 6736
  · exact chunk6720 b (by omega) h6720
  by_cases h6736 : b < 6752
  · exact chunk6736 b (by omega) h6736
  by_cases h6752 : b < 6768
  · exact chunk6752 b (by omega) h6752
  by_cases h6768 : b < 6784
  · exact chunk6768 b (by omega) h6768
  by_cases h6784 : b < 6800
  · exact chunk6784 b (by omega) h6784
  by_cases h6800 : b < 6816
  · exact chunk6800 b (by omega) h6800
  by_cases h6816 : b < 6832
  · exact chunk6816 b (by omega) h6816
  by_cases h6832 : b < 6848
  · exact chunk6832 b (by omega) h6832
  by_cases h6848 : b < 6864
  · exact chunk6848 b (by omega) h6848
  by_cases h6864 : b < 6880
  · exact chunk6864 b (by omega) h6864
  by_cases h6880 : b < 6896
  · exact chunk6880 b (by omega) h6880
  exact chunk6896 b (by omega) hi

end Erdos364.Sieve.Twelve
