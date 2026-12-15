import JSP300.Sieve12Run01
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Twelve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

private theorem chunk4608 (b : ℕ) (hl : 4608 ≤ b) (hh : b < 4616) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4616 (b : ℕ) (hl : 4616 ≤ b) (hh : b < 4624) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4624 (b : ℕ) (hl : 4624 ≤ b) (hh : b < 4632) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4632 (b : ℕ) (hl : 4632 ≤ b) (hh : b < 4640) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4640 (b : ℕ) (hl : 4640 ≤ b) (hh : b < 4648) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4648 (b : ℕ) (hl : 4648 ≤ b) (hh : b < 4656) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4656 (b : ℕ) (hl : 4656 ≤ b) (hh : b < 4664) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4664 (b : ℕ) (hl : 4664 ≤ b) (hh : b < 4672) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4672 (b : ℕ) (hl : 4672 ≤ b) (hh : b < 4680) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4680 (b : ℕ) (hl : 4680 ≤ b) (hh : b < 4688) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4688 (b : ℕ) (hl : 4688 ≤ b) (hh : b < 4696) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4696 (b : ℕ) (hl : 4696 ≤ b) (hh : b < 4704) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4704 (b : ℕ) (hl : 4704 ≤ b) (hh : b < 4712) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4712 (b : ℕ) (hl : 4712 ≤ b) (hh : b < 4720) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4720 (b : ℕ) (hl : 4720 ≤ b) (hh : b < 4728) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4728 (b : ℕ) (hl : 4728 ≤ b) (hh : b < 4736) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4736 (b : ℕ) (hl : 4736 ≤ b) (hh : b < 4744) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4744 (b : ℕ) (hl : 4744 ≤ b) (hh : b < 4752) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4752 (b : ℕ) (hl : 4752 ≤ b) (hh : b < 4760) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4760 (b : ℕ) (hl : 4760 ≤ b) (hh : b < 4768) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4768 (b : ℕ) (hl : 4768 ≤ b) (hh : b < 4776) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4776 (b : ℕ) (hl : 4776 ≤ b) (hh : b < 4784) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4784 (b : ℕ) (hl : 4784 ≤ b) (hh : b < 4792) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4792 (b : ℕ) (hl : 4792 ≤ b) (hh : b < 4800) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4800 (b : ℕ) (hl : 4800 ≤ b) (hh : b < 4808) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4808 (b : ℕ) (hl : 4808 ≤ b) (hh : b < 4816) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4816 (b : ℕ) (hl : 4816 ≤ b) (hh : b < 4824) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4824 (b : ℕ) (hl : 4824 ≤ b) (hh : b < 4832) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4832 (b : ℕ) (hl : 4832 ≤ b) (hh : b < 4840) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4840 (b : ℕ) (hl : 4840 ≤ b) (hh : b < 4848) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4848 (b : ℕ) (hl : 4848 ≤ b) (hh : b < 4856) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4856 (b : ℕ) (hl : 4856 ≤ b) (hh : b < 4864) :
    row b = true := by
  interval_cases b <;> decide +kernel

theorem runs2 (b : ℕ) (hl : 4608 ≤ b) (hi : b < 4864) : row b = true := by
  by_cases h4608 : b < 4616
  · exact chunk4608 b (by omega) h4608
  by_cases h4616 : b < 4624
  · exact chunk4616 b (by omega) h4616
  by_cases h4624 : b < 4632
  · exact chunk4624 b (by omega) h4624
  by_cases h4632 : b < 4640
  · exact chunk4632 b (by omega) h4632
  by_cases h4640 : b < 4648
  · exact chunk4640 b (by omega) h4640
  by_cases h4648 : b < 4656
  · exact chunk4648 b (by omega) h4648
  by_cases h4656 : b < 4664
  · exact chunk4656 b (by omega) h4656
  by_cases h4664 : b < 4672
  · exact chunk4664 b (by omega) h4664
  by_cases h4672 : b < 4680
  · exact chunk4672 b (by omega) h4672
  by_cases h4680 : b < 4688
  · exact chunk4680 b (by omega) h4680
  by_cases h4688 : b < 4696
  · exact chunk4688 b (by omega) h4688
  by_cases h4696 : b < 4704
  · exact chunk4696 b (by omega) h4696
  by_cases h4704 : b < 4712
  · exact chunk4704 b (by omega) h4704
  by_cases h4712 : b < 4720
  · exact chunk4712 b (by omega) h4712
  by_cases h4720 : b < 4728
  · exact chunk4720 b (by omega) h4720
  by_cases h4728 : b < 4736
  · exact chunk4728 b (by omega) h4728
  by_cases h4736 : b < 4744
  · exact chunk4736 b (by omega) h4736
  by_cases h4744 : b < 4752
  · exact chunk4744 b (by omega) h4744
  by_cases h4752 : b < 4760
  · exact chunk4752 b (by omega) h4752
  by_cases h4760 : b < 4768
  · exact chunk4760 b (by omega) h4760
  by_cases h4768 : b < 4776
  · exact chunk4768 b (by omega) h4768
  by_cases h4776 : b < 4784
  · exact chunk4776 b (by omega) h4776
  by_cases h4784 : b < 4792
  · exact chunk4784 b (by omega) h4784
  by_cases h4792 : b < 4800
  · exact chunk4792 b (by omega) h4792
  by_cases h4800 : b < 4808
  · exact chunk4800 b (by omega) h4800
  by_cases h4808 : b < 4816
  · exact chunk4808 b (by omega) h4808
  by_cases h4816 : b < 4824
  · exact chunk4816 b (by omega) h4816
  by_cases h4824 : b < 4832
  · exact chunk4824 b (by omega) h4824
  by_cases h4832 : b < 4840
  · exact chunk4832 b (by omega) h4832
  by_cases h4840 : b < 4848
  · exact chunk4840 b (by omega) h4840
  by_cases h4848 : b < 4856
  · exact chunk4848 b (by omega) h4848
  exact chunk4856 b (by omega) hi

end Erdos364.Sieve.Twelve
