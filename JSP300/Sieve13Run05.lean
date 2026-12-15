import JSP300.Sieve13Run04
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Lower
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private theorem chunk640 (i : ℕ) (hl : 640 ≤ i) (hh : i < 648) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk648 (i : ℕ) (hl : 648 ≤ i) (hh : i < 656) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk656 (i : ℕ) (hl : 656 ≤ i) (hh : i < 664) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk664 (i : ℕ) (hl : 664 ≤ i) (hh : i < 672) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk672 (i : ℕ) (hl : 672 ≤ i) (hh : i < 680) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk680 (i : ℕ) (hl : 680 ≤ i) (hh : i < 688) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk688 (i : ℕ) (hl : 688 ≤ i) (hh : i < 696) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk696 (i : ℕ) (hl : 696 ≤ i) (hh : i < 704) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk704 (i : ℕ) (hl : 704 ≤ i) (hh : i < 712) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk712 (i : ℕ) (hl : 712 ≤ i) (hh : i < 720) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk720 (i : ℕ) (hl : 720 ≤ i) (hh : i < 728) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk728 (i : ℕ) (hl : 728 ≤ i) (hh : i < 736) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk736 (i : ℕ) (hl : 736 ≤ i) (hh : i < 744) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk744 (i : ℕ) (hl : 744 ≤ i) (hh : i < 752) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk752 (i : ℕ) (hl : 752 ≤ i) (hh : i < 760) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk760 (i : ℕ) (hl : 760 ≤ i) (hh : i < 768) :
    grid i = true := by
  interval_cases i <;> decide +kernel

theorem runs5 (i : ℕ) (hl : 640 ≤ i) (hi : i < 768) : grid i = true := by
  by_cases h640 : i < 648
  · exact chunk640 i (by omega) h640
  by_cases h648 : i < 656
  · exact chunk648 i (by omega) h648
  by_cases h656 : i < 664
  · exact chunk656 i (by omega) h656
  by_cases h664 : i < 672
  · exact chunk664 i (by omega) h664
  by_cases h672 : i < 680
  · exact chunk672 i (by omega) h672
  by_cases h680 : i < 688
  · exact chunk680 i (by omega) h680
  by_cases h688 : i < 696
  · exact chunk688 i (by omega) h688
  by_cases h696 : i < 704
  · exact chunk696 i (by omega) h696
  by_cases h704 : i < 712
  · exact chunk704 i (by omega) h704
  by_cases h712 : i < 720
  · exact chunk712 i (by omega) h712
  by_cases h720 : i < 728
  · exact chunk720 i (by omega) h720
  by_cases h728 : i < 736
  · exact chunk728 i (by omega) h728
  by_cases h736 : i < 744
  · exact chunk736 i (by omega) h736
  by_cases h744 : i < 752
  · exact chunk744 i (by omega) h744
  by_cases h752 : i < 760
  · exact chunk752 i (by omega) h752
  exact chunk760 i (by omega) hi

end Erdos364.Sieve.Lower
