import JSP300.Sieve13Run03
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Lower
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private theorem chunk512 (i : ℕ) (hl : 512 ≤ i) (hh : i < 520) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk520 (i : ℕ) (hl : 520 ≤ i) (hh : i < 528) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk528 (i : ℕ) (hl : 528 ≤ i) (hh : i < 536) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk536 (i : ℕ) (hl : 536 ≤ i) (hh : i < 544) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk544 (i : ℕ) (hl : 544 ≤ i) (hh : i < 552) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk552 (i : ℕ) (hl : 552 ≤ i) (hh : i < 560) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk560 (i : ℕ) (hl : 560 ≤ i) (hh : i < 568) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk568 (i : ℕ) (hl : 568 ≤ i) (hh : i < 576) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk576 (i : ℕ) (hl : 576 ≤ i) (hh : i < 584) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk584 (i : ℕ) (hl : 584 ≤ i) (hh : i < 592) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk592 (i : ℕ) (hl : 592 ≤ i) (hh : i < 600) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk600 (i : ℕ) (hl : 600 ≤ i) (hh : i < 608) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk608 (i : ℕ) (hl : 608 ≤ i) (hh : i < 616) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk616 (i : ℕ) (hl : 616 ≤ i) (hh : i < 624) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk624 (i : ℕ) (hl : 624 ≤ i) (hh : i < 632) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk632 (i : ℕ) (hl : 632 ≤ i) (hh : i < 640) :
    grid i = true := by
  interval_cases i <;> decide +kernel

theorem runs4 (i : ℕ) (hl : 512 ≤ i) (hi : i < 640) : grid i = true := by
  by_cases h512 : i < 520
  · exact chunk512 i (by omega) h512
  by_cases h520 : i < 528
  · exact chunk520 i (by omega) h520
  by_cases h528 : i < 536
  · exact chunk528 i (by omega) h528
  by_cases h536 : i < 544
  · exact chunk536 i (by omega) h536
  by_cases h544 : i < 552
  · exact chunk544 i (by omega) h544
  by_cases h552 : i < 560
  · exact chunk552 i (by omega) h552
  by_cases h560 : i < 568
  · exact chunk560 i (by omega) h560
  by_cases h568 : i < 576
  · exact chunk568 i (by omega) h568
  by_cases h576 : i < 584
  · exact chunk576 i (by omega) h576
  by_cases h584 : i < 592
  · exact chunk584 i (by omega) h584
  by_cases h592 : i < 600
  · exact chunk592 i (by omega) h592
  by_cases h600 : i < 608
  · exact chunk600 i (by omega) h600
  by_cases h608 : i < 616
  · exact chunk608 i (by omega) h608
  by_cases h616 : i < 624
  · exact chunk616 i (by omega) h616
  by_cases h624 : i < 632
  · exact chunk624 i (by omega) h624
  exact chunk632 i (by omega) hi

end Erdos364.Sieve.Lower
