import JSP300.Sieve12Run04
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Twelve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

private theorem chunk5376 (b : ℕ) (hl : 5376 ≤ b) (hh : b < 5384) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5384 (b : ℕ) (hl : 5384 ≤ b) (hh : b < 5392) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5392 (b : ℕ) (hl : 5392 ≤ b) (hh : b < 5400) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5400 (b : ℕ) (hl : 5400 ≤ b) (hh : b < 5408) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5408 (b : ℕ) (hl : 5408 ≤ b) (hh : b < 5416) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5416 (b : ℕ) (hl : 5416 ≤ b) (hh : b < 5424) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5424 (b : ℕ) (hl : 5424 ≤ b) (hh : b < 5432) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5432 (b : ℕ) (hl : 5432 ≤ b) (hh : b < 5440) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5440 (b : ℕ) (hl : 5440 ≤ b) (hh : b < 5448) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5448 (b : ℕ) (hl : 5448 ≤ b) (hh : b < 5456) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5456 (b : ℕ) (hl : 5456 ≤ b) (hh : b < 5464) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5464 (b : ℕ) (hl : 5464 ≤ b) (hh : b < 5472) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5472 (b : ℕ) (hl : 5472 ≤ b) (hh : b < 5480) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5480 (b : ℕ) (hl : 5480 ≤ b) (hh : b < 5488) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5488 (b : ℕ) (hl : 5488 ≤ b) (hh : b < 5496) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5496 (b : ℕ) (hl : 5496 ≤ b) (hh : b < 5504) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5504 (b : ℕ) (hl : 5504 ≤ b) (hh : b < 5512) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5512 (b : ℕ) (hl : 5512 ≤ b) (hh : b < 5520) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5520 (b : ℕ) (hl : 5520 ≤ b) (hh : b < 5528) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5528 (b : ℕ) (hl : 5528 ≤ b) (hh : b < 5536) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5536 (b : ℕ) (hl : 5536 ≤ b) (hh : b < 5544) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5544 (b : ℕ) (hl : 5544 ≤ b) (hh : b < 5552) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5552 (b : ℕ) (hl : 5552 ≤ b) (hh : b < 5560) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5560 (b : ℕ) (hl : 5560 ≤ b) (hh : b < 5568) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5568 (b : ℕ) (hl : 5568 ≤ b) (hh : b < 5576) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5576 (b : ℕ) (hl : 5576 ≤ b) (hh : b < 5584) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5584 (b : ℕ) (hl : 5584 ≤ b) (hh : b < 5592) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5592 (b : ℕ) (hl : 5592 ≤ b) (hh : b < 5600) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5600 (b : ℕ) (hl : 5600 ≤ b) (hh : b < 5608) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5608 (b : ℕ) (hl : 5608 ≤ b) (hh : b < 5616) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5616 (b : ℕ) (hl : 5616 ≤ b) (hh : b < 5624) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5624 (b : ℕ) (hl : 5624 ≤ b) (hh : b < 5632) :
    row b = true := by
  interval_cases b <;> decide +kernel

theorem runs5 (b : ℕ) (hl : 5376 ≤ b) (hi : b < 5632) : row b = true := by
  by_cases h5376 : b < 5384
  · exact chunk5376 b (by omega) h5376
  by_cases h5384 : b < 5392
  · exact chunk5384 b (by omega) h5384
  by_cases h5392 : b < 5400
  · exact chunk5392 b (by omega) h5392
  by_cases h5400 : b < 5408
  · exact chunk5400 b (by omega) h5400
  by_cases h5408 : b < 5416
  · exact chunk5408 b (by omega) h5408
  by_cases h5416 : b < 5424
  · exact chunk5416 b (by omega) h5416
  by_cases h5424 : b < 5432
  · exact chunk5424 b (by omega) h5424
  by_cases h5432 : b < 5440
  · exact chunk5432 b (by omega) h5432
  by_cases h5440 : b < 5448
  · exact chunk5440 b (by omega) h5440
  by_cases h5448 : b < 5456
  · exact chunk5448 b (by omega) h5448
  by_cases h5456 : b < 5464
  · exact chunk5456 b (by omega) h5456
  by_cases h5464 : b < 5472
  · exact chunk5464 b (by omega) h5464
  by_cases h5472 : b < 5480
  · exact chunk5472 b (by omega) h5472
  by_cases h5480 : b < 5488
  · exact chunk5480 b (by omega) h5480
  by_cases h5488 : b < 5496
  · exact chunk5488 b (by omega) h5488
  by_cases h5496 : b < 5504
  · exact chunk5496 b (by omega) h5496
  by_cases h5504 : b < 5512
  · exact chunk5504 b (by omega) h5504
  by_cases h5512 : b < 5520
  · exact chunk5512 b (by omega) h5512
  by_cases h5520 : b < 5528
  · exact chunk5520 b (by omega) h5520
  by_cases h5528 : b < 5536
  · exact chunk5528 b (by omega) h5528
  by_cases h5536 : b < 5544
  · exact chunk5536 b (by omega) h5536
  by_cases h5544 : b < 5552
  · exact chunk5544 b (by omega) h5544
  by_cases h5552 : b < 5560
  · exact chunk5552 b (by omega) h5552
  by_cases h5560 : b < 5568
  · exact chunk5560 b (by omega) h5560
  by_cases h5568 : b < 5576
  · exact chunk5568 b (by omega) h5568
  by_cases h5576 : b < 5584
  · exact chunk5576 b (by omega) h5576
  by_cases h5584 : b < 5592
  · exact chunk5584 b (by omega) h5584
  by_cases h5592 : b < 5600
  · exact chunk5592 b (by omega) h5592
  by_cases h5600 : b < 5608
  · exact chunk5600 b (by omega) h5600
  by_cases h5608 : b < 5616
  · exact chunk5608 b (by omega) h5608
  by_cases h5616 : b < 5624
  · exact chunk5616 b (by omega) h5616
  exact chunk5624 b (by omega) hi

end Erdos364.Sieve.Twelve
