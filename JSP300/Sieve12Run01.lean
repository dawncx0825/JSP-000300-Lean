import JSP300.Sieve12Run00
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Twelve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

private theorem chunk4352 (b : ℕ) (hl : 4352 ≤ b) (hh : b < 4360) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4360 (b : ℕ) (hl : 4360 ≤ b) (hh : b < 4368) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4368 (b : ℕ) (hl : 4368 ≤ b) (hh : b < 4376) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4376 (b : ℕ) (hl : 4376 ≤ b) (hh : b < 4384) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4384 (b : ℕ) (hl : 4384 ≤ b) (hh : b < 4392) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4392 (b : ℕ) (hl : 4392 ≤ b) (hh : b < 4400) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4400 (b : ℕ) (hl : 4400 ≤ b) (hh : b < 4408) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4408 (b : ℕ) (hl : 4408 ≤ b) (hh : b < 4416) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4416 (b : ℕ) (hl : 4416 ≤ b) (hh : b < 4424) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4424 (b : ℕ) (hl : 4424 ≤ b) (hh : b < 4432) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4432 (b : ℕ) (hl : 4432 ≤ b) (hh : b < 4440) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4440 (b : ℕ) (hl : 4440 ≤ b) (hh : b < 4448) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4448 (b : ℕ) (hl : 4448 ≤ b) (hh : b < 4456) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4456 (b : ℕ) (hl : 4456 ≤ b) (hh : b < 4464) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4464 (b : ℕ) (hl : 4464 ≤ b) (hh : b < 4472) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4472 (b : ℕ) (hl : 4472 ≤ b) (hh : b < 4480) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4480 (b : ℕ) (hl : 4480 ≤ b) (hh : b < 4488) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4488 (b : ℕ) (hl : 4488 ≤ b) (hh : b < 4496) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4496 (b : ℕ) (hl : 4496 ≤ b) (hh : b < 4504) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4504 (b : ℕ) (hl : 4504 ≤ b) (hh : b < 4512) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4512 (b : ℕ) (hl : 4512 ≤ b) (hh : b < 4520) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4520 (b : ℕ) (hl : 4520 ≤ b) (hh : b < 4528) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4528 (b : ℕ) (hl : 4528 ≤ b) (hh : b < 4536) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4536 (b : ℕ) (hl : 4536 ≤ b) (hh : b < 4544) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4544 (b : ℕ) (hl : 4544 ≤ b) (hh : b < 4552) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4552 (b : ℕ) (hl : 4552 ≤ b) (hh : b < 4560) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4560 (b : ℕ) (hl : 4560 ≤ b) (hh : b < 4568) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4568 (b : ℕ) (hl : 4568 ≤ b) (hh : b < 4576) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4576 (b : ℕ) (hl : 4576 ≤ b) (hh : b < 4584) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4584 (b : ℕ) (hl : 4584 ≤ b) (hh : b < 4592) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4592 (b : ℕ) (hl : 4592 ≤ b) (hh : b < 4600) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4600 (b : ℕ) (hl : 4600 ≤ b) (hh : b < 4608) :
    row b = true := by
  interval_cases b <;> decide +kernel

theorem runs1 (b : ℕ) (hl : 4352 ≤ b) (hi : b < 4608) : row b = true := by
  by_cases h4352 : b < 4360
  · exact chunk4352 b (by omega) h4352
  by_cases h4360 : b < 4368
  · exact chunk4360 b (by omega) h4360
  by_cases h4368 : b < 4376
  · exact chunk4368 b (by omega) h4368
  by_cases h4376 : b < 4384
  · exact chunk4376 b (by omega) h4376
  by_cases h4384 : b < 4392
  · exact chunk4384 b (by omega) h4384
  by_cases h4392 : b < 4400
  · exact chunk4392 b (by omega) h4392
  by_cases h4400 : b < 4408
  · exact chunk4400 b (by omega) h4400
  by_cases h4408 : b < 4416
  · exact chunk4408 b (by omega) h4408
  by_cases h4416 : b < 4424
  · exact chunk4416 b (by omega) h4416
  by_cases h4424 : b < 4432
  · exact chunk4424 b (by omega) h4424
  by_cases h4432 : b < 4440
  · exact chunk4432 b (by omega) h4432
  by_cases h4440 : b < 4448
  · exact chunk4440 b (by omega) h4440
  by_cases h4448 : b < 4456
  · exact chunk4448 b (by omega) h4448
  by_cases h4456 : b < 4464
  · exact chunk4456 b (by omega) h4456
  by_cases h4464 : b < 4472
  · exact chunk4464 b (by omega) h4464
  by_cases h4472 : b < 4480
  · exact chunk4472 b (by omega) h4472
  by_cases h4480 : b < 4488
  · exact chunk4480 b (by omega) h4480
  by_cases h4488 : b < 4496
  · exact chunk4488 b (by omega) h4488
  by_cases h4496 : b < 4504
  · exact chunk4496 b (by omega) h4496
  by_cases h4504 : b < 4512
  · exact chunk4504 b (by omega) h4504
  by_cases h4512 : b < 4520
  · exact chunk4512 b (by omega) h4512
  by_cases h4520 : b < 4528
  · exact chunk4520 b (by omega) h4520
  by_cases h4528 : b < 4536
  · exact chunk4528 b (by omega) h4528
  by_cases h4536 : b < 4544
  · exact chunk4536 b (by omega) h4536
  by_cases h4544 : b < 4552
  · exact chunk4544 b (by omega) h4544
  by_cases h4552 : b < 4560
  · exact chunk4552 b (by omega) h4552
  by_cases h4560 : b < 4568
  · exact chunk4560 b (by omega) h4560
  by_cases h4568 : b < 4576
  · exact chunk4568 b (by omega) h4568
  by_cases h4576 : b < 4584
  · exact chunk4576 b (by omega) h4576
  by_cases h4584 : b < 4592
  · exact chunk4584 b (by omega) h4584
  by_cases h4592 : b < 4600
  · exact chunk4592 b (by omega) h4592
  exact chunk4600 b (by omega) hi

end Erdos364.Sieve.Twelve
