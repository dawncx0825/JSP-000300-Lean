import JSP300.Sieve13Run02
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Lower
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private theorem chunk384 (i : ℕ) (hl : 384 ≤ i) (hh : i < 388) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk388 (i : ℕ) (hl : 388 ≤ i) (hh : i < 392) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk392 (i : ℕ) (hl : 392 ≤ i) (hh : i < 396) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk396 (i : ℕ) (hl : 396 ≤ i) (hh : i < 400) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk400 (i : ℕ) (hl : 400 ≤ i) (hh : i < 404) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk404 (i : ℕ) (hl : 404 ≤ i) (hh : i < 408) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk408 (i : ℕ) (hl : 408 ≤ i) (hh : i < 412) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk412 (i : ℕ) (hl : 412 ≤ i) (hh : i < 416) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk416 (i : ℕ) (hl : 416 ≤ i) (hh : i < 420) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk420 (i : ℕ) (hl : 420 ≤ i) (hh : i < 424) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk424 (i : ℕ) (hl : 424 ≤ i) (hh : i < 428) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk428 (i : ℕ) (hl : 428 ≤ i) (hh : i < 432) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk432 (i : ℕ) (hl : 432 ≤ i) (hh : i < 436) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk436 (i : ℕ) (hl : 436 ≤ i) (hh : i < 440) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk440 (i : ℕ) (hl : 440 ≤ i) (hh : i < 444) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk444 (i : ℕ) (hl : 444 ≤ i) (hh : i < 448) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk448 (i : ℕ) (hl : 448 ≤ i) (hh : i < 452) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk452 (i : ℕ) (hl : 452 ≤ i) (hh : i < 456) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk456 (i : ℕ) (hl : 456 ≤ i) (hh : i < 460) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk460 (i : ℕ) (hl : 460 ≤ i) (hh : i < 464) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk464 (i : ℕ) (hl : 464 ≤ i) (hh : i < 468) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk468 (i : ℕ) (hl : 468 ≤ i) (hh : i < 472) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk472 (i : ℕ) (hl : 472 ≤ i) (hh : i < 476) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk476 (i : ℕ) (hl : 476 ≤ i) (hh : i < 480) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk480 (i : ℕ) (hl : 480 ≤ i) (hh : i < 484) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk484 (i : ℕ) (hl : 484 ≤ i) (hh : i < 488) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk488 (i : ℕ) (hl : 488 ≤ i) (hh : i < 492) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk492 (i : ℕ) (hl : 492 ≤ i) (hh : i < 496) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk496 (i : ℕ) (hl : 496 ≤ i) (hh : i < 500) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk500 (i : ℕ) (hl : 500 ≤ i) (hh : i < 504) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk504 (i : ℕ) (hl : 504 ≤ i) (hh : i < 508) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk508 (i : ℕ) (hl : 508 ≤ i) (hh : i < 512) :
    grid i = true := by
  interval_cases i <;> decide +kernel

theorem runs3 (i : ℕ) (hl : 384 ≤ i) (hi : i < 512) : grid i = true := by
  by_cases h384 : i < 388
  · exact chunk384 i (by omega) h384
  by_cases h388 : i < 392
  · exact chunk388 i (by omega) h388
  by_cases h392 : i < 396
  · exact chunk392 i (by omega) h392
  by_cases h396 : i < 400
  · exact chunk396 i (by omega) h396
  by_cases h400 : i < 404
  · exact chunk400 i (by omega) h400
  by_cases h404 : i < 408
  · exact chunk404 i (by omega) h404
  by_cases h408 : i < 412
  · exact chunk408 i (by omega) h408
  by_cases h412 : i < 416
  · exact chunk412 i (by omega) h412
  by_cases h416 : i < 420
  · exact chunk416 i (by omega) h416
  by_cases h420 : i < 424
  · exact chunk420 i (by omega) h420
  by_cases h424 : i < 428
  · exact chunk424 i (by omega) h424
  by_cases h428 : i < 432
  · exact chunk428 i (by omega) h428
  by_cases h432 : i < 436
  · exact chunk432 i (by omega) h432
  by_cases h436 : i < 440
  · exact chunk436 i (by omega) h436
  by_cases h440 : i < 444
  · exact chunk440 i (by omega) h440
  by_cases h444 : i < 448
  · exact chunk444 i (by omega) h444
  by_cases h448 : i < 452
  · exact chunk448 i (by omega) h448
  by_cases h452 : i < 456
  · exact chunk452 i (by omega) h452
  by_cases h456 : i < 460
  · exact chunk456 i (by omega) h456
  by_cases h460 : i < 464
  · exact chunk460 i (by omega) h460
  by_cases h464 : i < 468
  · exact chunk464 i (by omega) h464
  by_cases h468 : i < 472
  · exact chunk468 i (by omega) h468
  by_cases h472 : i < 476
  · exact chunk472 i (by omega) h472
  by_cases h476 : i < 480
  · exact chunk476 i (by omega) h476
  by_cases h480 : i < 484
  · exact chunk480 i (by omega) h480
  by_cases h484 : i < 488
  · exact chunk484 i (by omega) h484
  by_cases h488 : i < 492
  · exact chunk488 i (by omega) h488
  by_cases h492 : i < 496
  · exact chunk492 i (by omega) h492
  by_cases h496 : i < 500
  · exact chunk496 i (by omega) h496
  by_cases h500 : i < 504
  · exact chunk500 i (by omega) h500
  by_cases h504 : i < 508
  · exact chunk504 i (by omega) h504
  exact chunk508 i (by omega) hi

end Erdos364.Sieve.Lower
