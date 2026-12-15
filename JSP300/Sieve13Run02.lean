import JSP300.Sieve13Run01
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Lower
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private theorem chunk256 (i : ℕ) (hl : 256 ≤ i) (hh : i < 260) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk260 (i : ℕ) (hl : 260 ≤ i) (hh : i < 264) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk264 (i : ℕ) (hl : 264 ≤ i) (hh : i < 268) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk268 (i : ℕ) (hl : 268 ≤ i) (hh : i < 272) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk272 (i : ℕ) (hl : 272 ≤ i) (hh : i < 276) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk276 (i : ℕ) (hl : 276 ≤ i) (hh : i < 280) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk280 (i : ℕ) (hl : 280 ≤ i) (hh : i < 284) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk284 (i : ℕ) (hl : 284 ≤ i) (hh : i < 288) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk288 (i : ℕ) (hl : 288 ≤ i) (hh : i < 292) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk292 (i : ℕ) (hl : 292 ≤ i) (hh : i < 296) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk296 (i : ℕ) (hl : 296 ≤ i) (hh : i < 300) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk300 (i : ℕ) (hl : 300 ≤ i) (hh : i < 304) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk304 (i : ℕ) (hl : 304 ≤ i) (hh : i < 308) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk308 (i : ℕ) (hl : 308 ≤ i) (hh : i < 312) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk312 (i : ℕ) (hl : 312 ≤ i) (hh : i < 316) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk316 (i : ℕ) (hl : 316 ≤ i) (hh : i < 320) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk320 (i : ℕ) (hl : 320 ≤ i) (hh : i < 324) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk324 (i : ℕ) (hl : 324 ≤ i) (hh : i < 328) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk328 (i : ℕ) (hl : 328 ≤ i) (hh : i < 332) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk332 (i : ℕ) (hl : 332 ≤ i) (hh : i < 336) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk336 (i : ℕ) (hl : 336 ≤ i) (hh : i < 340) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk340 (i : ℕ) (hl : 340 ≤ i) (hh : i < 344) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk344 (i : ℕ) (hl : 344 ≤ i) (hh : i < 348) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk348 (i : ℕ) (hl : 348 ≤ i) (hh : i < 352) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk352 (i : ℕ) (hl : 352 ≤ i) (hh : i < 356) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk356 (i : ℕ) (hl : 356 ≤ i) (hh : i < 360) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk360 (i : ℕ) (hl : 360 ≤ i) (hh : i < 364) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk364 (i : ℕ) (hl : 364 ≤ i) (hh : i < 368) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk368 (i : ℕ) (hl : 368 ≤ i) (hh : i < 372) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk372 (i : ℕ) (hl : 372 ≤ i) (hh : i < 376) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk376 (i : ℕ) (hl : 376 ≤ i) (hh : i < 380) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk380 (i : ℕ) (hl : 380 ≤ i) (hh : i < 384) :
    grid i = true := by
  interval_cases i <;> decide +kernel

theorem runs2 (i : ℕ) (hl : 256 ≤ i) (hi : i < 384) : grid i = true := by
  by_cases h256 : i < 260
  · exact chunk256 i (by omega) h256
  by_cases h260 : i < 264
  · exact chunk260 i (by omega) h260
  by_cases h264 : i < 268
  · exact chunk264 i (by omega) h264
  by_cases h268 : i < 272
  · exact chunk268 i (by omega) h268
  by_cases h272 : i < 276
  · exact chunk272 i (by omega) h272
  by_cases h276 : i < 280
  · exact chunk276 i (by omega) h276
  by_cases h280 : i < 284
  · exact chunk280 i (by omega) h280
  by_cases h284 : i < 288
  · exact chunk284 i (by omega) h284
  by_cases h288 : i < 292
  · exact chunk288 i (by omega) h288
  by_cases h292 : i < 296
  · exact chunk292 i (by omega) h292
  by_cases h296 : i < 300
  · exact chunk296 i (by omega) h296
  by_cases h300 : i < 304
  · exact chunk300 i (by omega) h300
  by_cases h304 : i < 308
  · exact chunk304 i (by omega) h304
  by_cases h308 : i < 312
  · exact chunk308 i (by omega) h308
  by_cases h312 : i < 316
  · exact chunk312 i (by omega) h312
  by_cases h316 : i < 320
  · exact chunk316 i (by omega) h316
  by_cases h320 : i < 324
  · exact chunk320 i (by omega) h320
  by_cases h324 : i < 328
  · exact chunk324 i (by omega) h324
  by_cases h328 : i < 332
  · exact chunk328 i (by omega) h328
  by_cases h332 : i < 336
  · exact chunk332 i (by omega) h332
  by_cases h336 : i < 340
  · exact chunk336 i (by omega) h336
  by_cases h340 : i < 344
  · exact chunk340 i (by omega) h340
  by_cases h344 : i < 348
  · exact chunk344 i (by omega) h344
  by_cases h348 : i < 352
  · exact chunk348 i (by omega) h348
  by_cases h352 : i < 356
  · exact chunk352 i (by omega) h352
  by_cases h356 : i < 360
  · exact chunk356 i (by omega) h356
  by_cases h360 : i < 364
  · exact chunk360 i (by omega) h360
  by_cases h364 : i < 368
  · exact chunk364 i (by omega) h364
  by_cases h368 : i < 372
  · exact chunk368 i (by omega) h368
  by_cases h372 : i < 376
  · exact chunk372 i (by omega) h372
  by_cases h376 : i < 380
  · exact chunk376 i (by omega) h376
  exact chunk380 i (by omega) hi

end Erdos364.Sieve.Lower
