import JSP300.Sieve14Base
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Mid
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem chunk0 (i : ℕ) (hl : 0 ≤ i) (hh : i < 12) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk12 (i : ℕ) (hl : 12 ≤ i) (hh : i < 24) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk24 (i : ℕ) (hl : 24 ≤ i) (hh : i < 36) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk36 (i : ℕ) (hl : 36 ≤ i) (hh : i < 48) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk48 (i : ℕ) (hl : 48 ≤ i) (hh : i < 60) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk60 (i : ℕ) (hl : 60 ≤ i) (hh : i < 72) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk72 (i : ℕ) (hl : 72 ≤ i) (hh : i < 84) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk84 (i : ℕ) (hl : 84 ≤ i) (hh : i < 96) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk96 (i : ℕ) (hl : 96 ≤ i) (hh : i < 108) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk108 (i : ℕ) (hl : 108 ≤ i) (hh : i < 120) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk120 (i : ℕ) (hl : 120 ≤ i) (hh : i < 132) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk132 (i : ℕ) (hl : 132 ≤ i) (hh : i < 144) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk144 (i : ℕ) (hl : 144 ≤ i) (hh : i < 156) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk156 (i : ℕ) (hl : 156 ≤ i) (hh : i < 168) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk168 (i : ℕ) (hl : 168 ≤ i) (hh : i < 180) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk180 (i : ℕ) (hl : 180 ≤ i) (hh : i < 192) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk192 (i : ℕ) (hl : 192 ≤ i) (hh : i < 204) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk204 (i : ℕ) (hl : 204 ≤ i) (hh : i < 216) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk216 (i : ℕ) (hl : 216 ≤ i) (hh : i < 228) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk228 (i : ℕ) (hl : 228 ≤ i) (hh : i < 240) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk240 (i : ℕ) (hl : 240 ≤ i) (hh : i < 252) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk252 (i : ℕ) (hl : 252 ≤ i) (hh : i < 264) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk264 (i : ℕ) (hl : 264 ≤ i) (hh : i < 276) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk276 (i : ℕ) (hl : 276 ≤ i) (hh : i < 288) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk288 (i : ℕ) (hl : 288 ≤ i) (hh : i < 300) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk300 (i : ℕ) (hl : 300 ≤ i) (hh : i < 312) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk312 (i : ℕ) (hl : 312 ≤ i) (hh : i < 324) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk324 (i : ℕ) (hl : 324 ≤ i) (hh : i < 336) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk336 (i : ℕ) (hl : 336 ≤ i) (hh : i < 348) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk348 (i : ℕ) (hl : 348 ≤ i) (hh : i < 360) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk360 (i : ℕ) (hl : 360 ≤ i) (hh : i < 365) :
    Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  interval_cases i <;> decide +kernel

theorem runs0 (i : ℕ) (hi : i < 365) : Low.grid ⟨16384,17496,1944,2916,864,81⟩ i = true := by
  by_cases h0 : i < 12
  · exact chunk0 i (by omega) h0
  by_cases h12 : i < 24
  · exact chunk12 i (by omega) h12
  by_cases h24 : i < 36
  · exact chunk24 i (by omega) h24
  by_cases h36 : i < 48
  · exact chunk36 i (by omega) h36
  by_cases h48 : i < 60
  · exact chunk48 i (by omega) h48
  by_cases h60 : i < 72
  · exact chunk60 i (by omega) h60
  by_cases h72 : i < 84
  · exact chunk72 i (by omega) h72
  by_cases h84 : i < 96
  · exact chunk84 i (by omega) h84
  by_cases h96 : i < 108
  · exact chunk96 i (by omega) h96
  by_cases h108 : i < 120
  · exact chunk108 i (by omega) h108
  by_cases h120 : i < 132
  · exact chunk120 i (by omega) h120
  by_cases h132 : i < 144
  · exact chunk132 i (by omega) h132
  by_cases h144 : i < 156
  · exact chunk144 i (by omega) h144
  by_cases h156 : i < 168
  · exact chunk156 i (by omega) h156
  by_cases h168 : i < 180
  · exact chunk168 i (by omega) h168
  by_cases h180 : i < 192
  · exact chunk180 i (by omega) h180
  by_cases h192 : i < 204
  · exact chunk192 i (by omega) h192
  by_cases h204 : i < 216
  · exact chunk204 i (by omega) h204
  by_cases h216 : i < 228
  · exact chunk216 i (by omega) h216
  by_cases h228 : i < 240
  · exact chunk228 i (by omega) h228
  by_cases h240 : i < 252
  · exact chunk240 i (by omega) h240
  by_cases h252 : i < 264
  · exact chunk252 i (by omega) h252
  by_cases h264 : i < 276
  · exact chunk264 i (by omega) h264
  by_cases h276 : i < 288
  · exact chunk276 i (by omega) h276
  by_cases h288 : i < 300
  · exact chunk288 i (by omega) h288
  by_cases h300 : i < 312
  · exact chunk300 i (by omega) h300
  by_cases h312 : i < 324
  · exact chunk312 i (by omega) h312
  by_cases h324 : i < 336
  · exact chunk324 i (by omega) h324
  by_cases h336 : i < 348
  · exact chunk336 i (by omega) h336
  by_cases h348 : i < 360
  · exact chunk348 i (by omega) h348
  exact chunk360 i (by omega) hi

end Erdos364.Sieve.Mid
