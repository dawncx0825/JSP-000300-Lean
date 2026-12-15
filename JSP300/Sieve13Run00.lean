import JSP300.Sieve13Base
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Lower
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private theorem chunk0 (i : ℕ) (hl : 0 ≤ i) (hh : i < 4) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk4 (i : ℕ) (hl : 4 ≤ i) (hh : i < 8) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk8 (i : ℕ) (hl : 8 ≤ i) (hh : i < 12) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk12 (i : ℕ) (hl : 12 ≤ i) (hh : i < 16) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk16 (i : ℕ) (hl : 16 ≤ i) (hh : i < 20) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk20 (i : ℕ) (hl : 20 ≤ i) (hh : i < 24) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk24 (i : ℕ) (hl : 24 ≤ i) (hh : i < 28) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk28 (i : ℕ) (hl : 28 ≤ i) (hh : i < 32) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk32 (i : ℕ) (hl : 32 ≤ i) (hh : i < 36) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk36 (i : ℕ) (hl : 36 ≤ i) (hh : i < 40) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk40 (i : ℕ) (hl : 40 ≤ i) (hh : i < 44) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk44 (i : ℕ) (hl : 44 ≤ i) (hh : i < 48) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk48 (i : ℕ) (hl : 48 ≤ i) (hh : i < 52) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk52 (i : ℕ) (hl : 52 ≤ i) (hh : i < 56) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk56 (i : ℕ) (hl : 56 ≤ i) (hh : i < 60) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk60 (i : ℕ) (hl : 60 ≤ i) (hh : i < 64) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk64 (i : ℕ) (hl : 64 ≤ i) (hh : i < 68) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk68 (i : ℕ) (hl : 68 ≤ i) (hh : i < 72) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk72 (i : ℕ) (hl : 72 ≤ i) (hh : i < 76) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk76 (i : ℕ) (hl : 76 ≤ i) (hh : i < 80) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk80 (i : ℕ) (hl : 80 ≤ i) (hh : i < 84) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk84 (i : ℕ) (hl : 84 ≤ i) (hh : i < 88) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk88 (i : ℕ) (hl : 88 ≤ i) (hh : i < 92) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk92 (i : ℕ) (hl : 92 ≤ i) (hh : i < 96) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk96 (i : ℕ) (hl : 96 ≤ i) (hh : i < 100) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk100 (i : ℕ) (hl : 100 ≤ i) (hh : i < 104) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk104 (i : ℕ) (hl : 104 ≤ i) (hh : i < 108) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk108 (i : ℕ) (hl : 108 ≤ i) (hh : i < 112) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk112 (i : ℕ) (hl : 112 ≤ i) (hh : i < 116) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk116 (i : ℕ) (hl : 116 ≤ i) (hh : i < 120) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk120 (i : ℕ) (hl : 120 ≤ i) (hh : i < 124) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk124 (i : ℕ) (hl : 124 ≤ i) (hh : i < 128) :
    grid i = true := by
  interval_cases i <;> decide +kernel

theorem runs0 (i : ℕ) (hl : 0 ≤ i) (hi : i < 128) : grid i = true := by
  by_cases h0 : i < 4
  · exact chunk0 i (by omega) h0
  by_cases h4 : i < 8
  · exact chunk4 i (by omega) h4
  by_cases h8 : i < 12
  · exact chunk8 i (by omega) h8
  by_cases h12 : i < 16
  · exact chunk12 i (by omega) h12
  by_cases h16 : i < 20
  · exact chunk16 i (by omega) h16
  by_cases h20 : i < 24
  · exact chunk20 i (by omega) h20
  by_cases h24 : i < 28
  · exact chunk24 i (by omega) h24
  by_cases h28 : i < 32
  · exact chunk28 i (by omega) h28
  by_cases h32 : i < 36
  · exact chunk32 i (by omega) h32
  by_cases h36 : i < 40
  · exact chunk36 i (by omega) h36
  by_cases h40 : i < 44
  · exact chunk40 i (by omega) h40
  by_cases h44 : i < 48
  · exact chunk44 i (by omega) h44
  by_cases h48 : i < 52
  · exact chunk48 i (by omega) h48
  by_cases h52 : i < 56
  · exact chunk52 i (by omega) h52
  by_cases h56 : i < 60
  · exact chunk56 i (by omega) h56
  by_cases h60 : i < 64
  · exact chunk60 i (by omega) h60
  by_cases h64 : i < 68
  · exact chunk64 i (by omega) h64
  by_cases h68 : i < 72
  · exact chunk68 i (by omega) h68
  by_cases h72 : i < 76
  · exact chunk72 i (by omega) h72
  by_cases h76 : i < 80
  · exact chunk76 i (by omega) h76
  by_cases h80 : i < 84
  · exact chunk80 i (by omega) h80
  by_cases h84 : i < 88
  · exact chunk84 i (by omega) h84
  by_cases h88 : i < 92
  · exact chunk88 i (by omega) h88
  by_cases h92 : i < 96
  · exact chunk92 i (by omega) h92
  by_cases h96 : i < 100
  · exact chunk96 i (by omega) h96
  by_cases h100 : i < 104
  · exact chunk100 i (by omega) h100
  by_cases h104 : i < 108
  · exact chunk104 i (by omega) h104
  by_cases h108 : i < 112
  · exact chunk108 i (by omega) h108
  by_cases h112 : i < 116
  · exact chunk112 i (by omega) h112
  by_cases h116 : i < 120
  · exact chunk116 i (by omega) h116
  by_cases h120 : i < 124
  · exact chunk120 i (by omega) h120
  exact chunk124 i (by omega) hi

end Erdos364.Sieve.Lower
