import JSP300.Sieve13Run06
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Lower
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private theorem chunk896 (i : ℕ) (hl : 896 ≤ i) (hh : i < 904) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk904 (i : ℕ) (hl : 904 ≤ i) (hh : i < 912) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk912 (i : ℕ) (hl : 912 ≤ i) (hh : i < 920) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk920 (i : ℕ) (hl : 920 ≤ i) (hh : i < 928) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk928 (i : ℕ) (hl : 928 ≤ i) (hh : i < 936) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk936 (i : ℕ) (hl : 936 ≤ i) (hh : i < 944) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk944 (i : ℕ) (hl : 944 ≤ i) (hh : i < 952) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk952 (i : ℕ) (hl : 952 ≤ i) (hh : i < 960) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk960 (i : ℕ) (hl : 960 ≤ i) (hh : i < 968) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk968 (i : ℕ) (hl : 968 ≤ i) (hh : i < 976) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk976 (i : ℕ) (hl : 976 ≤ i) (hh : i < 984) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk984 (i : ℕ) (hl : 984 ≤ i) (hh : i < 992) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk992 (i : ℕ) (hl : 992 ≤ i) (hh : i < 1000) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1000 (i : ℕ) (hl : 1000 ≤ i) (hh : i < 1008) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1008 (i : ℕ) (hl : 1008 ≤ i) (hh : i < 1016) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk1016 (i : ℕ) (hl : 1016 ≤ i) (hh : i < 1024) :
    grid i = true := by
  interval_cases i <;> decide +kernel

theorem runs7 (i : ℕ) (hl : 896 ≤ i) (hi : i < 1024) : grid i = true := by
  by_cases h896 : i < 904
  · exact chunk896 i (by omega) h896
  by_cases h904 : i < 912
  · exact chunk904 i (by omega) h904
  by_cases h912 : i < 920
  · exact chunk912 i (by omega) h912
  by_cases h920 : i < 928
  · exact chunk920 i (by omega) h920
  by_cases h928 : i < 936
  · exact chunk928 i (by omega) h928
  by_cases h936 : i < 944
  · exact chunk936 i (by omega) h936
  by_cases h944 : i < 952
  · exact chunk944 i (by omega) h944
  by_cases h952 : i < 960
  · exact chunk952 i (by omega) h952
  by_cases h960 : i < 968
  · exact chunk960 i (by omega) h960
  by_cases h968 : i < 976
  · exact chunk968 i (by omega) h968
  by_cases h976 : i < 984
  · exact chunk976 i (by omega) h976
  by_cases h984 : i < 992
  · exact chunk984 i (by omega) h984
  by_cases h992 : i < 1000
  · exact chunk992 i (by omega) h992
  by_cases h1000 : i < 1008
  · exact chunk1000 i (by omega) h1000
  by_cases h1008 : i < 1016
  · exact chunk1008 i (by omega) h1008
  exact chunk1016 i (by omega) hi

end Erdos364.Sieve.Lower
