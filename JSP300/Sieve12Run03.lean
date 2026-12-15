import JSP300.Sieve12Run02
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Twelve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

private theorem chunk4864 (b : ℕ) (hl : 4864 ≤ b) (hh : b < 4872) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4872 (b : ℕ) (hl : 4872 ≤ b) (hh : b < 4880) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4880 (b : ℕ) (hl : 4880 ≤ b) (hh : b < 4888) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4888 (b : ℕ) (hl : 4888 ≤ b) (hh : b < 4896) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4896 (b : ℕ) (hl : 4896 ≤ b) (hh : b < 4904) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4904 (b : ℕ) (hl : 4904 ≤ b) (hh : b < 4912) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4912 (b : ℕ) (hl : 4912 ≤ b) (hh : b < 4920) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4920 (b : ℕ) (hl : 4920 ≤ b) (hh : b < 4928) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4928 (b : ℕ) (hl : 4928 ≤ b) (hh : b < 4936) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4936 (b : ℕ) (hl : 4936 ≤ b) (hh : b < 4944) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4944 (b : ℕ) (hl : 4944 ≤ b) (hh : b < 4952) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4952 (b : ℕ) (hl : 4952 ≤ b) (hh : b < 4960) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4960 (b : ℕ) (hl : 4960 ≤ b) (hh : b < 4968) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4968 (b : ℕ) (hl : 4968 ≤ b) (hh : b < 4976) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4976 (b : ℕ) (hl : 4976 ≤ b) (hh : b < 4984) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4984 (b : ℕ) (hl : 4984 ≤ b) (hh : b < 4992) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4992 (b : ℕ) (hl : 4992 ≤ b) (hh : b < 5000) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5000 (b : ℕ) (hl : 5000 ≤ b) (hh : b < 5008) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5008 (b : ℕ) (hl : 5008 ≤ b) (hh : b < 5016) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5016 (b : ℕ) (hl : 5016 ≤ b) (hh : b < 5024) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5024 (b : ℕ) (hl : 5024 ≤ b) (hh : b < 5032) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5032 (b : ℕ) (hl : 5032 ≤ b) (hh : b < 5040) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5040 (b : ℕ) (hl : 5040 ≤ b) (hh : b < 5048) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5048 (b : ℕ) (hl : 5048 ≤ b) (hh : b < 5056) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5056 (b : ℕ) (hl : 5056 ≤ b) (hh : b < 5064) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5064 (b : ℕ) (hl : 5064 ≤ b) (hh : b < 5072) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5072 (b : ℕ) (hl : 5072 ≤ b) (hh : b < 5080) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5080 (b : ℕ) (hl : 5080 ≤ b) (hh : b < 5088) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5088 (b : ℕ) (hl : 5088 ≤ b) (hh : b < 5096) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5096 (b : ℕ) (hl : 5096 ≤ b) (hh : b < 5104) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5104 (b : ℕ) (hl : 5104 ≤ b) (hh : b < 5112) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5112 (b : ℕ) (hl : 5112 ≤ b) (hh : b < 5120) :
    row b = true := by
  interval_cases b <;> decide +kernel

theorem runs3 (b : ℕ) (hl : 4864 ≤ b) (hi : b < 5120) : row b = true := by
  by_cases h4864 : b < 4872
  · exact chunk4864 b (by omega) h4864
  by_cases h4872 : b < 4880
  · exact chunk4872 b (by omega) h4872
  by_cases h4880 : b < 4888
  · exact chunk4880 b (by omega) h4880
  by_cases h4888 : b < 4896
  · exact chunk4888 b (by omega) h4888
  by_cases h4896 : b < 4904
  · exact chunk4896 b (by omega) h4896
  by_cases h4904 : b < 4912
  · exact chunk4904 b (by omega) h4904
  by_cases h4912 : b < 4920
  · exact chunk4912 b (by omega) h4912
  by_cases h4920 : b < 4928
  · exact chunk4920 b (by omega) h4920
  by_cases h4928 : b < 4936
  · exact chunk4928 b (by omega) h4928
  by_cases h4936 : b < 4944
  · exact chunk4936 b (by omega) h4936
  by_cases h4944 : b < 4952
  · exact chunk4944 b (by omega) h4944
  by_cases h4952 : b < 4960
  · exact chunk4952 b (by omega) h4952
  by_cases h4960 : b < 4968
  · exact chunk4960 b (by omega) h4960
  by_cases h4968 : b < 4976
  · exact chunk4968 b (by omega) h4968
  by_cases h4976 : b < 4984
  · exact chunk4976 b (by omega) h4976
  by_cases h4984 : b < 4992
  · exact chunk4984 b (by omega) h4984
  by_cases h4992 : b < 5000
  · exact chunk4992 b (by omega) h4992
  by_cases h5000 : b < 5008
  · exact chunk5000 b (by omega) h5000
  by_cases h5008 : b < 5016
  · exact chunk5008 b (by omega) h5008
  by_cases h5016 : b < 5024
  · exact chunk5016 b (by omega) h5016
  by_cases h5024 : b < 5032
  · exact chunk5024 b (by omega) h5024
  by_cases h5032 : b < 5040
  · exact chunk5032 b (by omega) h5032
  by_cases h5040 : b < 5048
  · exact chunk5040 b (by omega) h5040
  by_cases h5048 : b < 5056
  · exact chunk5048 b (by omega) h5048
  by_cases h5056 : b < 5064
  · exact chunk5056 b (by omega) h5056
  by_cases h5064 : b < 5072
  · exact chunk5064 b (by omega) h5064
  by_cases h5072 : b < 5080
  · exact chunk5072 b (by omega) h5072
  by_cases h5080 : b < 5088
  · exact chunk5080 b (by omega) h5080
  by_cases h5088 : b < 5096
  · exact chunk5088 b (by omega) h5088
  by_cases h5096 : b < 5104
  · exact chunk5096 b (by omega) h5096
  by_cases h5104 : b < 5112
  · exact chunk5104 b (by omega) h5104
  exact chunk5112 b (by omega) hi

end Erdos364.Sieve.Twelve
