import JSP300.Sieve12Run03
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Twelve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

private theorem chunk5120 (b : ℕ) (hl : 5120 ≤ b) (hh : b < 5128) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5128 (b : ℕ) (hl : 5128 ≤ b) (hh : b < 5136) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5136 (b : ℕ) (hl : 5136 ≤ b) (hh : b < 5144) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5144 (b : ℕ) (hl : 5144 ≤ b) (hh : b < 5152) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5152 (b : ℕ) (hl : 5152 ≤ b) (hh : b < 5160) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5160 (b : ℕ) (hl : 5160 ≤ b) (hh : b < 5168) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5168 (b : ℕ) (hl : 5168 ≤ b) (hh : b < 5176) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5176 (b : ℕ) (hl : 5176 ≤ b) (hh : b < 5184) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5184 (b : ℕ) (hl : 5184 ≤ b) (hh : b < 5192) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5192 (b : ℕ) (hl : 5192 ≤ b) (hh : b < 5200) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5200 (b : ℕ) (hl : 5200 ≤ b) (hh : b < 5208) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5208 (b : ℕ) (hl : 5208 ≤ b) (hh : b < 5216) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5216 (b : ℕ) (hl : 5216 ≤ b) (hh : b < 5224) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5224 (b : ℕ) (hl : 5224 ≤ b) (hh : b < 5232) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5232 (b : ℕ) (hl : 5232 ≤ b) (hh : b < 5240) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5240 (b : ℕ) (hl : 5240 ≤ b) (hh : b < 5248) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5248 (b : ℕ) (hl : 5248 ≤ b) (hh : b < 5256) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5256 (b : ℕ) (hl : 5256 ≤ b) (hh : b < 5264) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5264 (b : ℕ) (hl : 5264 ≤ b) (hh : b < 5272) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5272 (b : ℕ) (hl : 5272 ≤ b) (hh : b < 5280) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5280 (b : ℕ) (hl : 5280 ≤ b) (hh : b < 5288) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5288 (b : ℕ) (hl : 5288 ≤ b) (hh : b < 5296) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5296 (b : ℕ) (hl : 5296 ≤ b) (hh : b < 5304) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5304 (b : ℕ) (hl : 5304 ≤ b) (hh : b < 5312) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5312 (b : ℕ) (hl : 5312 ≤ b) (hh : b < 5320) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5320 (b : ℕ) (hl : 5320 ≤ b) (hh : b < 5328) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5328 (b : ℕ) (hl : 5328 ≤ b) (hh : b < 5336) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5336 (b : ℕ) (hl : 5336 ≤ b) (hh : b < 5344) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5344 (b : ℕ) (hl : 5344 ≤ b) (hh : b < 5352) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5352 (b : ℕ) (hl : 5352 ≤ b) (hh : b < 5360) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5360 (b : ℕ) (hl : 5360 ≤ b) (hh : b < 5368) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk5368 (b : ℕ) (hl : 5368 ≤ b) (hh : b < 5376) :
    row b = true := by
  interval_cases b <;> decide +kernel

theorem runs4 (b : ℕ) (hl : 5120 ≤ b) (hi : b < 5376) : row b = true := by
  by_cases h5120 : b < 5128
  · exact chunk5120 b (by omega) h5120
  by_cases h5128 : b < 5136
  · exact chunk5128 b (by omega) h5128
  by_cases h5136 : b < 5144
  · exact chunk5136 b (by omega) h5136
  by_cases h5144 : b < 5152
  · exact chunk5144 b (by omega) h5144
  by_cases h5152 : b < 5160
  · exact chunk5152 b (by omega) h5152
  by_cases h5160 : b < 5168
  · exact chunk5160 b (by omega) h5160
  by_cases h5168 : b < 5176
  · exact chunk5168 b (by omega) h5168
  by_cases h5176 : b < 5184
  · exact chunk5176 b (by omega) h5176
  by_cases h5184 : b < 5192
  · exact chunk5184 b (by omega) h5184
  by_cases h5192 : b < 5200
  · exact chunk5192 b (by omega) h5192
  by_cases h5200 : b < 5208
  · exact chunk5200 b (by omega) h5200
  by_cases h5208 : b < 5216
  · exact chunk5208 b (by omega) h5208
  by_cases h5216 : b < 5224
  · exact chunk5216 b (by omega) h5216
  by_cases h5224 : b < 5232
  · exact chunk5224 b (by omega) h5224
  by_cases h5232 : b < 5240
  · exact chunk5232 b (by omega) h5232
  by_cases h5240 : b < 5248
  · exact chunk5240 b (by omega) h5240
  by_cases h5248 : b < 5256
  · exact chunk5248 b (by omega) h5248
  by_cases h5256 : b < 5264
  · exact chunk5256 b (by omega) h5256
  by_cases h5264 : b < 5272
  · exact chunk5264 b (by omega) h5264
  by_cases h5272 : b < 5280
  · exact chunk5272 b (by omega) h5272
  by_cases h5280 : b < 5288
  · exact chunk5280 b (by omega) h5280
  by_cases h5288 : b < 5296
  · exact chunk5288 b (by omega) h5288
  by_cases h5296 : b < 5304
  · exact chunk5296 b (by omega) h5296
  by_cases h5304 : b < 5312
  · exact chunk5304 b (by omega) h5304
  by_cases h5312 : b < 5320
  · exact chunk5312 b (by omega) h5312
  by_cases h5320 : b < 5328
  · exact chunk5320 b (by omega) h5320
  by_cases h5328 : b < 5336
  · exact chunk5328 b (by omega) h5328
  by_cases h5336 : b < 5344
  · exact chunk5336 b (by omega) h5336
  by_cases h5344 : b < 5352
  · exact chunk5344 b (by omega) h5344
  by_cases h5352 : b < 5360
  · exact chunk5352 b (by omega) h5352
  by_cases h5360 : b < 5368
  · exact chunk5360 b (by omega) h5360
  exact chunk5368 b (by omega) hi

end Erdos364.Sieve.Twelve
