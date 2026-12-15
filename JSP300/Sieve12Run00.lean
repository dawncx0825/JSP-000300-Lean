import JSP300.Sieve12Base
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Twelve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

private theorem chunk4096 (b : ℕ) (hl : 4096 ≤ b) (hh : b < 4104) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4104 (b : ℕ) (hl : 4104 ≤ b) (hh : b < 4112) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4112 (b : ℕ) (hl : 4112 ≤ b) (hh : b < 4120) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4120 (b : ℕ) (hl : 4120 ≤ b) (hh : b < 4128) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4128 (b : ℕ) (hl : 4128 ≤ b) (hh : b < 4136) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4136 (b : ℕ) (hl : 4136 ≤ b) (hh : b < 4144) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4144 (b : ℕ) (hl : 4144 ≤ b) (hh : b < 4152) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4152 (b : ℕ) (hl : 4152 ≤ b) (hh : b < 4160) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4160 (b : ℕ) (hl : 4160 ≤ b) (hh : b < 4168) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4168 (b : ℕ) (hl : 4168 ≤ b) (hh : b < 4176) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4176 (b : ℕ) (hl : 4176 ≤ b) (hh : b < 4184) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4184 (b : ℕ) (hl : 4184 ≤ b) (hh : b < 4192) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4192 (b : ℕ) (hl : 4192 ≤ b) (hh : b < 4200) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4200 (b : ℕ) (hl : 4200 ≤ b) (hh : b < 4208) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4208 (b : ℕ) (hl : 4208 ≤ b) (hh : b < 4216) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4216 (b : ℕ) (hl : 4216 ≤ b) (hh : b < 4224) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4224 (b : ℕ) (hl : 4224 ≤ b) (hh : b < 4232) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4232 (b : ℕ) (hl : 4232 ≤ b) (hh : b < 4240) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4240 (b : ℕ) (hl : 4240 ≤ b) (hh : b < 4248) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4248 (b : ℕ) (hl : 4248 ≤ b) (hh : b < 4256) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4256 (b : ℕ) (hl : 4256 ≤ b) (hh : b < 4264) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4264 (b : ℕ) (hl : 4264 ≤ b) (hh : b < 4272) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4272 (b : ℕ) (hl : 4272 ≤ b) (hh : b < 4280) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4280 (b : ℕ) (hl : 4280 ≤ b) (hh : b < 4288) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4288 (b : ℕ) (hl : 4288 ≤ b) (hh : b < 4296) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4296 (b : ℕ) (hl : 4296 ≤ b) (hh : b < 4304) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4304 (b : ℕ) (hl : 4304 ≤ b) (hh : b < 4312) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4312 (b : ℕ) (hl : 4312 ≤ b) (hh : b < 4320) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4320 (b : ℕ) (hl : 4320 ≤ b) (hh : b < 4328) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4328 (b : ℕ) (hl : 4328 ≤ b) (hh : b < 4336) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4336 (b : ℕ) (hl : 4336 ≤ b) (hh : b < 4344) :
    row b = true := by
  interval_cases b <;> decide +kernel

private theorem chunk4344 (b : ℕ) (hl : 4344 ≤ b) (hh : b < 4352) :
    row b = true := by
  interval_cases b <;> decide +kernel

theorem runs0 (b : ℕ) (hl : 4096 ≤ b) (hi : b < 4352) : row b = true := by
  by_cases h4096 : b < 4104
  · exact chunk4096 b (by omega) h4096
  by_cases h4104 : b < 4112
  · exact chunk4104 b (by omega) h4104
  by_cases h4112 : b < 4120
  · exact chunk4112 b (by omega) h4112
  by_cases h4120 : b < 4128
  · exact chunk4120 b (by omega) h4120
  by_cases h4128 : b < 4136
  · exact chunk4128 b (by omega) h4128
  by_cases h4136 : b < 4144
  · exact chunk4136 b (by omega) h4136
  by_cases h4144 : b < 4152
  · exact chunk4144 b (by omega) h4144
  by_cases h4152 : b < 4160
  · exact chunk4152 b (by omega) h4152
  by_cases h4160 : b < 4168
  · exact chunk4160 b (by omega) h4160
  by_cases h4168 : b < 4176
  · exact chunk4168 b (by omega) h4168
  by_cases h4176 : b < 4184
  · exact chunk4176 b (by omega) h4176
  by_cases h4184 : b < 4192
  · exact chunk4184 b (by omega) h4184
  by_cases h4192 : b < 4200
  · exact chunk4192 b (by omega) h4192
  by_cases h4200 : b < 4208
  · exact chunk4200 b (by omega) h4200
  by_cases h4208 : b < 4216
  · exact chunk4208 b (by omega) h4208
  by_cases h4216 : b < 4224
  · exact chunk4216 b (by omega) h4216
  by_cases h4224 : b < 4232
  · exact chunk4224 b (by omega) h4224
  by_cases h4232 : b < 4240
  · exact chunk4232 b (by omega) h4232
  by_cases h4240 : b < 4248
  · exact chunk4240 b (by omega) h4240
  by_cases h4248 : b < 4256
  · exact chunk4248 b (by omega) h4248
  by_cases h4256 : b < 4264
  · exact chunk4256 b (by omega) h4256
  by_cases h4264 : b < 4272
  · exact chunk4264 b (by omega) h4264
  by_cases h4272 : b < 4280
  · exact chunk4272 b (by omega) h4272
  by_cases h4280 : b < 4288
  · exact chunk4280 b (by omega) h4280
  by_cases h4288 : b < 4296
  · exact chunk4288 b (by omega) h4288
  by_cases h4296 : b < 4304
  · exact chunk4296 b (by omega) h4296
  by_cases h4304 : b < 4312
  · exact chunk4304 b (by omega) h4304
  by_cases h4312 : b < 4320
  · exact chunk4312 b (by omega) h4312
  by_cases h4320 : b < 4328
  · exact chunk4320 b (by omega) h4320
  by_cases h4328 : b < 4336
  · exact chunk4328 b (by omega) h4328
  by_cases h4336 : b < 4344
  · exact chunk4336 b (by omega) h4336
  exact chunk4344 b (by omega) hi

end Erdos364.Sieve.Twelve
