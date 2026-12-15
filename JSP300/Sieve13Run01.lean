import JSP300.Sieve13Run00
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve.Lower
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private theorem chunk128 (i : ℕ) (hl : 128 ≤ i) (hh : i < 132) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk132 (i : ℕ) (hl : 132 ≤ i) (hh : i < 136) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk136 (i : ℕ) (hl : 136 ≤ i) (hh : i < 140) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk140 (i : ℕ) (hl : 140 ≤ i) (hh : i < 144) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk144 (i : ℕ) (hl : 144 ≤ i) (hh : i < 148) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk148 (i : ℕ) (hl : 148 ≤ i) (hh : i < 152) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk152 (i : ℕ) (hl : 152 ≤ i) (hh : i < 156) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk156 (i : ℕ) (hl : 156 ≤ i) (hh : i < 160) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk160 (i : ℕ) (hl : 160 ≤ i) (hh : i < 164) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk164 (i : ℕ) (hl : 164 ≤ i) (hh : i < 168) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk168 (i : ℕ) (hl : 168 ≤ i) (hh : i < 172) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk172 (i : ℕ) (hl : 172 ≤ i) (hh : i < 176) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk176 (i : ℕ) (hl : 176 ≤ i) (hh : i < 180) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk180 (i : ℕ) (hl : 180 ≤ i) (hh : i < 184) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk184 (i : ℕ) (hl : 184 ≤ i) (hh : i < 188) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk188 (i : ℕ) (hl : 188 ≤ i) (hh : i < 192) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk192 (i : ℕ) (hl : 192 ≤ i) (hh : i < 196) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk196 (i : ℕ) (hl : 196 ≤ i) (hh : i < 200) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk200 (i : ℕ) (hl : 200 ≤ i) (hh : i < 204) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk204 (i : ℕ) (hl : 204 ≤ i) (hh : i < 208) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk208 (i : ℕ) (hl : 208 ≤ i) (hh : i < 212) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk212 (i : ℕ) (hl : 212 ≤ i) (hh : i < 216) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk216 (i : ℕ) (hl : 216 ≤ i) (hh : i < 220) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk220 (i : ℕ) (hl : 220 ≤ i) (hh : i < 224) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk224 (i : ℕ) (hl : 224 ≤ i) (hh : i < 228) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk228 (i : ℕ) (hl : 228 ≤ i) (hh : i < 232) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk232 (i : ℕ) (hl : 232 ≤ i) (hh : i < 236) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk236 (i : ℕ) (hl : 236 ≤ i) (hh : i < 240) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk240 (i : ℕ) (hl : 240 ≤ i) (hh : i < 244) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk244 (i : ℕ) (hl : 244 ≤ i) (hh : i < 248) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk248 (i : ℕ) (hl : 248 ≤ i) (hh : i < 252) :
    grid i = true := by
  interval_cases i <;> decide +kernel

private theorem chunk252 (i : ℕ) (hl : 252 ≤ i) (hh : i < 256) :
    grid i = true := by
  interval_cases i <;> decide +kernel

theorem runs1 (i : ℕ) (hl : 128 ≤ i) (hi : i < 256) : grid i = true := by
  by_cases h128 : i < 132
  · exact chunk128 i (by omega) h128
  by_cases h132 : i < 136
  · exact chunk132 i (by omega) h132
  by_cases h136 : i < 140
  · exact chunk136 i (by omega) h136
  by_cases h140 : i < 144
  · exact chunk140 i (by omega) h140
  by_cases h144 : i < 148
  · exact chunk144 i (by omega) h144
  by_cases h148 : i < 152
  · exact chunk148 i (by omega) h148
  by_cases h152 : i < 156
  · exact chunk152 i (by omega) h152
  by_cases h156 : i < 160
  · exact chunk156 i (by omega) h156
  by_cases h160 : i < 164
  · exact chunk160 i (by omega) h160
  by_cases h164 : i < 168
  · exact chunk164 i (by omega) h164
  by_cases h168 : i < 172
  · exact chunk168 i (by omega) h168
  by_cases h172 : i < 176
  · exact chunk172 i (by omega) h172
  by_cases h176 : i < 180
  · exact chunk176 i (by omega) h176
  by_cases h180 : i < 184
  · exact chunk180 i (by omega) h180
  by_cases h184 : i < 188
  · exact chunk184 i (by omega) h184
  by_cases h188 : i < 192
  · exact chunk188 i (by omega) h188
  by_cases h192 : i < 196
  · exact chunk192 i (by omega) h192
  by_cases h196 : i < 200
  · exact chunk196 i (by omega) h196
  by_cases h200 : i < 204
  · exact chunk200 i (by omega) h200
  by_cases h204 : i < 208
  · exact chunk204 i (by omega) h204
  by_cases h208 : i < 212
  · exact chunk208 i (by omega) h208
  by_cases h212 : i < 216
  · exact chunk212 i (by omega) h212
  by_cases h216 : i < 220
  · exact chunk216 i (by omega) h216
  by_cases h220 : i < 224
  · exact chunk220 i (by omega) h220
  by_cases h224 : i < 228
  · exact chunk224 i (by omega) h224
  by_cases h228 : i < 232
  · exact chunk228 i (by omega) h228
  by_cases h232 : i < 236
  · exact chunk232 i (by omega) h232
  by_cases h236 : i < 240
  · exact chunk236 i (by omega) h236
  by_cases h240 : i < 244
  · exact chunk240 i (by omega) h240
  by_cases h244 : i < 248
  · exact chunk244 i (by omega) h244
  by_cases h248 : i < 252
  · exact chunk248 i (by omega) h248
  exact chunk252 i (by omega) hi

end Erdos364.Sieve.Lower
