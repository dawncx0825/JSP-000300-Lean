import JSP300.FractionTree
import JSP300.ThreeTail
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

namespace Erdos364.Fraction
open Long Three Zsqrtd

variable {b : ℕ}

def chart (b : ℕ) : Long.Norm := ⟨1,0,b⟩

/-- The two signs of the real coordinate of s. -/
def cubic (t : Vec b) (sign : ℤ) : Form :=
  let a := sign*(t.re^2-b*t.im^2)
  let m := -2*b*t.re*t.im
  .cube a m (-b*a) (-b*m)

lemma cubic_eval {t s : Vec b} {sign x : ℤ}
    (hs : sign^2 = 1) (hx : s.re = sign*x) :
    (cubic t sign).eval x s.im = (t^2*s^3).re := by
  simp only [cubic,Form.eval,pow_succ,pow_zero,one_mul,re_mul,im_mul,hx]
  linear_combination
    (-(t.re^2-b*t.im^2)*sign*x^3 + 6*b*t.re*t.im*x^2*s.im)*hs

def step (T H W l : ℕ) : Step b ℕ := fun c t w =>
  let M := Nat.nthRoot 3 (H/c^2)
  (sector T M W l (chart b) (cubic t 1) w).bind
    (sector T M W l (chart b) (cubic t (-1)))

theorem step_sound {T H W l : ℕ} {g : Gate b} (hb : b ≤ T) :
    StepSound T H g (step T H W l) := by
  intro c d t s w z hc hd he _ _ hy _ hp _ hn hf _ _ ok
  obtain ⟨v,hpos,hneg⟩ := Option.bind_eq_some_iff.mp ok
  have hu : d ≤ Nat.nthRoot 3 (H/c^2) := by
    rw [Nat.le_nthRoot_iff (by decide),Nat.le_div_iff_mul_le (by positivity),Nat.mul_comm]
    exact he
  have hq : (chart b).eval s.re.natAbs s.im.natAbs = d := by
    rw [Zsqrtd.norm_def] at hn
    apply Nat.cast_injective (R:=ℤ)
    simp only [chart,Long.Norm.eval,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_zero,
      Nat.cast_pow,Int.natCast_natAbs,sq_abs]
    linear_combination hn
  have hx : 0 < s.re.natAbs := by
    by_contra! hh
    have h0 : s.re.natAbs = 0 := by omega
    rw [h0,Nat.coprime_zero_left] at hp
    simp [h0,hp,chart,Long.Norm.eval] at hq
    omega
  have hy' : 0 < s.im.natAbs := by omega
  rw [← hq] at hd hu
  have hh (sign : ℤ) (hs : sign^2 = 1) (hr : s.re = sign*(s.re.natAbs:ℤ)) :
      ((cubic t sign).eval s.re.natAbs s.im.natAbs).natAbs = 1 := by
    rw [Int.natCast_natAbs s.im,abs_of_pos hy,cubic_eval hs hr]
    exact_mod_cast (show (((t^2*s^3).re.natAbs:ℕ):ℤ) = 1 by rw [Int.natCast_natAbs,hf])
  rcases le_total 0 s.re with hr|hr
  · exact sector_sound hx hy' hp hd hu
      (hh 1 (by decide) (by rw [Int.natCast_natAbs,abs_of_nonneg hr,one_mul])) hpos
  exact sector_sound hx hy' hp hd hu
    (hh (-1) (by decide) (by rw [Int.natCast_natAbs,abs_of_nonpos hr]; ring)) hneg

end Erdos364.Fraction

#print axioms Erdos364.Fraction.step_sound
