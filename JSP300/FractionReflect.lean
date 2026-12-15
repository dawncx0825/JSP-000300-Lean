import JSP300.FractionMask

namespace Erdos364.Fraction.Plan
open Long Zsqrtd Erdos364.Lattice

variable {D : ℤ} (P : Plan D) {x y : Zsqrtd D}

private theorem nonneg {j k : ℕ} (hj : 0 < j) (hx : 0 < x.im) (hy : 0 ≤ y.im)
    (h : 0 ≤ (lin x y j k).re * (lin x y j k).im) :
    0 ≤ (j:ℤ)*x.re + (k:ℤ)*y.re := by
  simp only [lin,re_add,im_add,re_mul,im_mul,intCast_val,zero_mul,mul_zero,add_zero] at h
  exact nonneg_of_mul_nonneg_left h (by positivity)

theorem last_cone (hf : P.mirror = true)
    (g : gramOK P.a 3 x y = true) (ha : 0 < (Long.chart P.a 3 x y).a)
    (hc : 0 < (Long.chart P.a 3 x y).c)
    (hx : 0 < x.im) (hy : 0 ≤ y.im) (h1 : x.re ≤ 0) (h2 : y.re < 0)
    (hz : x.re < 0 ∨ P.accept (Long.chart P.a 3 x y).a = false) :
    P.Cone x y := by
  let pick : Pick := fun _ k => (k == 0 && x.re == 0)
  refine ⟨g,ha,hc,pick,?_,?_⟩
  · intro g' s C j k _ _ _ _ _ _ hj hdir _
    have h := nonneg hj hx hy (hdir hf)
    have hj' : 0 < (j:ℤ) := by exact_mod_cast hj
    have hk : k = 0 := by
      by_contra! hk
      have hn := mul_neg_of_pos_of_neg (by exact_mod_cast Nat.pos_of_ne_zero hk : 0 < (k:ℤ)) h2
      linarith only [h,hn,mul_nonpos_of_nonneg_of_nonpos hj'.le h1]
    have hx0 : x.re = 0 := by
      by_contra! hx0
      rw [hk,Nat.cast_zero,zero_mul,add_zero] at h
      exact (mul_neg_of_pos_of_neg hj' (lt_of_le_of_ne h1 hx0)).not_ge h
    simp [pick,hk,hx0]
  · intro j k _ _ _
    refine ⟨0,0,?_⟩
    by_cases he : pick j k = true
    · simp only [pick,Bool.and_eq_true,beq_iff_eq] at he
      obtain ⟨rfl,hx0⟩ := he
      rcases hz with h|h
      · omega
      by_cases h1 : j = 1
      · subst j
        simp [cell,Long.Norm.eval,h]
      · simp [cell,h1]
    · simp [cell,show pick j k = false by simpa using he]

end Erdos364.Fraction.Plan
#print axioms Erdos364.Fraction.Plan.last_cone
