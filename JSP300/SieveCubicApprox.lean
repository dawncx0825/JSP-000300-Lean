import JSP300.SieveApprox

namespace Erdos364.Sieve.CubicApprox

/-- The last coefficient is −D, so A and D can both be positive. -/
def form (A B C D x y : ℤ) : ℤ :=
  A*x^3 + 3*B*x^2*y + 3*C*x*y^2 - D*y^3

def gate (A B C D X Y N r s : ℤ) : Bool :=
  let e := |form A B C D r s|
  let p := A*r^2 + 3*B*r*s
  decide (0 < A ∧ 0 ≤ B ∧ 0 < D ∧ 0 < r ∧ 0 < s ∧ e ≠ 1 ∧
    (r ≤ D ∧ e*Y ≤ p ∨ s ≤ A ∧ e*X*Y < p*X + D*s^2*Y ∨
      r*s^2 < min (A*r*s) (D*s^2)*N ∧ e*Y ≤ p ∨
      0 < B ∧ 0 < C ∧ (D*Y < 3*C ∨ D*Y*e ≤ 3*C*(D-r)*s^2)))

private theorem plus {e p q x y X Y : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hX : x ≤ X) (hY : y ≤ Y)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (h : e*X*Y < p*X+q*Y) :
    e*x*y < p*x+q*y := by
  have hxx := lt_of_lt_of_le hx hX
  have hyy := lt_of_lt_of_le hy hY
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ X*Y by positivity)
  have ha := mul_lt_mul_of_pos_right h (show 0 < x*y by positivity)
  have hb := mul_le_mul_of_nonneg_left hY (show 0 ≤ p*X*x by positivity)
  have hc := mul_le_mul_of_nonneg_left hX (show 0 ≤ q*Y*y by positivity)
  linarith only [ha,hb,hc]

private theorem edge {A B C D r s x y Y : ℤ} (ha : 0 < A) (hd : 0 < D)
    (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) (hY : y ≤ Y)
    (he : |form A B C D x y| = 1)
    (h : 0 < B ∧ 0 < C ∧
      (D*Y < 3*C ∨ D*Y*|form A B C D r s| ≤ 3*C*(D-r)*s^2)) :
    r*s^2+|form A B C D r s| * x*y^2 ≤ D*y^2*s^2 := by
  obtain ⟨hb,hc,h⟩ := h
  have hxy : 3*C*x < D*y := by
    by_contra! hbad
    have hh := mul_le_mul_of_nonneg_right hbad (sq_nonneg y)
    have hp : 1 ≤ A*x^3 := show 0 < A*x^3 by positivity
    have hq : 0 < 3*B*x^2*y := by positivity
    have hm : form A B C D x y ≤ 1 := (le_abs_self _).trans he.le
    unfold form at hm
    linarith only [hh,hp,hq,hm]
  have hbd := hxy.trans_le (mul_le_mul_of_nonneg_left hY hd.le)
  rcases h with h|h
  · exact ((hbd.trans h).not_ge (le_mul_of_one_le_right (show 0 ≤ 3*C by positivity) (show 1 ≤ x by omega))).elim
  · have ha' := (mul_le_mul_of_nonneg_right hbd.le (abs_nonneg _)).trans h
    have hh : |form A B C D r s| * x ≤ (D-r)*s^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < 3*C by positivity)
      linarith only [ha']
    have hu := mul_le_mul_of_nonneg_right hh (sq_nonneg y)
    have hv := le_mul_of_one_le_right (show 0 ≤ r*s^2 by positivity)
      (show 1 ≤ y^2 by nlinarith)
    linarith only [hu,hv]

/-- The sign of C is unrestricted. One fraction controls all solutions inside a box. -/
theorem determinant {A B C D X Y N r s x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hX : x ≤ X) (hY : y ≤ Y) (hN : N ≤ x^2+y^2) (he : |form A B C D x y| = 1)
    (ok : gate A B C D X Y N r s = true) : x*s=r*y := by
  simp only [gate,decide_eq_true_eq] at ok
  obtain ⟨ha,hb,hd,hr,hs,_,h⟩ := ok
  let p := A*r^2+3*B*r*s
  let e := |form A B C D r s|
  let q := A*x^2*r*s + p*x*y + D*y^2*s^2
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hh : r*s^2+e*x*y^2 < q := by
    unfold q
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | h
    · have h3 : e*y ≤ p := (mul_le_mul_of_nonneg_left hY (abs_nonneg _)).trans h2
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ x*y by positivity)
      have h5 := mul_le_mul_of_nonneg_right (h1.trans
        (le_mul_of_one_le_right hd.le (show 1 ≤ y^2 by nlinarith))) (sq_nonneg s)
      have h6 : 0 < A*x^2*r*s := by positivity
      linarith only [h4,h5,h6]
    · have h3 := plus (e:=e) hx hy hX hY hp (show 0 ≤ D*s^2 by positivity) h2
      have h4 := mul_lt_mul_of_pos_right h3 hy
      have h5 := mul_le_mul_of_nonneg_right (h1.trans
        (le_mul_of_one_le_right ha.le (show 1 ≤ x^2 by nlinarith)))
        (show 0 ≤ r*s by positivity)
      linarith only [h4,h5]
    · have h3 : e*y ≤ p := (mul_le_mul_of_nonneg_left hY (abs_nonneg _)).trans h2
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ x*y by positivity)
      have h5 := mul_le_mul_of_nonneg_left hN (show 0 ≤ min (A*r*s) (D*s^2) by
        exact le_min (by positivity) (by positivity))
      have h6 := mul_le_mul_of_nonneg_right (min_le_left (A*r*s) (D*s^2)) (sq_nonneg x)
      have h7 := mul_le_mul_of_nonneg_right (min_le_right (A*r*s) (D*s^2)) (sq_nonneg y)
      linarith only [h1,h4,h5,h6,h7]
    · have hh := edge ha hd hr hx hy hY he h
      have hp' : 0 ≤ p*x*y := by positivity
      have ha' : 0 < A*x^2*r*s := by positivity
      unfold e
      linarith only [hh,hp',ha']
  have hi : (x*s-r*y)*q =
      form A B C D x y * (r*s^2) - form A B C D r s * (x*y^2) := by
    unfold q p form
    ring
  have hj : |(x*s-r*y)*q| < q := by
    rw [hi]
    apply lt_of_le_of_lt (abs_sub _ _) _
    rw [abs_mul, abs_mul (form A B C D r s), he, one_mul,
      abs_of_nonneg (show 0 ≤ r*s^2 by positivity),
      abs_of_nonneg (show 0 ≤ x*y^2 by positivity), ← mul_assoc]
    exact hh
  rw [abs_mul, abs_of_nonneg hq] at hj
  by_contra hn
  have hu : 1 ≤ |x*s-r*y| := (abs_pos.mpr (sub_ne_zero.mpr hn))
  exact hj.not_ge (le_mul_of_one_le_left hq hu)

/-- The determinant already determines primitive coordinates. -/
theorem sound {A B C D X Y N : ℤ} {r s x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hX : (x:ℤ) ≤ X) (hY : (y:ℤ) ≤ Y)
    (hN : N ≤ (x:ℤ)^2+(y:ℤ)^2) (hxy : x.Coprime y) (hrs : r.Coprime s) (he : |form A B C D x y| = 1)
    (ok : gate A B C D X Y N r s = true) : False := by
  have hi := determinant (by exact_mod_cast hx) (by exact_mod_cast hy) hX hY hN he ok
  have ht : x*s=r*y := by exact_mod_cast hi
  have hr : r ∣ x := hrs.dvd_of_dvd_mul_right (by rw [ht]; exact dvd_mul_right _ _)
  have hl : x ∣ r := hxy.dvd_of_dvd_mul_right (by rw [← ht]; exact dvd_mul_right _ _)
  have hxr := Nat.dvd_antisymm hl hr
  subst r
  have hsy := Nat.eq_of_mul_eq_mul_left hx ht
  subst s
  simp only [gate,decide_eq_true_eq] at ok
  exact ok.2.2.2.2.2.1 he

theorem examples :
    gate 1084384 621890 (-382796) 1698427 3052 2492 2796202 765 779 = true ∧
    gate 512008 477830 187648 341449 4122 3365 2796202 166 521 = true ∧
    gate 16435 11639 2281 2359 11971 20735 2796202 3197 18248 = true ∧
    gate 8 4682 2339 1 3422 6845 131072 1 7019 = true ∧
    gate 1 2341 4678 8 6845 3422 131072 1 1755 = true ∧
    gate 2 0 0 1 1 1 2 1 1 = false := by
  decide +kernel

#print axioms sound
end Erdos364.Sieve.CubicApprox
