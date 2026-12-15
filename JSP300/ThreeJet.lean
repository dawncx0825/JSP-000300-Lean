import JSP300.Inactive

/-! A place over 3 where 27 divides the product of the two neighbours.
Here the entire relative jet is integral. The key step is to write
w = z^8 - 1 = r v, r^2 = 3. Dividing the binomial expansion by 3 gives
w v^2 + w^2 + w. This is an integral expression with linear term
r(w+1)^2 Dv. -/

namespace Erdos364.Jet
open IsUltrametricDist Erdos364.Directions Polynomial

variable {K L : Type*} [NormedField K] [NormedField L] [CharZero K]
  [IsUltrametricDist K] [IsUltrametricDist L]
  {J : Jet K L} {u r z I ζ w : K} {n : ℕ}

private lemma eta_three_deep (h27 : 27 ∣ (n-1)*(n+1))
    (hr : r^2 = 3) (hg : J.Good r) (hp : ‖(3:K)‖ < 1)
    (hu : u^2 = (↑((n-1)*(n+1)):K)) :
    ‖u‖ ≤ ‖(3:K)‖ * ‖r‖ ∧ J.Good (u/3) := by
  have hp' : ‖((3:ℕ):K)‖ < 1 := by simpa using hp
  have h2 : ‖(2:K)‖ = 1 := by
    simpa using coprime_unit (by decide : Nat.Coprime 2 3) hp'
  have hD : ‖J.D r‖*‖r‖ ≤ ‖r‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (by simpa using hg.2)
  have hD3 : ‖J.D ((3:ℕ):K)‖*‖r‖ ≤ ‖((3:ℕ):K)‖ := by
    simpa [← sq,hr] using scalar_product (norm_nonneg _) hg.1 hD hD
  have hsn := scalar_nat Nat.prime_three hp' (norm_nonneg _) hg.1 hD3 ((n-1)*(n+1))
  rw [← hu] at hsn
  have hd := square_loss h2 (norm_nonneg _) hg.1 hsn
  have he : ‖u‖ ≤ ‖(3:K)‖ * ‖r‖ := by
    obtain ⟨a,ha⟩ := h27
    apply le_of_sq_le_sq _ (by positivity)
    rw [← norm_pow,hu,ha,Nat.cast_mul,norm_mul,mul_pow,← norm_pow r,hr]
    have hc : ((27:ℕ):K) = 3^3 := by norm_num
    rw [hc,norm_pow,pow_succ]
    exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one K a)
  have hq : ‖u/3‖ ≤ ‖r‖ := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (by norm_num)),mul_comm]
    exact he
  have h3 : ‖J.D 3‖*‖r‖ ≤ ‖(3:K)‖ := by simpa using hD3
  have hh := scalar_div (norm_nonneg _) hg.1 hd h3
  have hrp : 0 < ‖r‖ := norm_pos_iff.mpr (by intro e; rw [e] at hr; norm_num at hr)
  refine ⟨he,hq.trans hg.1,?_⟩
  rw [sub_zero]
  exact le_of_mul_le_mul_right ((hh.trans hq).trans (one_mul _).symm.le) hrp

omit [IsUltrametricDist L] [CharZero K] in
private lemma small_eighth (hr : r^2 = 3) (hw : ‖w‖ ≤ 1)
    (h : ‖(w+1)^3-1‖ ≤ ‖(3:K)‖ * ‖r‖) : ‖w‖ ≤ ‖r‖ := by
  by_contra! hl
  have ht : ‖w*w+w‖ ≤ ‖w‖ :=
    (norm_add_le_max _ _).trans (max_le (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hw) le_rfl)
  have hn : ‖w‖^3 ≤ ‖(3:K)‖ * ‖w‖ := by
    rw [← norm_pow,show w^3 = (w+1)^3-1 + -(3*(w*w+w)) by ring]
    apply (norm_add_le_max _ _).trans
    exact max_le (h.trans (mul_le_mul_of_nonneg_left hl.le (norm_nonneg _)))
      (by rw [norm_neg,norm_mul]; exact mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  rw [pow_succ,← hr,norm_pow] at hn
  exact (sq_lt_sq' (by linarith [norm_nonneg r]) hl).not_ge
    (le_of_mul_le_mul_right hn ((norm_nonneg r).trans_lt hl))

private lemma eighth_good (hr : r^2 = 3) (hg : J.Good r)
    (hw : ‖w+1‖ = 1) (hs : ‖w‖ ≤ ‖r‖)
    (hb : J.Good (((w+1)^3-1)/3)) : J.Good w := by
  let v := w/r
  have hrp : 0 < ‖r‖ := norm_pos_iff.mpr (by intro e; rw [e] at hr; norm_num at hr)
  have hv : J.Tracks v (J.D v) :=
    ⟨by rw [show v=w/r from rfl,norm_div]; exact div_le_one_of_le₀ hs hrp.le,by simp⟩
  have he : r*v = w := mul_div_cancel₀ _ (norm_pos_iff.mp hrp)
  have ht : J.Tracks w (J.f r * J.D v) := by simpa [he] using Tracks.mul hg hv
  have h := ((ht.mul (hv.mul hv)).add (ht.mul ht)).add ht
  have hi : w*(v*v)+w*w+w = ((w+1)^3-1)/3 := by
    rw [eq_div_iff (by norm_num : (3:K) ≠ 0)]
    linear_combination -(w*v^2)*hr + w*(r*v+w)*he
  rw [hi] at h
  have hlin : J.Tracks (((w+1)^3-1)/3)
      (J.f (w+1)^2*(J.f r*J.D v)) := by
    have hfr : J.f r ^ 2 = 3 := by rw [← map_pow,hr,map_ofNat]
    have hfv : J.f w = J.f r*J.f v := by rw [← map_mul,he]
    convert h using 1
    rw [map_add,map_one,map_mul,hfv]
    linear_combination J.f r * J.f v^2 * J.D v * hfr
  have hd := hlin.solve hb
  rw [norm_mul,norm_pow,J.iso,hw,one_pow,one_mul] at hd
  refine ⟨ht.1,?_⟩
  simpa using (norm_add_le_max _ _).trans (max_le ht.2 hd)

theorem inactive_three_deep (h : Triple n) (h27 : 27 ∣ (n-1)*(n+1))
    (hp : ‖(3:K)‖ < 1) (hr : r^2 = 3) (hg : J.Good r) (hq : ζ^2-r*ζ+1=0)
    (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) :
    ‖inactiveRatio r ζ z‖ ≤ 1 ∧ ‖J.D (inactiveRatio r ζ z)‖ ≤ 1 := by
  have hζ := good_zeta hr hg hq
  have hgi : J.Good I := good_target hζ (primitive (by norm_num) (by norm_num) hr hq)
    (by rw [show 12=2*6 by rfl,pow_mul,hi]; norm_num)
  have hn : J.Good n := natCast_mem J.integral _
  have htwo : J.Good 2 := ofNat_mem J.integral 2
  have hz := cover_unit ((htwo.mul hgi).mul hn).1 he
  obtain ⟨u,hu,huy,heq⟩ := auxiliary h.big hi he
  obtain ⟨hu3,hdu⟩ := eta_three_deep h27 hr hg hp hu
  have hgu : J.Good u := by
    simpa using hdu.mul (show J.Good 3 from ofNat_mem J.integral 3)
  have hy : J.Good (z^6) := by
    rw [huy,sub_eq_add_neg]; exact hgi.mul (hn.add hgu.neg)
  have h4 : J.Good 4 := ofNat_mem J.integral 4
  have hb := (h4.mul hn).mul (show J.Good ((z^6)^2) by rw [sq]; exact hy.mul hy)
  let w := z^8-1
  have hw : ‖w+1‖ = 1 := by unfold w; rw [sub_add_cancel,norm_pow,hz,one_pow]
  have hw0 : ‖w‖ ≤ 1 := by
    unfold w; rw [sub_eq_add_neg]; exact plus (by rw [norm_pow,hz,one_pow]) (by simp)
  have hw3 : (w+1)^3-1 = u*(4*(n:K)*(z^6)^2) := by
    unfold w; rw [sub_add_cancel,← pow_mul]; exact heq
  have hs := small_eighth hr hw0 (by
    rw [hw3,norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb.1).trans hu3)
  have hwg := eighth_good hr hg hw hs (by rw [hw3,mul_div_right_comm]; exact hdu.mul hb)
  have hg8 : J.Good (z^8) := by simpa [w] using hwg.add J.good_one
  have h8 : ‖(8:K)‖ = 1 := by
    simpa using coprime_unit (show Nat.Coprime 8 3 by decide)
      (by simpa using hp : ‖((3:ℕ):K)‖ < 1)
  have hgz : J.Good z := by
    let P : K[X] := X^8-C (z^8)
    have hd : ‖eval z (derivative P)‖ = 1 := by
      simp [P,derivative_pow,norm_mul,norm_pow,h8,hz]
    apply good_root hz.le (show eval z P = 0 by simp [P]) hd
      (X^8-C (⟨z^8,hg8⟩:J.integral))
    simp [P]
  simpa using inactive_ratio hr hq hz zero_lt_one le_rfl hg hζ
    (by simpa using hgz.2)

end Erdos364.Jet
