import JSP300.ThreeTail
import JSP300.Remaining

namespace Erdos364.Three
open Zsqrtd
variable {n a b c d : ℕ} {t s : Vec b}

/-- For b equal to 2 or 3, every primitive reduced form is principal. -/
lemma index_one (hb : b ≤ 3) (w : VectorCase b c d) : w.A = 1 := by
  have hs := w.size
  have h0 := w.apos
  have ho := w.order
  have hh := w.det
  have hb' : (b:ℤ) ≤ 3 := by exact_mod_cast hb
  have hq : 3*w.A^2 ≤ 4*b := by
    nlinarith [mul_nonneg (show 0 ≤ w.A + 2*w.X by omega) (show 0 ≤ w.A - 2*w.X by omega)]
  have ha : w.A ≤ 2 := by nlinarith
  by_contra hn
  have he : w.A = 2 := by omega
  have hX : w.X^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1+w.X by omega) (show 0 ≤ 1-w.X by omega)]
  have hc : w.C = 2 := by nlinarith
  obtain ⟨i,j,k,h⟩ := w.prim
  rw [he,hc,mul_assoc 2 w.X j] at h
  omega

structure Principal (c d : ℕ) (t s : Vec b) : Prop where
  nt : t.norm = c
  ns : s.norm = d
  re : |(t^2*s^3).re| = 1

theorem principal (hb : b ≤ 3) (h : Search n a b c d) :
    ∃ t s : Vec b, Principal c d t s := by
  obtain ⟨w⟩ := toVectorCase h
  have hA := index_one hb w
  exact ⟨w.t,w.s,by simpa [hA] using w.nt,by simpa [hA] using w.ns,
    by rw [w.realPart,hA]; norm_num⟩

private lemma primitive (x y : Vec b) (h : |(x*y).re| = 1) :
    x.re.natAbs.Coprime x.im.natAbs := by
  let g := x.re.natAbs.gcd x.im.natAbs
  have h1 : (g:ℤ) ∣ x.re := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have h2 : (g:ℤ) ∣ x.im := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have h3 : (g:ℤ) ∣ (1:ℤ) := by
    rw [← h,dvd_abs,re_mul]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 _) _)
  exact Nat.eq_one_of_dvd_one (by exact_mod_cast h3 : g ∣ 1)

lemma Principal.pt (h : Principal c d t s) : t.re.natAbs.Coprime t.im.natAbs :=
  primitive t (t*s^3) (by rw [← mul_assoc,← sq]; exact h.re)

lemma Principal.ps (h : Principal c d t s) : s.re.natAbs.Coprime s.im.natAbs :=
  primitive s (s^2*t^2) (by rw [← mul_assoc,← pow_succ',mul_comm]; exact h.re)

lemma Principal.negT (h : Principal c d t s) : Principal c d (-t) s :=
  ⟨by rw [norm_neg,h.nt],h.ns,by rw [neg_sq,h.re]⟩

lemma Principal.negS (h : Principal c d t s) : Principal c d t (-s) :=
  ⟨h.nt,by rw [norm_neg,h.ns],by rw [show (-s)^3 = -(s^3) by ring,mul_neg,re_neg,abs_neg,h.re]⟩

lemma Principal.conj (h : Principal c d t s) : Principal c d (star t) (star s) :=
  ⟨by rw [norm_conj,h.nt],by rw [norm_conj,h.ns],
    by rw [← star_pow,← star_pow,mul_comm,← star_mul,re_star,h.re]⟩

lemma Principal.s_im (h : Principal c d t s) (hd : 1 < d) : s.im ≠ 0 := by
  intro he
  have hx : s.re.natAbs = 1 := by simpa [Nat.Coprime,he] using h.ps
  have hs : |s.re| = 1 := by rw [← Int.natCast_natAbs,hx,Nat.cast_one]
  have hh := h.ns
  rw [norm_def,he,mul_zero,sub_zero,← sq,← sq_abs,hs] at hh
  omega

lemma Principal.t_re (h : Principal c d t s) (hb : 2 ≤ b) :
    t.re ≠ 0 := by
  intro he
  have hr := h.re
  have hh : (b:ℤ) ∣ (t^2*s^3).re := by
    rw [sq,re_mul,re_mul,im_mul,he]
    simp [mul_assoc]
  have h1 : (b:ℤ) ∣ (1:ℤ) := by rw [← hr,dvd_abs]; exact hh
  have := Nat.eq_one_of_dvd_one (by exact_mod_cast h1 : b ∣ 1)
  omega

lemma Principal.t_im (h : Principal c d t s) (hb : 2 ≤ b) (hd : 1 < d) :
    t.im ≠ 0 := by
  intro he
  have hx : t.re.natAbs = 1 := by simpa [Nat.Coprime,he] using h.pt
  have hs : |t.re| = 1 := by rw [← Int.natCast_natAbs,hx,Nat.cast_one]
  have ht : t^2 = 1 := by
    rw [sq]; ext
    · rw [re_mul,he,mul_zero,add_zero,← sq,← sq_abs,hs]; rfl
    · rw [im_mul,he,mul_zero,zero_mul,add_zero]; rfl
  have hh := h.re
  rw [ht,one_mul,show (s^3).re=s.re*(s.re^2-3*b*s.im^2) by
    rw [pow_succ,sq,re_mul,re_mul,im_mul]; ring,abs_mul] at hh
  have hr : |s.re| = 1 := by
    have hdv : |s.re| ∣ (1:ℤ) := by rw [← hh]; exact dvd_mul_right _ _
    have hab : s.re.natAbs = 1 := Nat.eq_one_of_dvd_one (by
      rw [← Int.natCast_dvd_natCast,Int.natCast_natAbs, Nat.cast_one]
      exact hdv)
    rw [← Int.natCast_natAbs,hab,Nat.cast_one]
  rw [hr,one_mul,← sq_abs s.re,hr,one_pow] at hh
  have hu := abs_le.mp hh.le
  have hpos := sq_pos_of_ne_zero (h.s_im hd)
  have h1 : (2:ℤ) ≤ b := by exact_mod_cast hb
  have h2 : (1:ℤ) ≤ s.im^2 := hpos
  nlinarith [mul_le_mul h1 h2 (by decide) (by omega)]

theorem Principal.orient (h : Principal c d t s) (hb : 2 ≤ b) (hd : 1 < d) :
    ∃ u v : Vec b, Principal c d u v ∧ 0 < u.re ∧ 0 < u.im ∧ 0 < v.im := by
  obtain ⟨u,hu,hx⟩ : ∃ u : Vec b, Principal c d u s ∧ 0 < u.re := by
    rcases (h.t_re hb).lt_or_gt with hx|hx
    · exact ⟨-t,h.negT,by rw [re_neg]; omega⟩
    · exact ⟨t,h,hx⟩
  obtain ⟨x,y,hxy,hx,hy⟩ : ∃ x y : Vec b, Principal c d x y ∧ 0 < x.re ∧ 0 < x.im := by
    rcases (hu.t_im hb hd).lt_or_gt with hy|hy
    · exact ⟨star u,star s,hu.conj,hx,by rw [im_star]; omega⟩
    · exact ⟨u,s,hu,hx,hy⟩
  rcases (hxy.s_im hd).lt_or_gt with hz|hz
  · exact ⟨x,-y,hxy.negS,hx,hy,by rw [im_neg]; omega⟩
  · exact ⟨x,y,hxy,hx,hy,hz⟩

end Erdos364.Three
