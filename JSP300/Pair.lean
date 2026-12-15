import JSP300.Short
import JSP300.Index
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

namespace Erdos364.Long
open Zsqrtd Erdos364.Lattice

structure Certificate (D : ℤ) where
  tu : Zsqrtd D
  tv : Zsqrtd D
  su : Zsqrtd D
  sv : Zsqrtd D
  fuel : ℕ

variable {D a C : ℤ} {g t s : Zsqrtd D}
  {c d bound : ℕ} {accept : ℕ → ℕ → Bool} {cert : Certificate D}

def pair (a : ℤ) (g : Zsqrtd D) (bound : ℕ) (accept : ℕ → ℕ → Bool)
    (cert : Certificate D) : Bool :=
  let cut := Nat.nthRoot 5 bound
  indexOK a g 3 cert.tu cert.tv && indexOK a (star g) 2 cert.su cert.sv &&
    shortCover a 3 cut (fun x m =>
      cover a 2 cert.fuel (Nat.nthRoot 3 (bound/m^2)) (accept m)
        (cubeForm a x) cert.su cert.sv) cert.tu cert.tv &&
    shortCover a 2 cut (fun x m =>
      cover a 3 cert.fuel (Nat.nthRoot 2 (bound/m^3)) (fun l => accept l m)
        (quadForm a x) cert.tu cert.tv) cert.su cert.sv

/-- Full enumeration at one reduced form, with both choices of short side.
The accept predicate can express any subsequent test on the two norms. -/
theorem pair_sound (ha : 0 < a) (hp : Primitive a g.re C) (hn : g.norm = a*C)
    (hc : 0 < c) (hd : 0 < d) (hb : c^2*d^3 ≤ bound)
    (ht : PrimitiveVector ((J a g)^3) t) (hs : PrimitiveVector ((J a (star g))^2) s)
    (hnt : t.norm = a^3*c) (hns : s.norm = a^2*d)
    (hr : (t^2*s^3).re = a^6)
    (ok : pair a g bound accept cert = true) : accept c d = true := by
  simp only [pair,Bool.and_eq_true] at ok
  have hbt := index_sound ha hp hn ok.1.1.1
  have hn' : (star g).norm = a*C := by rw [norm_conj,hn]
  have hbs := index_sound (g := star g) ha hp hn' ok.1.1.2
  rcases le_total c d with h|h
  · have hcut : c ≤ Nat.nthRoot 5 bound := by
      rw [Nat.le_nthRoot_iff (by decide),show 5 = 2+3 by rfl,pow_add]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)).trans hb
    obtain ⟨w,hw,he,hcheck⟩ := short_sound ha hn hbt ok.1.2 ht hnt hcut
    have hl : d ≤ Nat.nthRoot 3 (bound/c^2) := by
      rw [Nat.le_nthRoot_iff (by decide),Nat.le_div_iff_mul_le (by positivity),Nat.mul_comm]
      exact hb
    apply cube_cover ha hn hbs hcheck hw hs hns hl
    left
    rcases he with he|he
    · rwa [← he]
    · rwa [he,neg_sq] at hr
  · have hcut : d ≤ Nat.nthRoot 5 bound := by
      rw [Nat.le_nthRoot_iff (by decide),show 5 = 2+3 by rfl,pow_add]
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)).trans hb
    obtain ⟨w,hw,he,hcheck⟩ := short_sound ha hn' hbs ok.2 hs hns hcut
    have hl : c ≤ Nat.nthRoot 2 (bound/d^3) := by
      rw [Nat.le_nthRoot_iff (by decide),Nat.le_div_iff_mul_le (by positivity)]
      exact hb
    apply quad_cover ha hn hbt hcheck ht hw hnt hl
    rcases he with he|he
    · exact Or.inl (by rwa [← he])
    · rw [he,show (-w)^3 = -(w^3) by ring,mul_neg,re_neg] at hr
      exact Or.inr (by omega)

end Erdos364.Long
