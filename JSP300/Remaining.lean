import JSP300.Branches
import JSP300.Multilinear
import JSP300.Prefix
import JSP300.Score

namespace Erdos364
open Nat

theorem Search.productCap {n a b c d : ℕ} (s : Search n a b c d) :
    b*d ≤ 2^38 := by
  have h : d^3 ≤ n+1 := by
    rw [s.next.eq]
    exact Nat.le_mul_of_pos_left _ (pow_pos s.next.apos _)
  have hb : b^3 ≤ (2^19)^3 := Nat.pow_le_pow_left s.kernelCap _
  have h1 : (b*d)^3 ≤ 2^114 + (2^19)^3 := by
    rw [mul_pow,mul_comm]
    apply le_trans (Nat.mul_le_mul_right _ h)
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add s.bound hb
  by_contra! hbad
  have h2 := Nat.pow_le_pow_left (show 2^38+1 ≤ b*d from hbad) 3
  exact (by decide : ¬ (2^38+1 : ℕ)^3 ≤ 2^114+(2^19)^3) (h2.trans h1)

theorem Search.arithmetic {n a b c d : ℕ} (s : Search n a b c d) :
    b.Coprime d ∧ d%2 = 1 ∧ c%2 = 1 ∧
    (a*b)^2*b+1 = (c*d)^2*d := by
  have h1 : b ∣ n := by
    rw [s.center.eq]; exact dvd_mul_of_dvd_right (dvd_pow_self b (by decide : 3 ≠ 0)) _
  have h2 : d ∣ n+1 := by
    rw [s.next.eq]; exact dvd_mul_of_dvd_right (dvd_pow_self d (by decide : 3 ≠ 0)) _
  have h3 : c ∣ n+1 := by
    rw [s.next.eq]; exact dvd_mul_of_dvd_left (dvd_pow_self c (by decide : 2 ≠ 0)) _
  have ho : ∀ k : ℕ, k ∣ n+1 → k%2 = 1 := by
    intro k hk
    by_contra hc
    have hf := s.four
    have := dvd_trans (show 2 ∣ k by omega) hk
    omega
  refine ⟨((consecutive_coprime n).of_dvd_left h1).of_dvd_right h2,ho d h2,ho c h3,?_⟩
  calc
    _ = n+1 := by rw [s.center.eq]; ring
    _ = _ := by rw [s.next.eq]; ring

/-- Search coordinates independent of the construction from the unknown center.
The signs of X and ε are both retained, so no symmetry reduction is assumed. -/
structure VectorCase (b c d : ℕ) where
  A : ℤ
  X : ℤ
  C : ℤ
  ε : ℤ
  apos : 0 < A
  small : A ≤ 836
  order : A ≤ C
  size : -A ≤ 2*X ∧ 2*X ≤ A
  det : A*C-X^2 = b
  prim : Lattice.Primitive A X C
  unit : ε^2 = 1
  t : Zsqrtd (-(b:ℤ))
  s : Zsqrtd (-(b:ℤ))
  tp : Lattice.PrimitiveVector ((Lattice.J A (⟨X,ε⟩ : Zsqrtd (-(b:ℤ))))^3) t
  sp : Lattice.PrimitiveVector ((Lattice.J A (star (⟨X,ε⟩ : Zsqrtd (-(b:ℤ)))))^2) s
  nt : t.norm = A^3*c
  ns : s.norm = A^2*d
  realPart : (t^2*s^3).re = A^6

theorem toVectorCase {n a b c d : ℕ} (s : Search n a b c d) :
    Nonempty (VectorCase b c d) := by
  obtain ⟨g⟩ := Lattice.vectors s
  obtain ⟨ht,hs⟩ := Lattice.primitive_vectors s g
  refine ⟨⟨g.basis.a,g.basis.x,g.basis.c,g.basis.v*g.basis.w-g.basis.u*g.basis.z,
    g.basis.pos,g.bound,g.basis.order,g.basis.size,g.basis.disc,Lattice.prim s g,
    ?_,g.t,g.s,ht,hs,g.nt,g.ns,?_⟩⟩
  · rw [← neg_sub,neg_sq,g.basis.det]
  · rw [g.eq, ← Int.cast_pow]
    simp only [Zsqrtd.re_mul, Zsqrtd.intCast_val, mul_zero, zero_mul, mul_one, add_zero]

/-- Finite statement in the variables to enumerate. No search over the original
center or its square factor is required. -/
def Remaining : Prop :=
  ∀ b c d : ℕ, 0 < b → 0 < c → 0 < d → Squarefree b → Squarefree d →
    (b,d) ∉ knownKernels → b ≤ 2^19 → b*d ≤ 2^38 →
    b.Coprime d → d%2 = 1 → c%2 = 1 →
    (min c d)^5 ≤ 2^114 / b^3 + 1 → (32 < b ∨ 32 < d) →
    c^2*d^3 ≤ 2^114 / b^3 + 1 → 1 < c^2*d^3-1 →
    4 ∣ c^2*d^3-1 → b^3 ∣ c^2*d^3-1 →
    VectorCase b c d → c^2*d^3-1 ∈ candidateCenters

theorem enumeration_of_remaining (rest : Remaining) : EnumerationComplete := by
  intro n a b c d s
  by_cases h : (b,d) ∈ knownKernels
  · exact known_complete s h
  obtain ⟨hbd,hd,hc,_⟩ := s.arithmetic
  by_cases hb : 32 < b ∨ 32 < d
  · obtain ⟨g⟩ := toVectorCase s
    have e : c^2*d^3-1 = n := by rw [← s.next.eq]; omega
    have hdiv : b^3 ∣ n := by rw [s.center.eq]; exact dvd_mul_left _ _
    have hh := rest b c d s.center.bpos s.next.apos s.next.bpos s.center.sf
      s.next.sf h s.kernelCap s.productCap hbd hd hc s.short hb s.limit
      (by rw [e]; exact s.big) (by rw [e]; exact s.four) (by rw [e]; exact hdiv) g
    rwa [e] at hh
  exact small_kernels s (by omega) (by omega)

theorem noTriple_of_frame_and_remaining
    (frame : Score.FrameEstimate) (rest : Remaining) :
    ¬ ∃ n : ℕ, Powerful n ∧ Powerful (n+1) ∧ Powerful (n+2) :=
  noTriple_of_bounds (Score.height frame) (enumeration_of_remaining rest)
end Erdos364
