import JSP300.Ideals

namespace Erdos364.Lattice
open Zsqrtd

variable {D a c : ℤ} {g : Zsqrtd D}

theorem conjugate_product (hn : g.norm = a*c) :
    J a g * J a (star g) ≤ Ideal.span {(a:Zsqrtd D)} := by
  have h : g*star g = (a:Zsqrtd D)*c := by rw [← norm_eq_mul_conj,hn,Int.cast_mul]
  apply Ideal.mul_le.mpr
  intro r hr s hs
  obtain ⟨u,v,rfl⟩ := Ideal.mem_span_pair.mp hr
  obtain ⟨w,z,rfl⟩ := Ideal.mem_span_pair.mp hs
  refine Ideal.mem_span_singleton.mpr ⟨u*(w*a+z*star g)+v*g*w+v*z*c,?_⟩
  linear_combination v*z*h

theorem multilinear {t₁ t₂ s₁ s₂ s₃ : Zsqrtd D}
    (hn : g.norm = a*c)
    (h₁ : t₁ ∈ (J a g)^3) (h₂ : t₂ ∈ (J a g)^3)
    (h₃ : s₁ ∈ (J a (star g))^2) (h₄ : s₂ ∈ (J a (star g))^2)
    (h₅ : s₃ ∈ (J a (star g))^2) :
    (a:Zsqrtd D)^6 ∣ (t₁*t₂)*(s₁*s₂*s₃) := by
  have h := Ideal.mul_mem_mul (Ideal.mul_mem_mul h₁ h₂)
    (Ideal.mul_mem_mul (Ideal.mul_mem_mul h₃ h₄) h₅)
  rw [← pow_add, ← pow_add, ← pow_add, ← mul_pow] at h
  have e := Ideal.pow_right_mono (conjugate_product hn) 6 h
  rw [Ideal.span_singleton_pow] at e
  exact Ideal.mem_span_singleton.mp e

def PrimitiveVector (I : Ideal (Zsqrtd D)) (x : Zsqrtd D) : Prop :=
  x ∈ I ∧ ∀ k : ℤ, ∀ y ∈ I, x = (k:Zsqrtd D)*y → k ∣ 1

private theorem cancelReal {p : Zsqrtd D} {k h : ℤ}
    (ha : 0 < a) (hm : (a:Zsqrtd D)^6 ∣ p)
    (he : (k:Zsqrtd D)*p = (a:Zsqrtd D)^6 * (⟨1,h⟩ : Zsqrtd D)) : k ∣ 1 := by
  obtain ⟨z,rfl⟩ := hm
  have e := congrArg Zsqrtd.re he
  rw [← Int.cast_pow] at e
  simp only [re_mul,intCast_val,zero_mul,mul_zero,add_zero,mul_one] at e
  exact ⟨z.re, mul_left_cancel₀ (pow_ne_zero 6 ha.ne') (by linarith only [e])⟩

theorem primitive_vectors {n r b m d : ℕ} (pair : Search n r b m d)
    (w : Witness b (↑(r*b)) m d) :
    PrimitiveVector ((J w.basis.a (direction w.basis))^3) w.t ∧
    PrimitiveVector ((J w.basis.a (star (direction w.basis)))^2) w.s := by
  obtain ⟨ht,hs⟩ := membership pair w
  refine ⟨⟨ht,?_⟩,⟨hs,?_⟩⟩
  · intro k y hy he
    apply cancelReal (h := ↑(r*b)) w.basis.pos (multilinear (direction_norm w.basis) hy ht hs hs hs)
    rw [← w.eq]
    calc
      _ = ((k:Zsqrtd (-(b:ℤ)))*y)*w.t*w.s^3 := by ring
      _ = _ := by rw [← he]; ring
  · intro k y hy he
    apply cancelReal (h := ↑(r*b)) w.basis.pos (multilinear (direction_norm w.basis) ht ht hy hs hs)
    rw [← w.eq]
    calc
      _ = w.t^2*((k:Zsqrtd (-(b:ℤ)))*y)*w.s^2 := by ring
      _ = _ := by rw [← he]; ring
end Erdos364.Lattice
