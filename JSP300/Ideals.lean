import JSP300.Primitive
import Mathlib.RingTheory.Ideal.Operations

namespace Erdos364.Lattice
open Zsqrtd

variable {D a x c : ℤ} {g u : Zsqrtd D}

private theorem cancelInt (ha : 0 < a) {y z : Zsqrtd D}
    (he : (a : Zsqrtd D)*y = (a : Zsqrtd D)*z) : y = z := by
  have hr := congrArg Zsqrtd.re he
  have hi := congrArg Zsqrtd.im he
  simp only [Zsqrtd.intCast_val, re_mul, im_mul, mul_zero, zero_mul, add_zero] at hr hi
  exact Zsqrtd.ext (mul_left_cancel₀ ha.ne' hr) (mul_left_cancel₀ ha.ne' hi)

def J (a : ℤ) (g : Zsqrtd D) : Ideal (Zsqrtd D) := Ideal.span {↑a, g}

theorem mem_power (ha : 0 < a) (hp : Primitive a x c)
    (hn : g.norm = a*c) (hr : g.re = x)
    {e : ℕ} (hl : Layer a (star g) u e) : u ∈ (J a g)^e := by
  induction e generalizing u with
  | zero => simp
  | succ e ih =>
    obtain ⟨i,j,k,h⟩ := hp
    have h0 : (a:Zsqrtd D) ∣ u * star g := by simpa using hl 1 (by omega)
    obtain ⟨v,hv⟩ := h0
    have hu : u ∈ (J a g)^e := ih (fun r h => hl r (by omega))
    have hv' : v ∈ (J a g)^e := by
      apply ih
      intro r h
      obtain ⟨q,hq⟩ := hl (r+1) (by omega)
      refine ⟨q,cancelInt ha ?_⟩
      rw [pow_succ',pow_succ',← mul_assoc,hv] at hq
      rw [← mul_assoc, hq, mul_assoc]
    have hin : g + star g = (2:Zsqrtd D)*x := by
      apply Zsqrtd.ext <;> simp [two_mul, hr]
    have hprod : g*star g = (a:Zsqrtd D)*c := by rw [← norm_eq_mul_conj,hn,Int.cast_mul]
    have h1 : (a:Zsqrtd D)*i + (2*x)*j + (c:Zsqrtd D)*k = 1 := by exact_mod_cast h
    rw [← hin] at h1
    have heq : u = a*(i*u+j*v)+g*(j*u+k*v) := by
      apply cancelInt ha
      linear_combination -(a:Zsqrtd D)*u*h1 + (a*j+g*k)*hv - k*u*hprod
    have ha' : (a:Zsqrtd D) ∈ J a g := Ideal.subset_span (by simp)
    have hg' : g ∈ J a g := Ideal.subset_span (by simp)
    rw [heq,pow_succ']
    exact Ideal.add_mem _ (Ideal.mul_mem_mul ha' (Ideal.add_mem _
        (Ideal.mul_mem_left _ _ hu) (Ideal.mul_mem_left _ _ hv')))
      (Ideal.mul_mem_mul hg' (Ideal.add_mem _
        (Ideal.mul_mem_left _ _ hu) (Ideal.mul_mem_left _ _ hv')))

theorem membership {n a b c d : ℕ} (pair : Search n a b c d)
    (w : Witness b (↑(a*b)) c d) :
    w.t ∈ (J w.basis.a (direction w.basis))^3 ∧
    w.s ∈ (J w.basis.a (star (direction w.basis)))^2 := by
  have hp := prim pair w
  exact ⟨mem_power w.basis.pos hp (direction_norm w.basis) rfl w.t_layer,
    mem_power w.basis.pos hp (by rw [norm_conj,direction_norm]) rfl
      (by rw [star_star]; exact w.s_layer)⟩
end Erdos364.Lattice
