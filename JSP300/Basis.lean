import JSP300.Multilinear
import Mathlib.RingTheory.Ideal.Maps

namespace Erdos364.Lattice
open Zsqrtd
variable {D a c : ℤ} {g u v z : Zsqrtd D} {e : ℕ}

def det2 (u v : Zsqrtd D) := u.re*v.im-u.im*v.re

lemma pairDiv (hn : g.norm = a*c) (hu : u ∈ (J a g)^e)
    (hv : v ∈ (J a g)^e) : (a:Zsqrtd D)^e ∣ v*star u := by
  have hs : star u ∈ (J a (star g))^e := by
    have h := Ideal.mem_map_of_mem (starRingEnd (Zsqrtd D)) hu
    rw [Ideal.map_pow] at h
    simpa [J, Ideal.map_span, Set.image_insert_eq, starRingEnd_apply] using h
  have hh := Ideal.mul_mem_mul hv hs
  rw [← mul_pow] at hh
  have h := Ideal.pow_right_mono (conjugate_product hn) e hh
  rw [Ideal.span_singleton_pow] at h
  exact Ideal.mem_span_singleton.mp h

theorem detDiv (hn : g.norm = a*c) (hu : u ∈ (J a g)^e)
    (hv : v ∈ (J a g)^e) : a^e ∣ det2 u v := by
  obtain ⟨w,hw⟩ := pairDiv hn hu hv
  have h := congrArg Zsqrtd.im hw
  rw [← Int.cast_pow] at h
  simp only [im_mul, intCast_val] at h
  refine ⟨w.im,?_⟩
  change v.re*(-u.im)+v.im*u.re = _ at h
  unfold det2
  linarith

/-- An index certificate for the entire ideal power, independent of the
algorithm used to find the basis. Both orientations are admissible. -/
structure IsBasis (a : ℤ) (g : Zsqrtd D) (e : ℕ) (u v : Zsqrtd D) : Prop where
  left : u ∈ (J a g)^e
  right : v ∈ (J a g)^e
  det : det2 u v = a^e ∨ det2 u v = -(a^e)

theorem IsBasis.span (hb : IsBasis a g e u v) (ha : 0 < a)
    (hn : g.norm = a*c) (hz : z ∈ (J a g)^e) :
    ∃ j k : ℤ, z = j*u+k*v := by
  have hd : det2 u v ≠ 0 := by
    rcases hb.det with he|he <;> simp [he, pow_ne_zero e ha.ne']
  have dd : det2 u v ∣ a^e := by
    rcases hb.det with he|he <;> simp [he]
  obtain ⟨j,hj⟩ := dvd_trans dd (detDiv hn hz hb.right)
  obtain ⟨k,hk⟩ := dvd_trans dd (detDiv hn hb.left hz)
  refine ⟨j,k,?_⟩
  apply Zsqrtd.ext <;>
    simp only [re_add,im_add,re_mul,im_mul,intCast_val,mul_zero,zero_mul,add_zero] <;>
    apply mul_left_cancel₀ hd
  · unfold det2 at *
    linear_combination u.re*hj + v.re*hk
  · unfold det2 at *
    linear_combination u.im*hj + v.im*hk

end Erdos364.Lattice
