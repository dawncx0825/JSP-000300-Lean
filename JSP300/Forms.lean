import JSP300.Multilinear
import JSP300.LongSearch

namespace Erdos364.Long
open Zsqrtd Erdos364.Lattice

variable {D a c : ℤ} {g t s u v : Zsqrtd D}

def lin (u v : Zsqrtd D) (j k : ℤ) := j*u+k*v

private lemma real_dvd {w : Zsqrtd D} (h : (a:Zsqrtd D)^6 ∣ w) :
    ∃ r : ℤ, w.re = a^6*r := by
  obtain ⟨q,rfl⟩ := h
  refine ⟨q.re, ?_⟩
  rw [← Int.cast_pow]
  simp only [re_mul, intCast_val,mul_zero,zero_mul,add_zero]

private lemma re_scale (x : ℤ) (y : Zsqrtd D) : ((x:Zsqrtd D)*y).re = x*y.re := by
  simp only [re_mul,intCast_val,mul_zero,zero_mul,add_zero]

def quadForm (a : ℤ) (s u v : Zsqrtd D) : Form :=
  .quad ((u*u*(s*s*s)).re / a^6) ((u*v*(s*s*s)).re / a^6)
    ((v*v*(s*s*s)).re / a^6)

def cubeForm (a : ℤ) (t u v : Zsqrtd D) : Form :=
  .cube ( (t*t*(u*u*u)).re / a^6) ((t*t*(u*u*v)).re / a^6)
    ((t*t*(u*v*v)).re / a^6) ((t*t*(v*v*v)).re / a^6)

theorem quadratic_form (ha : 0 < a) (hn : g.norm = a*c)
    (hu : u ∈ (J a g)^3) (hv : v ∈ (J a g)^3)
    (hs : s ∈ (J a (star g))^2) :
    ∀ j k : ℤ,
      ((lin u v j k)^2*s^3).re = a^6 * (quadForm a s u v).eval j k := by
  obtain ⟨A,hA⟩ := real_dvd (multilinear hn hu hu hs hs hs)
  obtain ⟨B,hB⟩ := real_dvd (multilinear hn hu hv hs hs hs)
  obtain ⟨C,hC⟩ := real_dvd (multilinear hn hv hv hs hs hs)
  unfold quadForm
  rw [hA,hB,hC]
  simp only [Int.mul_ediv_cancel_left _ (pow_ne_zero 6 ha.ne')]
  intro j k
  have e : (lin u v j k)^2*s^3 =
      (↑(j^2):Zsqrtd D)*((u*u)*(s*s*s)) +
      (↑((2*j*k):ℤ):Zsqrtd D)*((u*v)*(s*s*s)) +
      (↑(k^2):Zsqrtd D)*((v*v)*(s*s*s)) := by
    unfold lin; push_cast; ring
  rw [e]
  simp only [re_add,re_scale]
  simp only [Form.eval]
  linear_combination j^2*hA + 2*j*k*hB + k^2*hC

theorem cubic_form (ha : 0 < a) (hn : g.norm = a*c)
    (ht : t ∈ (J a g)^3)
    (hu : u ∈ (J a (star g))^2) (hv : v ∈ (J a (star g))^2) :
    ∀ j k : ℤ,
      (t^2*(lin u v j k)^3).re = a^6 * (cubeForm a t u v).eval j k := by
  obtain ⟨A,hA⟩ := real_dvd (multilinear hn ht ht hu hu hu)
  obtain ⟨B,hB⟩ := real_dvd (multilinear hn ht ht hu hu hv)
  obtain ⟨C,hC⟩ := real_dvd (multilinear hn ht ht hu hv hv)
  obtain ⟨E,hE⟩ := real_dvd (multilinear hn ht ht hv hv hv)
  unfold cubeForm
  rw [hA,hB,hC,hE]
  simp only [Int.mul_ediv_cancel_left _ (pow_ne_zero 6 ha.ne')]
  intro j k
  have e : t^2*(lin u v j k)^3 =
      (↑(j^3):Zsqrtd D)*((t*t)*(u*u*u)) +
      (↑((3*j^2*k):ℤ):Zsqrtd D)*((t*t)*(u*u*v)) +
      (↑((3*j*k^2):ℤ):Zsqrtd D)*((t*t)*(u*v*v)) +
      (↑(k^3):Zsqrtd D)*((t*t)*(v*v*v)) := by
    unfold lin; push_cast; ring
  rw [e]
  simp only [re_add,re_scale]
  simp only [Form.eval]
  linear_combination j^3*hA + 3*j^2*k*hB + 3*j*k^2*hC + k^3*hE

/-- A cone certificate proves the asserted acceptance property for all its
interior vectors. The separate endpoint condition covers the first ray. -/
theorem cone {q : Norm} {f : Form} {limit fuel : ℕ} {accept : ℕ → Bool}
    (ok : check limit accept fuel q f = true)
    (ray : q.a ≤ limit → (f.eval 1 0).natAbs = 1 → accept q.a = true)
    {j k : ℕ} (hj : 0 < j) (prim : j.Coprime k)
    (hq : q.eval j k ≤ limit) (hf : (f.eval j k).natAbs = 1) :
    accept (q.eval j k) = true := by
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    have hj1 : j = 1 := by simpa using prim
    subst j
    simpa [Norm.eval] using ray (by simpa [Norm.eval] using hq) (by simpa using hf)
  · exact complete ok hj h hq hf

end Erdos364.Long
