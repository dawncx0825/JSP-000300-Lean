import JSP300.Forms

namespace Erdos364.Long
open Zsqrtd
variable {D a : ℤ} {u v z : Zsqrtd D} {e : ℕ}

def dot (x y : Zsqrtd D) := x.re*y.re - D*x.im*y.im

def Gram (a : ℤ) (e : ℕ) (u v : Zsqrtd D) (q : Norm) : Prop :=
  u.norm = a^e*q.a ∧ dot u v = a^e*q.b ∧ v.norm = a^e*q.c

lemma norm_lin (x y : Zsqrtd D) (j k : ℤ) :
    (lin x y j k).norm = x.norm*j^2+2*dot x y*j*k+y.norm*k^2 := by
  simp only [lin, dot, norm_def, re_add, im_add, re_mul, im_mul,intCast_val]
  ring

theorem Gram.value {q : Norm} (hq : Gram a e u v q) {j k m : ℕ}
    (ha : 0 < a) (hz : z = lin u v j k ∨ z = -lin u v j k)
    (hn : z.norm = a^e*m) : q.eval j k = m := by
  have he : (lin u v j k).norm = a^e*m := by
    rcases hz with h|h
    · rwa [← h]
    · rwa [h, norm_neg] at hn
  obtain ⟨hu,hd,hv⟩ := hq
  rw [norm_lin, hu, hd, hv] at he
  have h : (q.eval j k:ℤ) = m := by
    apply mul_left_cancel₀ (pow_ne_zero e ha.ne')
    unfold Norm.eval
    push_cast
    linarith only [he]
  exact_mod_cast h

def chart (a : ℤ) (e : ℕ) (u v : Zsqrtd D) : Norm :=
  ⟨(u.norm / a^e).toNat, (dot u v / a^e).toNat, (v.norm / a^e).toNat⟩

def gramOK (a : ℤ) (e : ℕ) (u v : Zsqrtd D) : Bool :=
  let q := chart a e u v
  u.norm == a^e*(q.a:ℤ) && dot u v == a^e*(q.b:ℤ) && v.norm == a^e*(q.c:ℤ)

theorem gram_sound (h : gramOK a e u v = true) : Gram a e u v (chart a e u v) := by
  simpa [Gram,gramOK,and_assoc] using h

end Erdos364.Long
