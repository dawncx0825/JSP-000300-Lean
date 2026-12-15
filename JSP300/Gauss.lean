import JSP300.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Erdos364.Lattice

def Q (A B C u v : ℤ) := A*u^2 + 2*B*u*v + C*v^2

/-- A unimodular change of variables, stated as a polynomial identity.
The sign of the determinant is unrestricted. -/
structure Reduced (A B C b : ℤ) where
  u : ℤ
  v : ℤ
  w : ℤ
  z : ℤ
  a : ℤ
  x : ℤ
  c : ℤ
  det : (u*z-v*w)^2 = 1
  repr : ∀ j k : ℤ, Q A B C (u*j+w*k) (v*j+z*k) = Q a x c j k
  pos : 0 < a
  order : a ≤ c
  size : -a ≤ 2*x ∧ 2*x ≤ a
  disc : a*c-x^2 = b

theorem reduce (A B C b : ℤ) (ha : 0 < A) (hb : 0 < b)
    (hd : A*C-B^2 = b) : Nonempty (Reduced A B C b) := by
  let r := (2*B + A) / (2*A)
  let X := B - r*A
  let Y := C - 2*r*B + r^2*A
  have hX : -A ≤ 2*X ∧ 2*X ≤ A := by
    have h0 := Int.emod_nonneg (2*B+A) (by omega : 2*A ≠ 0)
    have h1 := Int.emod_lt_of_pos (2*B+A) (by omega : 0 < 2*A)
    have h2 := Int.emod_add_mul_ediv (2*B+A) (2*A)
    change (2*B+A) % (2*A) + 2*A*r = _ at h2
    unfold X
    constructor <;> linarith
  have hD : A*Y-X^2 = b := by unfold X Y; linarith
  have hY : 0 < Y := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos ha.le h, sq_nonneg X]
  rcases le_or_gt A Y with h|h
  · refine ⟨⟨1,0,-r,1,A,X,Y,by ring,?_,ha,h,hX,hD⟩⟩
    intro j k
    unfold X Y Q
    ring
  · obtain ⟨g⟩ := reduce Y X A b hY hb (by rwa [mul_comm])
    refine ⟨⟨g.v-r*g.u,g.u,g.z-r*g.w,g.w,g.a,g.x,g.c,?_,?_,
      g.pos,g.order,g.size,g.disc⟩⟩
    · rw [show (g.v-r*g.u)*g.w-g.u*(g.z-r*g.w) = -(g.u*g.z-g.v*g.w) by ring,
        neg_sq, g.det]
    · intro j k
      rw [← g.repr]
      unfold X Y Q
      ring
termination_by A.toNat
decreasing_by
  change Y.toNat < A.toNat
  omega

theorem Reduced.cap {A B C b : ℤ} (g : Reduced A B C b) : 3*g.a^2 ≤ 4*b := by
  have h₁ := mul_nonneg (sub_nonneg.mpr g.size.2) (show 0 ≤ g.a+2*g.x by linarith [g.size.1])
  have h₂ := mul_le_mul_of_nonneg_left g.order g.pos.le
  linarith [g.disc]

theorem Reduced.short {A B C b : ℤ} (g : Reduced A B C b) : Q A B C g.u g.v = g.a := by
  simpa [Q] using g.repr 1 0

end Erdos364.Lattice
