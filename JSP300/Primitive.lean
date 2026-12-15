import JSP300.Vectors

namespace Erdos364.Lattice

def Primitive (A X C : ℤ) := ∃ i j k : ℤ, A*i + (2*X)*j + C*k = 1

theorem Reduced.inverse {A B C b : ℤ} (g : Reduced A B C b) (m n : ℤ) :
    Q g.a g.x g.c (g.z*m-g.w*n) (g.u*n-g.v*m) = Q A B C m n := by
  rw [← g.repr]
  let R := g.u*g.z-g.v*g.w
  have hR : R^2 = 1 := g.det
  calc
    _ = R^2 * Q A B C m n := by unfold Q R; ring
    _ = _ := by rw [hR,one_mul]

theorem Reduced.primitive {A B C b : ℤ} (g : Reduced A B C b)
    (r s : ℤ) (he : A*r + 2*B*s = 1) : Primitive g.a g.x g.c := by
  have h1 := g.inverse 1 0
  have h2 := g.inverse 0 1
  have h3 := g.inverse 1 1
  unfold Q at h1 h2 h3
  refine ⟨g.z^2*r-2*g.z*g.w*s,
    -(g.z*g.v)*r+(g.z*g.u+g.v*g.w)*s,
    g.v^2*r-2*g.u*g.v*s, ?_⟩
  linear_combination (r-s)*h1 - s*h2 + s*h3 + he

theorem prim {n a b c d : ℕ} (pair : Search n a b c d)
    (w : Witness b (↑(a*b)) c d) : Primitive w.basis.a w.basis.x w.basis.c := by
  have h : 2 ∣ a*b := by
    have h2 := dvd_trans (by decide : 2 ∣ 4) pair.four
    rw [pair.center.eq] at h2
    rcases Nat.prime_two.dvd_mul.mp h2 with h|h
    · exact dvd_mul_of_dvd_left (Nat.prime_two.dvd_of_dvd_pow h) _
    · exact dvd_mul_of_dvd_right (Nat.prime_two.dvd_of_dvd_pow h) _
  obtain ⟨k,hk⟩ := h
  have he : 1 + b*(a*b)^2 = c^2*d^3 := by
    rw [← pair.next.eq,pair.center.eq]; ring
  have he' : (1:ℤ)+b*(↑(a*b):ℤ)^2=(c:ℤ)^2*(d:ℤ)^3 := by exact_mod_cast he
  apply w.basis.primitive ((c:ℤ)*d) (-(k:ℤ))
  rw [hk] at he' ⊢
  push_cast at he' ⊢
  linarith only [he']

end Erdos364.Lattice
