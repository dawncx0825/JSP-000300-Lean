import JSP300.Mixed

namespace Erdos364.Lattice
open Zsqrtd

theorem Reduced.cross {A B C b : ℤ} (g : Reduced A B C b) :
    A*g.u*g.w + B*(g.u*g.z+g.v*g.w) + C*g.v*g.z = g.x := by
  have h1 := g.repr 1 1
  have h2 := g.repr 1 0
  have h3 := g.repr 0 1
  unfold Q at *
  linarith

def direction {A B C b : ℤ} (g : Reduced A B C b) : Zsqrtd (-b) :=
  ⟨g.x,g.v*g.w-g.u*g.z⟩

theorem direction_norm {A B C b : ℤ} (g : Reduced A B C b) :
    (direction g).norm = g.a*g.c := by
  have h : (g.v*g.w-g.u*g.z)^2 = 1 := by rw [← neg_sub,neg_sq,g.det]
  simp only [direction, norm_def]
  linear_combination b*h - g.disc

/-- The binary form of the order lattice spanned by α and cdω. -/
theorem lift_pair {b h c d : ℤ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 1 + b*h^2 = c^2*d^3) :
    ∃ g : Reduced (c*d^2) (b*h) (b*(c*d)) b,
      ∃ t s : Zsqrtd (-b),
        t^2*s^3 = (g.a:Zsqrtd (-b))^6 * (⟨1,h⟩ : Zsqrtd (-b)) ∧
        (t.norm = g.a^3*c ∧ s.norm = g.a^2*d) ∧
        Layer g.a (star (direction g)) t 3 ∧ Layer g.a (direction g) s 2 := by
  have hdisc : c*d^2*(b*(c*d))-(b*h)^2 = b := by
    linear_combination -b*he
  obtain ⟨g⟩ := reduce _ _ _ b (by positivity : 0 < c*d^2) hb hdisc
  let α : Zsqrtd (-b) := ⟨1,h⟩
  let K : Zsqrtd (-b) := ⟨0,g.v⟩
  let z := (g.u : Zsqrtd (-b))*α + (↑(c*d):Zsqrtd (-b))*K
  have hα : α.norm = c^2*d^3 := by
    rw [norm_def]; dsimp [α]; linarith
  have hz : z.norm = g.a*(c*d) := by
    have h1 := g.short
    unfold Q at h1
    simp [z,α,K,norm_def]
    linear_combination (c*d)*h1 + g.u^2*he
  obtain ⟨t,s,ht,hs⟩ := integral_vectors (u := g.u) α K hα
  let L : Zsqrtd (-b) := ⟨0,g.z⟩
  let y := (g.w : Zsqrtd (-b))*α + (↑(c*d):Zsqrtd (-b))*L
  have hg : z*star y = (↑(c*d):Zsqrtd (-b))*direction g := by
    apply Zsqrtd.ext
    · simp [z,y,α,K,L,direction]
      linear_combination (c*d)*g.cross + g.u*g.w*he
    · simp [z,y,α,K,L,direction]
      ring
  exact ⟨g,t,s,vector_equation (by positivity : 0 < c*d) hz ht hs,
    vector_norms hc hd hα hz ht hs, layers hc hd hα hz
      ⟨g.u,K,rfl⟩ ⟨g.w,L,rfl⟩ hg ht hs⟩

/-- The first ten one-element blocks and the following 99 blocks of ten
used in the recorded d=1 audit. Indices start at zero. -/
def block (a : ℕ) : ℕ := if a ≤ 10 then a-1 else 10+(a-11)/10
def low (i : ℕ) : ℕ := if i < 10 then i+1 else 11+10*(i-10)
def high (i : ℕ) : ℕ := if i < 10 then i+1 else 20+10*(i-10)
theorem partition {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ 1000) :
    block a < 109 ∧ ∀ i, i < 109 → (low i ≤ a ∧ a ≤ high i ↔ i = block a) := by
  unfold low high block
  split_ifs <;> constructor
  all_goals first | omega | (intro i hi; split_ifs <;> omega)

structure Witness (b h c d : ℤ) where
  basis : Reduced (c*d^2) (b*h) (b*(c*d)) b
  bound : basis.a ≤ 836
  t : Zsqrtd (-b)
  s : Zsqrtd (-b)
  eq : t^2*s^3 = (basis.a:Zsqrtd (-b))^6 * (⟨1,h⟩ : Zsqrtd (-b))
  nt : t.norm = basis.a^3*c
  ns : s.norm = basis.a^2*d
  t_layer : Layer basis.a (star (direction basis)) t 3
  s_layer : Layer basis.a (direction basis) s 2

theorem vectors {n a b c d : ℕ} (pair : Search n a b c d) :
    Nonempty (Witness b (↑(a*b)) c d) := by
  have hb := pair.center.bpos
  have hc := pair.next.apos
  have hd := pair.next.bpos
  have he : 1 + b*(a*b)^2 = c^2*d^3 := by
    rw [← pair.next.eq,pair.center.eq]; ring
  obtain ⟨g,t,s,e,⟨ht,hs⟩,tl,sl⟩ := lift_pair (by exact_mod_cast hb : 0 < (b:ℤ))
    (by exact_mod_cast hc : 0 < (c:ℤ)) (by exact_mod_cast hd : 0 < (d:ℤ))
    (by exact_mod_cast he : 1 + (b:ℤ)*(↑(a*b):ℤ)^2 = (c:ℤ)^2*(d:ℤ)^3)
  have hcap : (b:ℤ) ≤ 524288 := by exact_mod_cast pair.kernelCap
  have hsmall : g.a ≤ 836 := by
    by_contra! hh
    have : 837 ≤ g.a := by omega
    nlinarith [g.cap]
  exact ⟨⟨g,hsmall,t,s,e,ht,hs,tl,sl⟩⟩

end Erdos364.Lattice
