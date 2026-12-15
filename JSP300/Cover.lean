import JSP300.Sectors
import JSP300.Gram

namespace Erdos364.Long
open Zsqrtd Erdos364.Lattice

variable {D a c : ℤ} {g u v t s z : Zsqrtd D}
  {fuel limit e m : ℕ} {accept : ℕ → Bool}

def test (a : ℤ) (e fuel limit : ℕ) (accept : ℕ → Bool)
    (f : Zsqrtd D → Zsqrtd D → Form) (x y : Zsqrtd D) : Bool :=
  let q := chart a e x y
  gramOK a e x y && (q.a > limit || (f x y |>.eval 1 0).natAbs != 1 || accept q.a)
    && check limit accept fuel q (f x y)

def cover (a : ℤ) (e fuel limit : ℕ) (accept : ℕ → Bool)
    (f : Zsqrtd D → Zsqrtd D → Form) (u v : Zsqrtd D) : Bool :=
  let ok := test a e fuel limit accept f
  ok u (u+v) && ok (u+v) v && ok v (-u)

theorem cover_sound {f : Zsqrtd D → Zsqrtd D → Form}
    (ha : 0 < a) (hn : g.norm = a*c) (hb : IsBasis a g e u v)
    (hc : cover a e fuel limit accept f u v = true)
    (hz : PrimitiveVector ((J a g)^e) z)
    (hval : z.norm = a^e*m) (hm : m ≤ limit)
    (hform : ∀ x y : Zsqrtd D, x ∈ (J a g)^e → y ∈ (J a g)^e →
      ∀ j k : ℤ, z = lin x y j k ∨ z = -lin x y j k → ((f x y).eval j k).natAbs = 1) :
    accept m = true := by
  obtain ⟨x,y,j,k,hs,hj,hp,he⟩ := sectors hb ha hn hz
  obtain ⟨hx,hy⟩ := Sector.mem hb.left hb.right hs
  have ho : test a e fuel limit accept f x y = true := by
    simp only [cover,Bool.and_eq_true] at hc
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hc.1.1
    · exact hc.1.2
    · exact hc.2
  simp only [test,Bool.and_eq_true] at ho
  have hq := (gram_sound ho.1.1).value ha he hval
  rw [← hq] at hm ⊢
  apply cone ho.2 _ hj hp hm (hform x y hx hy j k he)
  intro h1 h2
  simpa [h2,not_lt.mpr h1] using ho.1.2

private lemma unit_value {r : ℤ} (ha : 0 < a)
    (h : a^6*r = a^6 ∨ a^6*r = -(a^6)) : r.natAbs = 1 := by
  have he : r = 1 ∨ r = -1 := by
    rcases h with h|h
    · exact Or.inl (mul_left_cancel₀ (pow_ne_zero 6 ha.ne') (by simpa using h))
    · exact Or.inr (mul_left_cancel₀ (pow_ne_zero 6 ha.ne') (by simpa using h))
  omega

theorem quad_cover (ha : 0 < a) (hn : g.norm = a*c) (hb : IsBasis a g 3 u v)
    (hc : cover a 3 fuel limit accept (quadForm a s) u v = true)
    (ht : PrimitiveVector ((J a g)^3) t) (hs : s ∈ (J a (star g))^2)
    (hval : t.norm = a^3*m) (hm : m ≤ limit)
    (hr : (t^2*s^3).re = a^6 ∨ (t^2*s^3).re = -(a^6)) :
    accept m = true := by
  apply cover_sound ha hn hb hc ht hval hm
  intro x y hx hy j k he
  apply unit_value ha
  rw [← quadratic_form ha hn hx hy hs]
  rcases he with he|he
  · rwa [← he]
  · rwa [he,neg_sq] at hr

theorem cube_cover (ha : 0 < a) (hn : g.norm = a*c) (hb : IsBasis a (star g) 2 u v)
    (hc : cover a 2 fuel limit accept (cubeForm a t) u v = true)
    (ht : t ∈ (J a g)^3) (hs : PrimitiveVector ((J a (star g))^2) s)
    (hval : s.norm = a^2*m) (hm : m ≤ limit)
    (hr : (t^2*s^3).re = a^6 ∨ (t^2*s^3).re = -(a^6)) :
    accept m = true := by
  apply cover_sound ha (show (star g).norm = a*c by rw [norm_conj,hn]) hb hc hs hval hm
  intro x y hx hy j k he
  apply unit_value ha
  rw [← cubic_form ha hn ht hx hy]
  rcases he with he|he
  · rwa [← he]
  · rw [he,show (-lin x y j k)^3 = -(lin x y j k)^3 by ring,mul_neg,re_neg] at hr
    omega

end Erdos364.Long
