import JSP300.FractionTree

namespace Erdos364.Fraction
open Long Zsqrtd Erdos364.Lattice

variable {D a c : ℤ} {t s g u v : Zsqrtd D}
  {T M W l d w z : ℕ}

def face (a : ℤ) (T M W l : ℕ) (t x y : Zsqrtd D) (w : ℕ) : Option ℕ :=
  let q := Long.chart a 2 x y
  if gramOK a 2 x y && q.a ≤ T then
    sector T M W l q (cubeForm a t x y) w
  else none

def sweep (a : ℤ) (T M W l : ℕ) (t u v : Zsqrtd D) (w : ℕ) : Option ℕ :=
  let run := face a T M W l t
  (run u (u+v) w).bind fun w' => (run (u+v) v w').bind (run v (-u))

theorem sweep_sound (ha : 0 < a) (hn : g.norm = a*c) (hb : IsBasis a (star g) 2 u v)
    (ht : t ∈ (J a g)^3) (hs : PrimitiveVector ((J a (star g))^2) s)
    (hv : s.norm = a^2*d) (hl : T < d) (hu : d ≤ M)
    (hr : (t^2*s^3).re = a^6 ∨ (t^2*s^3).re = -(a^6))
    (ok : sweep a T M W l t u v w = some z) : False := by
  obtain ⟨x,y,j,k,hsec,hj,hp,he⟩ :=
    sectors hb ha (show (star g).norm = a*c by rw [norm_conj,hn]) hs
  obtain ⟨hx,hy⟩ := Sector.mem hb.left hb.right hsec
  obtain ⟨w',z',h⟩ : ∃ w' z', face a T M W l t x y w' = some z' := by
    obtain ⟨i,h1,h2⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨i',h2,h3⟩ := Option.bind_eq_some_iff.mp h2
    rcases hsec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,_,h1⟩
    · exact ⟨_,_,h2⟩
    · exact ⟨_,_,h3⟩
  simp only [face] at h
  split at h
  · rename_i hq
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hq
    have eq := (gram_sound hq.1).value ha he hv
    rw [← eq] at hl hu
    have hk : 0 < k := by
      by_contra! h0
      have hz : k = 0 := by omega
      rw [hz,Nat.coprime_zero_right] at hp
      simp [Norm.eval,hp,hz] at hl
      exact hl.not_ge hq.2
    apply sector_sound hj hk hp hl hu _ h
    have h1 : a^6 * (cubeForm a t x y).eval j k = a^6 ∨
        a^6 * (cubeForm a t x y).eval j k = -(a^6) := by
      rw [← cubic_form ha hn ht hx hy]
      rcases he with he|he
      · rwa [← he]
      · rw [he,show (-lin x y j k)^3 = -(lin x y j k)^3 by ring,mul_neg,re_neg] at hr
        omega
    rcases h1 with h1|h1
    · have hw : (cubeForm a t x y).eval j k = 1 :=
        mul_left_cancel₀ (pow_ne_zero 6 ha.ne') (by simpa using h1)
      rw [hw]; rfl
    · have hw : (cubeForm a t x y).eval j k = -1 :=
        mul_left_cancel₀ (pow_ne_zero 6 ha.ne') (by simpa using h1)
      rw [hw]; rfl
  contradiction

end Erdos364.Fraction

#print axioms Erdos364.Fraction.sweep_sound
