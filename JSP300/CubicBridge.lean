import JSP300.CubicTail

namespace Erdos364.Lift

def lanes (b T H g m C f : ℕ) : ℕ → List ℕ → Bool
  | r, [] => b ≤ r
  | r, u::us => lane b T H g m C f r u && lanes b T H g m C f (r+1) us

theorem extract {b T H g m C f r : ℕ} {us : List ℕ}
    (ok : lanes b T H g m C f r us = true) {s : ℕ} (hs : r ≤ s) (hb : s < b) :
    ∃ u : ℕ, lane b T H g m C f s u = true := by
  induction us generalizing r with
  | nil => simp only [lanes,decide_eq_true_eq] at ok; omega
  | cons u us ih =>
    simp only [lanes,Bool.and_eq_true] at ok
    rcases hs.eq_or_lt with h|h
    · exact ⟨u,h ▸ ok.1⟩
    exact ih ok.2 h

theorem parity {n c d : ℕ} (hn : c^2*d^3=n+1) (h4 : 4 ∣ n) :
    c%2 ≠ 0 ∧ d%4=1 := by
  have aux : ∀ x y : Fin 4, (x.val^2*y.val^3)%4=1 → x.val%2≠0 ∧ y.val=1 := by
    decide +kernel
  have h := aux ⟨c%4,by omega⟩ ⟨d%4,by omega⟩
  have he : (c%4)^2*(d%4)^3%4=(n+1)%4 := by
    rw [← hn,Nat.mul_mod,Nat.mul_mod (c^2),← Nat.pow_mod,← Nat.pow_mod]
  dsimp only at h
  rw [he] at h
  specialize h (by omega)
  omega

def Tail (b T H : ℕ) : Prop :=
  ∀ {n a c d : ℕ}, Triple n → Rep n a b → Rep (n+1) c d → n+1 ≤ H → T < d → False

theorem tail {b T H g m C f : ℕ} {us : List ℕ}
    (hg : 0 < g) (hm : b^3 = g*m) (hC : H < (C+1)^2*(T+1)^3)
    (ok : lanes b T H g m C f 0 us = true) : Tail b T H := by
  intro n a c d ht h1 h2 hh hd
  obtain ⟨hc,h4⟩ := parity h2.eq.symm ht.four
  have he : c^2*d^3=a^2*b^3+1 := by rw [← h1.eq,← h2.eq]
  rw [h2.eq] at hh
  have hle : c ≤ C := by
    by_contra! hbad
    have hbig := Nat.mul_le_mul (Nat.pow_le_pow_left hbad 2) (Nat.pow_le_pow_left hd 3)
    exact (not_lt.mpr (hbig.trans hh)) hC
  obtain ⟨u,hu⟩ := extract ok (Nat.zero_le _) (Nat.mod_lt (c*d) h1.bpos)
  exact lane_false he h1.bpos hc h4 hd hh hg hm hle hu

end Erdos364.Lift
