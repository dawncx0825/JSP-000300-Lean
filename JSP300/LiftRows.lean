import JSP300.LiftFast

namespace Erdos364.Lift
open Sieve

structure Job where
  b : ℕ
  T : ℕ
  H : ℕ
  g : ℕ
  m : ℕ
  C : ℕ
  L : ℕ
  f : ℕ
  k : ℕ
  p : ℕ
  q : ℕ

namespace Job
variable (J : Job)

def Row (r : ℕ) : Prop :=
  ∃ u, fast J.b J.T J.H J.g J.m J.C J.L J.f J.k J.p J.q r u = true

def Rows (i j : ℕ) : Prop := ∀ r, i ≤ r → r < j → J.Row r

def chunk (j : ℕ) : ℕ → List ℕ → Bool
  | i, [] => j ≤ i
  | i, u::us => fast J.b J.T J.H J.g J.m J.C J.L J.f J.k J.p J.q i u &&
    chunk j (i+1) us

theorem sound {i j : ℕ} {us : List ℕ} (ok : J.chunk j i us = true) : J.Rows i j := by
  intro r hi hj
  induction us generalizing i with
  | nil => simp only [chunk,decide_eq_true_eq] at ok; omega
  | cons u us ih =>
    rw [chunk,Bool.and_eq_true] at ok
    rcases hi.eq_or_lt with h|h
    · exact ⟨u,h ▸ ok.1⟩
    exact ih ok.2 h

theorem join {i j k : ℕ} (h : J.Rows i j) (g : J.Rows j k) : J.Rows i k := by
  intro r hl hu
  rcases lt_or_ge r j with hr|hr
  · exact h r hl hr
  exact g r hr hu

def valid : Bool :=
  16 ≤ J.b && 0 < J.g && 0 < J.k && J.b^3 == J.g*J.m &&
  J.H < (J.C+1)^2*(J.T+1)^3 &&
  rare J.b < (J.L+1)^2*(J.T+1)^3 &&
  gate J.b J.k J.p J.q

theorem tail_of (budget : Three.Budget) (hv : J.valid = true)
    (ok : J.Rows 0 J.b) : Tail J.b J.T J.H := by
  intro n a c d ht h1 h2 hh hd
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨hb,hg⟩,hk⟩,hm⟩,hC⟩,hL⟩,hgate⟩ := hv
  obtain ⟨hc,h4⟩ := parity h2.eq.symm ht.four
  have he : c^2*d^3=a^2*J.b^3+1 := by rw [← h1.eq,← h2.eq]
  have cap {A M : ℕ} (hM : M < (A+1)^2*(J.T+1)^3) (hu : n+1 ≤ M) : c ≤ A := by
    by_contra! hbad
    rw [h2.eq] at hu
    have hbig := Nat.mul_le_mul (Nat.pow_le_pow_left hbad 2) (Nat.pow_le_pow_left hd 3)
    exact (not_lt.mpr (hbig.trans hu)) hM
  obtain ⟨u,hu⟩ := ok _ (Nat.zero_le _) (Nat.mod_lt (c*d) h1.bpos)
  refine fast_false he h1.bpos hc h4 hd (h2.eq.symm.le.trans hh) hg hm (cap hC hh)
    ?_ hk hgate hu
  exact (congruence ht h1 h2).imp_right fun h =>
    let hG := rare_size budget ht h1 hb h.2
    ⟨h.1,cap hL hG,h2.eq.symm.le.trans hG⟩

end Job
end Erdos364.Lift
