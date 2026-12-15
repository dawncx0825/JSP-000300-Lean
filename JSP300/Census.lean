import JSP300.Assemble
import JSP300.Symmetry
import JSP300.FullForm

namespace Erdos364
open Erdos364.Long Erdos364.Lattice

def allowed (b c d : ℕ) : Bool :=
  let n := c^2*d^3-1
  if 1 < n ∧ 4 ∣ n ∧ b^3 ∣ n then candidateCenters.contains n else true

def RowGoal (b : ℕ) (A X : ℤ) : Prop :=
  ∀ c d : ℕ, 0 < c → 0 < d → c^2*d^3 ≤ 2^114 / b^3 + 1 →
    HasPair A (⟨X,1⟩ : Zsqrtd (-(b:ℤ))) c d → allowed b c d = true

theorem row_cert {b : ℕ} {A X C : ℤ}
    (ha : 0 < A) (hp : Primitive A X C) (hd : A*C-X^2 = b)
    {cert : Certificate (-(b:ℤ))}
    (ok : pair A (⟨X,1⟩ : Zsqrtd (-(b:ℤ))) (2^114/b^3+1) (allowed b) cert = true) :
    RowGoal b A X := by
  intro c d hc hd' hb h
  obtain ⟨t,s,ht,hs,hnt,hns,hr⟩ := h
  have hn : (⟨X,1⟩ : Zsqrtd (-(b:ℤ))).norm = A*C := by
    rw [Zsqrtd.norm_def]
    change X*X - -(b:ℤ)*1*1 = A*C
    linear_combination -hd
  exact pair_sound ha hp hn hc hd' hb ht hs hnt hns hr ok

theorem row524147 : RowGoal 524147 719 2 := by
  intro c d hc hd hb h
  obtain ⟨t,s,ht,hs,hnt,hns,hr⟩ := h
  exact False.elim (FullForm.impossible hc hd hb ht hs hnt hns hr)

/-- The outer ranges after sign and conjugation normalization. -/
def Census : Prop :=
  ∀ A X C : ℤ, ∀ b : ℕ, 0 < A → A ≤ 836 → 0 ≤ X → 2*X ≤ A →
    A ≤ C → A*C ≤ 2^19 + X^2 → A*C-X^2 = b →
    0 < b → Squarefree b → Primitive A X C → RowGoal b A X

theorem remaining_of_census (all : Census) : Remaining := by
  intro b c d hb hc hd hsf _ _ hb' _ _ _ _ _ _ hlim hbig h4 hdiv w
  have hX : 2*|w.X| ≤ w.A := by
    have h := w.size
    rw [← abs_of_pos (by decide : (0:ℤ) < 2),← abs_mul]
    exact abs_le.mpr h
  have hdet : w.A*w.C-|w.X|^2 = b := by rw [sq_abs,w.det]
  have hcap : w.A*w.C ≤ 2^19+|w.X|^2 := by
    have : (b:ℤ) ≤ 2^19 := by exact_mod_cast hb'
    linarith only [this,hdet]
  have hp : Primitive w.A |w.X| w.C := by
    rcases le_total 0 w.X with h|h
    · rw [abs_of_nonneg h]; exact w.prim
    · rw [abs_of_nonpos h]
      obtain ⟨i,j,k,he⟩ := w.prim
      exact ⟨i,-j,k,by linarith⟩
  have h := all w.A |w.X| w.C b w.apos w.small (abs_nonneg _) hX w.order hcap hdet
    hb hsf hp c d hc hd hlim
    (Lattice.normalize w.unit ⟨w.t,w.s,w.tp,w.sp,w.nt,w.ns,w.realPart⟩)
  simpa [allowed,hbig,h4,hdiv] using h

theorem noTriple_of_comparison_and_census (cmp : Score.Comparison) (all : Census) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  noTriple_of_comparison_and_search cmp (remaining_of_census all)

end Erdos364
