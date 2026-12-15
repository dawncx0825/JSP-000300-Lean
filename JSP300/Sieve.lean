import JSP300.Census
import JSP300.SieveRange

namespace Erdos364.Sieve
open Erdos364.Lattice

/-- Scope of the remaining search after the arithmetic and score sieves. -/
def FilteredCensus (top : ℕ) : Prop :=
  ∀ A X C : ℤ, ∀ b : ℕ, 0 < A → A ≤ 836 → 0 ≤ X → 2*X ≤ A →
    A ≤ C → A*C-X^2 = b → 0 < b → b < top → (82944 ≤ b → ¬3 ∣ b) →
    Squarefree b → Primitive A X C → RowGoal b A X

theorem exclude {top n a b c d : ℕ} (all : FilteredCensus top)
    (ht : Triple n) (s : Search n a b c d)
    (hb : b < top) (h3 : 82944 ≤ b → ¬ 3 ∣ n) : False := by
  obtain ⟨w⟩ := toVectorCase s
  have hX : 2*|w.X| ≤ w.A := by
    have h := w.size
    rw [← abs_of_pos (by decide : (0:ℤ) < 2),← abs_mul]
    exact abs_le.mpr h
  have hdet : w.A*w.C-|w.X|^2 = b := by rw [sq_abs,w.det]
  have hp : Primitive w.A |w.X| w.C := by
    rcases le_total 0 w.X with h|h
    · rw [abs_of_nonneg h]; exact w.prim
    · rw [abs_of_nonpos h]
      obtain ⟨i,j,k,he⟩ := w.prim
      exact ⟨i,-j,k,by linarith⟩
  have h3' : 82944 ≤ b → ¬ 3 ∣ b := by
    intro hl hdiv
    apply h3 hl
    rw [s.center.eq]
    exact dvd_mul_of_dvd_right (dvd_pow hdiv (by decide : 3 ≠ 0)) _
  have h := all w.A |w.X| w.C b w.apos w.small (abs_nonneg _) hX w.order hdet
    s.center.bpos hb h3' s.center.sf hp c d s.next.apos s.next.bpos s.limit
    (Lattice.normalize w.unit ⟨w.t,w.s,w.tp,w.sp,w.nt,w.ns,w.realPart⟩)
  have hdiv : b^3 ∣ n := by rw [s.center.eq]; exact dvd_mul_left _ _
  have he : c^2*d^3-1=n := by rw [← s.next.eq]; omega
  apply candidate_exclusion n _ ht.left
  simpa [allowed,he,s.big,s.four,hdiv] using h

theorem conditional (cmp : Score.Comparison) (all : FilteredCensus 147456) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) := by
  intro bad
  obtain ⟨n,h⟩ := centered.mp bad
  have frame := Score.frame_of_interval (Score.interval_of_comparison cmp)
  obtain ⟨a,b,c,d,s⟩ := h.search (Score.height frame)
  obtain ⟨hb,h3,_⟩ := window frame h s.center
  exact exclude all h s hb h3

end Erdos364.Sieve
