import JSP300.Sieve14Tight
import JSP300.Sieve14Bridge

namespace Erdos364.Sieve.Mid
open Erdos364.Lattice Erdos364.Long


def FineRow (b : ℕ) (A X : ℤ) : Prop :=
  ∀ c d : ℕ, 0 < c → 0 < d → c^2*d^3 ≤ limit b →
    HasPair A (⟨X,1⟩ : Zsqrtd (-(b:ℤ))) c d → allowed b c d = true

def FineCensus (top : ℕ) : Prop :=
  ∀ A X C : ℤ, ∀ b : ℕ, 0 < A → A ≤ 147 → 0 ≤ X → 2*X ≤ A →
    A ≤ C → A*C-X^2 = b → 0 < b → b < top →
    Squarefree b → Primitive A X C → FineRow b A X

theorem fine_cert {b : ℕ} {A X C : ℤ} (ha : 0 < A) (hp : Primitive A X C)
    (hd : A*C-X^2 = b) {cert : Certificate (-(b:ℤ))}
    (ok : pair A (⟨X,1⟩ : Zsqrtd (-(b:ℤ))) (limit b) (allowed b) cert = true) :
    FineRow b A X := by
  intro c d hc hd' hb h
  obtain ⟨t,s,ht,hs,hnt,hns,hr⟩ := h
  have hn : (⟨X,1⟩ : Zsqrtd (-(b:ℤ))).norm = A*C := by
    rw [Zsqrtd.norm_def]
    change X*X - -(b:ℤ)*1*1 = A*C
    linear_combination -hd
  exact pair_sound ha hp hn hc hd' hb ht hs hnt hns hr ok

theorem fine_exclude {top n a b c d : ℕ} (budget14 : Budget14) (htop : top ≤ 2^14)
    (all : FineCensus top) (ht : Triple n) (s : Search n a b c d) (hb : b < top) : False := by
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
  have hA : w.A ≤ 147 := by
    have h14 : (b:ℤ) < 2^14 := by exact_mod_cast hb.trans_le htop
    have hsize := pow_le_pow_left₀ (show 0 ≤ 2*|w.X| by positivity) hX 2
    have hbig := mul_le_mul_of_nonneg_left w.order w.apos.le
    by_contra! hbad
    have h148 : (148:ℤ)^2 ≤ w.A^2 := pow_le_pow_left₀ (by decide) hbad 2
    linarith only [hdet,h14,hsize,hbig,h148]
  have hl : c^2*d^3 ≤ limit b := by
    rw [← s.next.eq]
    exact fine_bound budget14 ht s.center
  have h := all w.A |w.X| w.C b w.apos hA (abs_nonneg _) hX w.order hdet
    s.center.bpos hb s.center.sf hp c d s.next.apos s.next.bpos hl
    (Lattice.normalize w.unit ⟨w.t,w.s,w.tp,w.sp,w.nt,w.ns,w.realPart⟩)
  have hdiv : b^3 ∣ n := by rw [s.center.eq]; exact dvd_mul_left _ _
  have he : c^2*d^3-1=n := by rw [← s.next.eq]; omega
  apply candidate_exclusion n _ ht.left
  simpa [allowed,he,s.big,s.four,hdiv] using h


theorem of_old {top : ℕ} (all : Sieve.FineCensus top) : FineCensus top := by
  intro A X C b ha hA hx hX hC hd hb hu hs hp c d hc hd' hl h
  exact all A X C b ha (by omega) hx hX hC hd hb hu hs hp c d hc hd'
    (hl.trans (limit_le b)) h

theorem conditional_of_grids (cmp : Score.Comparison) (budget14 : Budget14)
    (grids : Grids) (all : FineCensus (2^14)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) := by
  intro bad
  obtain ⟨n,h⟩ := centered.mp bad
  have frame := Score.frame_of_interval (Score.interval_of_comparison cmp)
  obtain ⟨a,b,c,d,s⟩ := h.search (Score.height frame)
  exact fine_exclude budget14 le_rfl all h s (cap14_of_grids budget14 grids frame h s.center)

end Erdos364.Sieve.Mid
