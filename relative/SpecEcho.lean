/-
Adapted from OpenAI math d8a83e95 under Apache 2.0.
OAI/NumberTheory/Beal/SpectralBound modules: PrimeErrors.
Modified for a quadratic base and uniform packet widths.
-/
import RelativePrime
import OAI.NumberTheory.Beal.SpectralBound.PrimeErrors


noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.RelativeEcho
open Real Filter Echo Erdos364.Relative
open scoped Classical
def Clear (S : Nat.Primes → Prop) (u ε : ℝ) : Prop :=
  ∀ x y : ℝ, u ≤ x → x ≤ y →
    |(∑ p ∈ (primes x y).filter S, log p.val / p.val) - (y-x)/2| ≤ ε

theorem eventually_clear {S : Nat.Primes → Prop} (hp : PrimeResult S) :
    ∃ c > 0, ∀ᶠ u : ℝ in atTop, ∀ ε ≥ exp (-c * √u), Clear S u ε := by
  obtain ⟨c,hc,h⟩ := hp.mertens
  refine ⟨c,hc, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.mpr h] with u hu ε he x y hx hxy
  refine (hu x hx y hxy _
    (fun _ a b => mem_primes.mpr ⟨a.le,b⟩)
    (fun _ h => ⟨(mem_primes.mp h).1, (mem_primes.mp h).2.le⟩)).trans ?_
  exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sqrt_le_sqrt hx)
    (neg_nonpos.mpr hc.le))).trans he

variable {S : Nat.Primes → Prop} {u w ε : ℝ} (D : Band)

private theorem mem_log {E : Band} (p : Nat.Primes) {κ t : ℝ} (hk : 0 < κ) (ht : 0 < t) :
    p.val * (κ*t) ∈ E ↔
      log E.lo - (log κ + log t) ≤ log p.val ∧ log p.val < log E.hi - (log κ + log t) := by
  have hx := mul_pos (p_pos p) (mul_pos hk ht)
  rw [Band.mem_iff, ← log_le_log_iff E.pos hx, ← log_lt_log_iff hx E.hi_pos,
    log_mul (p_pos p).ne' (mul_pos hk ht).ne', log_mul hk.ne' ht.ne',
    sub_le_iff_le_add, lt_sub_iff_add_lt]

theorem Clear.sum_amount (h : Clear S u ε) {κ : ℝ} (hk : 0 < κ) (E : Band)
    (hlo : u ≤ log (E.lo/κ) - log D.hi)
    (hhi : log (E.lo/κ) - log D.lo + E.len ≤ w) :
    (E.len/2 - ε) * (2 * D.width) ≤ ∑ p ∈ (primes u w).filter S, amount D κ E p := by
  apply Echo.sum_amount D hk
  intro t ht
  let x := log E.lo - (log κ + log t)
  let y := log E.hi - (log κ + log t)
  have he : y-x = E.len := by rw [E.len_eq]; dsimp [x,y]; ring
  have ht0 := D.mem_pos ht
  rw [log_div E.pos.ne' hk.ne'] at hlo hhi
  rw [E.len_eq] at hhi
  have hx : u ≤ x := by dsimp [x]; linarith [log_le_log ht0 ht.2.le]
  have hy : y ≤ w := by dsimp [y]; linarith [log_le_log D.pos ht.1]
  rw [show (((primes u w).filter S).filter (fun p => p.val * (κ*t) ∈ E)) = (primes x y).filter S by
    ext p
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, mem_log p hk ht0, mem_primes, mem_primes]
    exact ⟨fun H => ⟨H.2,H.1.2⟩, fun H => ⟨⟨⟨hx.trans H.1.1, H.1.2.trans_le hy⟩,H.2⟩,H.1⟩⟩, ← he]
  have hxy : x ≤ y := sub_nonneg.mp (he.ge.trans' E.len_pos.le)
  apply sub_le_comm.mp
  exact le_of_abs_le (by rw [abs_sub_comm]; exact h x y hx hxy)


end OAI.NumberTheory.Beal.RelativeEcho
end
