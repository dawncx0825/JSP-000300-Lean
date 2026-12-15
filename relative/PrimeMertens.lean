/-
Adapted from OpenAI math d8a83e95,
OAI/NumberTheory/Beal/PrimeEstimate/Main.lean, Apache License 2.0.
Partial summation is applied to twice the selected prime weights.
-/
import PrimeAsymptotic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Real Filter MeasureTheory Set
open OAI.NumberTheory.Beal.PrimeEstimate (primes mem_primes)
open scoped Topology Classical

namespace Erdos364.Relative.AP12
namespace Partial

abbrev P := Nat.Primes
def lp (p : P) := log p.val
lemma pp (p : P) : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
lemma lp_pos (p : P) : 0 < lp p := log_pos (by exact_mod_cast p.property.one_lt)

variable (S : P → Prop)
def amt (p : P) := if S p then 2 * lp p else 0
def wt (p : P) := amt S p / p.val
def th (x : ℝ) := ∑ p ∈ primes x, amt S p

lemma amt_nonneg (p : P) : 0 ≤ amt S p := by
  unfold amt
  split
  · exact mul_nonneg (by norm_num) (lp_pos p).le
  · exact le_rfl

lemma wt_nonneg (p : P) : 0 ≤ wt S p := div_nonneg (amt_nonneg S p) (pp p).le

lemma th_mono : Monotone (th S) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun _ hp => mem_primes.mpr ((mem_primes.mp hp).trans hxy)
  · exact fun p _ _ => amt_nonneg S p

lemma th_eq (x : ℝ) : th S x = doubled S x := by
  rw [th,doubled,Finset.sum_filter,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by simp [amt,lp,mul_ite]

lemma wt_eq (s : Finset P) : ∑ p ∈ s, wt S p = 2 * ∑ p ∈ s.filter S, log p.val / p.val := by
  rw [Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : S p <;> simp [wt,amt,lp,hp,mul_div_assoc]

def e (t : ℝ) := th S t * exp (-t) - 1

lemma e_ii (a b : ℝ) : IntervalIntegrable (e S) volume a b :=
  (((th_mono S).intervalIntegrable.mul_continuousOn
    (continuous_id'.neg.rexp.continuousOn)).sub intervalIntegrable_const)

def step (p : P) : ℝ → ℝ :=
  (Ici (lp p)).indicator (fun t => amt S p * exp (-t))

lemma step_integral {p : P} {x : ℝ} (hp : p ∈ primes x) :
    ∫ t in Ioc 0 x, step S p t = wt S p - amt S p * exp (-x) := by
  have hx : lp p ≤ x := mem_primes.mp hp
  have h : Ioc 0 x ∩ Ici (lp p) = Icc (lp p) x := by
    ext t
    simp only [mem_inter_iff,mem_Ioc,mem_Ici,mem_Icc]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨(lp_pos p).trans_le h.1,h.2⟩,h.1⟩⟩
  rw [step,setIntegral_indicator measurableSet_Ici,h, integral_const_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -exp (-t)) (f' := fun t => exp (-t)) _
      (continuous_id'.neg.rexp.intervalIntegrable _ _)]
  · rw [exp_neg (lp p), lp, exp_log (pp p)]
    unfold wt
    ring
  · intro t _
    simpa using! (hasDerivAt_id' t).neg.exp.neg

lemma step_sum {x t : ℝ} (ht : t ≤ x) :
    th S t * exp (-t) = ∑ p ∈ primes x, step S p t := by
  have h : primes t = (primes x).filter (fun p => lp p ≤ t) := by
    ext p
    rw [Finset.mem_filter,mem_primes,mem_primes]
    exact ⟨fun h => ⟨h.trans ht,h⟩, And.right⟩
  rw [th,h,Finset.sum_mul,Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [step]
  split
  · rw [indicator_of_mem (by assumption)]
  · rw [indicator_of_notMem (by assumption)]

lemma cum {x : ℝ} (hx : 0 ≤ x) :
    ∑ p ∈ primes x, wt S p = x + 1 + e S x + ∫ t in 0..x, e S t := by
  have he : (∫ t in 0..x, e S t) + x = (∑ p ∈ primes x, wt S p) - th S x * exp (-x) := by
    calc
      _ = ∫ t in 0..x, e S t + 1 := by
        rw [intervalIntegral.integral_add (e_ii S ..) intervalIntegrable_const]
        simp
      _ = ∫ t in Ioc 0 x, ∑ p ∈ primes x, step S p t := by
        rw [intervalIntegral.integral_of_le hx]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rw [e,sub_add_cancel,step_sum S ht.2]
      _ = _ := by
        rw [integral_finsetSum, th, Finset.sum_mul, ← Finset.sum_sub_distrib]
        · exact Finset.sum_congr rfl fun _ hp => step_integral S hp
        · exact fun p _ =>
            ((continuous_const.mul continuous_id'.neg.rexp).intervalIntegrable 0 x).1.integrable.indicator
              measurableSet_Ici
  rw [show th S x * exp (-x) = e S x + 1 by rw [e]; ring] at he
  linarith

def δ (d t : ℝ) := exp (-d * √t)
def major (d t : ℝ) := δ d t * (d / (4 * √t))

lemma delta_cont (d : ℝ) : Continuous (δ d) := by unfold δ; fun_prop

lemma majorant (ha : S = split12 ∨ S = inert12) :
    ∃ d, 0 < d ∧ ∀ᶠ t in atTop,
      0 < t ∧ |e S t| ≤ major d t ∧ |e S t| ≤ δ d t / 2 := by
  obtain ⟨c,hc,h⟩ := doubled_pnt S ha
  let d := c/2
  have hd : 0 < d := by positivity
  refine ⟨d, hd, ?_⟩
  filter_upwards [h, tendsto_sqrt_atTop.eventually (eventually_ge_atTop d),
    eventually_gt_atTop 0, tendsto_sqrt_atTop.eventually
      ((tendsto_exp_mul_div_rpow_atTop 1 d hd).eventually (eventually_ge_atTop (4/d)))]
    with t he ht ht₀ hb
  rw [rpow_one] at hb
  have he' : |e S t| ≤ major d t := by
    calc
      _ = |th S t - exp t| * exp (-t) := by
        rw [← abs_of_pos (exp_pos (-t)), ← abs_mul]
        rw [sub_mul, ← exp_add, add_neg_cancel, exp_zero,e]
      _ ≤ exp (t - c * √t) * exp (-t) :=
        mul_le_mul_of_nonneg_right (by rw [th_eq]; exact he) (by positivity)
      _ = δ d t * (1 / exp (d * √t)) := by
        rw [δ,mul_one_div,← exp_sub,← exp_add]
        dsimp [d]
        ring_nf
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        rw [div_le_div_iff₀ hd (by positivity)] at hb
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
  refine ⟨ht₀, he', he'.trans ?_⟩
  rw [major,div_eq_mul_one_div (δ d t)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma major_ii {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (d : ℝ) :
    IntervalIntegrable (major d) volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hy]
  refine (delta_cont d).continuousOn.mul (continuousOn_const.div
    (continuousOn_const.mul continuousOn_id.sqrt) (fun t ht => ?_))
  have := hx.trans_le ht.1
  positivity

lemma major_deriv (d : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => -(δ d t / 2)) (major d t) t := by
  convert! ((((hasDerivAt_sqrt ht.ne').const_mul (-d)).exp).div_const 2).neg using 1
  unfold major δ
  ring

def interval (x y : ℝ) := primes y \ primes x

lemma interval_mem {x y : ℝ} {p : P} :
    p ∈ interval x y ↔ lp p ≤ y ∧ x < lp p := by
  rw [interval,Finset.mem_sdiff,mem_primes,mem_primes,not_le]
  rfl

lemma mertens_interval (ha : S = split12 ∨ S = inert12) :
    ∃ d, 0 < d ∧ ∃ a, ∀ x y : ℝ, a ≤ x → x ≤ y →
      |(∑ p ∈ interval x y, wt S p) - (y-x)| ≤ δ d x := by
  obtain ⟨d,hd,h⟩ := majorant S ha
  obtain ⟨a,ha⟩ := eventually_atTop.1 h
  refine ⟨d,hd,a, fun x y hx hy => ?_⟩
  obtain ⟨hx₀,_,hx'⟩ := ha x hx
  have hy' := (ha y (hx.trans hy)).2.2
  have hi := intervalIntegral.norm_integral_le_of_norm_le hy (f := e S)
    (Eventually.of_forall fun t ht => (ha t (hx.trans ht.1.le)).2.1)
    (major_ii hx₀ hy d)
  rw [Real.norm_eq_abs, intervalIntegral.integral_eq_sub_of_hasDerivAt _
    (major_ii hx₀ hy d) (f := fun t => -(δ d t / 2))] at hi
  · have hs : primes x ⊆ primes y :=
      fun _ hp => mem_primes.mpr ((mem_primes.mp hp).trans hy)
    rw [interval,Finset.sum_sdiff_eq_sub hs,cum S hx₀.le,cum S (hx₀.le.trans hy),abs_le]
    have := intervalIntegral.integral_add_adjacent_intervals (e_ii S 0 x) (e_ii S x y)
    rw [abs_le] at hx' hy' hi
    constructor <;> linarith
  · rw [uIcc_of_le hy]
    exact fun t ht => major_deriv d (hx₀.trans_le ht.1)

lemma wt_mono {s t : Finset P} (h : s ⊆ t) :
    ∑ p ∈ s, wt S p ≤ ∑ p ∈ t, wt S p :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun p _ _ => wt_nonneg S p)

lemma mertens (ha : S = split12 ∨ S = inert12) :
    ∃ d, 0 < d ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ≤ y → ∀ s : Finset P,
      (∀ p, x < lp p → lp p < y → p ∈ s) →
      (∀ p ∈ s, x ≤ lp p ∧ lp p ≤ y) →
      |(∑ p ∈ s, wt S p) - (y-x)| ≤ δ d x := by
  obtain ⟨d,hd,a,h⟩ := mertens_interval S ha
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_gt_atTop a] with x hx y hy s h₁ h₂
  let W := ∑ p ∈ s, wt S p
  refine abs_le.mpr ⟨?_, ?_⟩
  · rcases hy.eq_or_lt with rfl|hy
    · rw [sub_self, sub_zero]
      exact (neg_nonpos.mpr (exp_pos _).le).trans (Finset.sum_nonneg fun p _ => wt_nonneg S p)
    have hc : Continuous (fun t => W - (t-x)) := by fun_prop
    apply ge_of_tendsto (hc.continuousWithinAt (s := Iio y) (x := y))
    filter_upwards [Ioo_mem_nhdsLT hy] with t ht
    exact (abs_le.mp (h x t hx.le ht.1.le)).1.trans (sub_le_sub (wt_mono S (by
      intro p hp
      exact h₁ p (interval_mem.mp hp).2 ((interval_mem.mp hp).1.trans_lt ht.2))) le_rfl)
  · have hc : Continuous (fun t => W - (y-t)) := by fun_prop
    apply le_of_tendsto_of_tendsto (hc.continuousWithinAt (s := Iio x) (x := x))
      (delta_cont d).continuousWithinAt
    filter_upwards [Ioo_mem_nhdsLT hx] with t ht
    have hs : s ⊆ interval t y :=
      fun p hp => interval_mem.mpr ⟨(h₂ p hp).2,ht.2.trans_le (h₂ p hp).1⟩
    exact (sub_le_sub (wt_mono S hs) le_rfl).trans
      (abs_le.mp (h t y ht.1.le (ht.2.le.trans hy))).2

end Partial

theorem primeResult (S : Nat.Primes → Prop) (ha : S = split12 ∨ S = inert12) :
    PrimeResult S where
  theta := by
    obtain ⟨c,hc,h⟩ := doubled_pnt S ha
    refine ⟨c,hc,?_⟩
    filter_upwards [h] with x hx
    unfold doubled at hx
    rw [abs_le] at hx ⊢
    constructor <;> linarith [exp_pos (x-c*√x)]
  mertens := by
    obtain ⟨d,hd,h⟩ := Partial.mertens S ha
    refine ⟨d,hd,?_⟩
    filter_upwards [h] with x hx y hy s h₁ h₂
    specialize hx y hy s h₁ h₂
    rw [Partial.wt_eq,Partial.δ,abs_le] at hx
    exact abs_le.mpr ⟨by linarith [exp_pos (-d*√x)],by linarith [exp_pos (-d*√x)]⟩

end Erdos364.Relative.AP12

namespace Erdos364.Relative

theorem split12_result : PrimeResult split12 := AP12.primeResult _ (.inl rfl)
theorem inert12_result : PrimeResult inert12 := AP12.primeResult _ (.inr rfl)

end Erdos364.Relative
