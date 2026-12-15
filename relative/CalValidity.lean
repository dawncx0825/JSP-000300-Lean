/-
Adapted from OpenAI math d8a83e95 under Apache 2.0.
OAI/NumberTheory/Beal/Calibration modules: TreeValidity TreePrice.
Modified for a quadratic base and uniform packet widths.
-/
import FlatInput
import CalTree
import OAI.NumberTheory.Beal.Packet.Laws
import Mathlib.Tactic.LinearCombination

open Erdos364.Relative (absAut)
open OAI.NumberTheory.Beal.Calibration (SweepUpper SweepData)
open OAI.NumberTheory.Beal.Calibration.Tree (Frame)

/- TreePrice.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeCalibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K]
variable {s : Erdos364.Relative.Input R K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A J : Type} {l : ℕ}

namespace Run

variable (r : Run s C D g ε)

lemma q_pos : 0 < r.fam.q := lt_of_lt_of_le (g.n_pos _) r.good.q_lo

lemma denom_pos (A : Type) [Fintype A] [Nonempty A] : 0 < r.denom A :=
  mul_pos (mul_pos r.fam.angle.omega_pos (Nat.cast_pos.mpr r.q_pos)) (by positivity)

lemma width_add (n k : ℕ) :
    (r.fam.leaf (n + k)).width = (r.fam.leaf n).width + k * log D := by
  rw [r.good.width_eq, r.good.width_eq n, Nat.cast_add]; ring

lemma root_gap : -g.r (-10000) ≤ r.gap r.root := by
  rw [gap, le_sub_iff_add_le, price, le_div_iff₀ (r.denom_pos Unit)]
  have hx := r.good.launch (g.n 500000)
    (g.n_strictMono.monotone (by decide)) (g.r 11000) (g.r_pos _).le
    (g.r_strictMono.monotone (by decide))
  have hs : (r.data r.root).slots = 0 := by
    funext a
    simp [data, Frame.slots]
  rw [SweepData.test, hs, Packet.markers_zero, zero_add]
  refine Eq.trans_le ?_ hx
  simp only [root, Frame.pred_root, denom, Fintype.card_unit, Nat.cast_one]
  ring

variable [Fintype A] [DecidableEq A] [Fintype J]

/-! ### Across one width step -/

section Widen

variable (x : Node K A J)

-- Cost on width variants, with or without reserve, minus the
-- capacity budget in the former case.
private def basic (w : A → ℕ) : ℝ :=
  let P := r.fam.packet w
  C.cost (P.markers x.f.slots (g.r 200000) + P.taps x.f.mat x.f.h) / r.denom A

private def net (w : A → ℕ) : ℝ :=
  let P := r.fam.packet w
  C.cost (P.markers x.f.slots (g.r 200000) + P.taps x.f.mat x.f.h +
      P.taps x.f.mat (fun _ => g.r 500000) (D^2)) / r.denom A -
    (𝔼 a, (g.r 500000 - x.f.h a) * (finrank ℚ K * log (D^2 : ℕ)))

private lemma div_transfer {a b c d : ℝ} (hd : 0 < d) (h : a + d * c ≤ b) :
    a / d + c ≤ b / d := by
  simpa only [add_div, mul_div_cancel_left₀ _ hd.ne'] using
    (div_le_div_of_nonneg_right h hd.le)

variable [Nonempty A]

private lemma step (w : A → ℕ) (hx : x.f.Sound)
    (hh : ∀ i, x.f.h i ≤ g.r 500000) :
    r.basic x w + ((𝔼 i, x.f.h i) * finrank ℚ K * (2 * log D) - g.r (-10000)) ≤
      r.net x (fun i => w i + 1) := by
  have h := div_transfer (r.denom_pos A)
    (r.good.step w _ hx.unit x.f.slots (g.r 200000) (g.r_strictMono.monotone (by decide)) _ hh)
  rw [net, le_sub_iff_add_le, ← Finset.expect_mul, Finset.expect_sub_distrib,
    Fintype.expect_const]
  refine Eq.trans_le ?_ h
  rw [basic, Nat.cast_pow, log_pow]
  ring

private lemma div_transfer' {a b c d : ℝ} (hd : 0 < d) (h : a ≤ b + d * c) :
    a / d - c ≤ b / d := by
  rw [sub_le_iff_le_add]
  simpa only [add_div, mul_div_cancel_left₀ _ hd.ne'] using
    (div_le_div_of_nonneg_right h hd.le)

private lemma net_le_basic (w : A → ℕ) (hh : ∀ i, x.f.h i ≤ g.r 500000) :
    r.net x w ≤ r.basic x w := by
  have hD : D ≠ 0 := (Nat.zero_lt_one.trans r.one).ne'
  rw [net, basic]
  apply div_transfer' (r.denom_pos A)
  rw [denom, mul_assoc (_ * _) (Fintype.card A : ℝ), Fintype.card_mul_expect]
  exact r.width.reserve _ _ _ _ _ hh _ (pow_ne_zero _ hD)

private lemma net_lower (hx : x.f.Sound) (hh : ∀ i, x.f.h i ≤ g.r 500000)
    (i : Letter s.m) :
    r.price x + ((𝔼 a, x.f.h a) * finrank ℚ K * shift D i - 2 * g.r (-10000)) ≤
      r.net x (fun a => x.ix a + inc i) := by
  change r.basic x x.ix + _ ≤ _
  have h₁ := r.step x x.ix hx hh
  cases i with
  | inl _ =>
    refine le_trans ?_ (r.step x (fun a => x.ix a + 1) hx hh)
    simp only [shift, inc, Sum.elim_inl, Nat.cast_ofNat]
    linear_combination h₁.trans (r.net_le_basic x _ hh)
  | inr _ =>
    refine le_trans ?_ h₁
    simp only [shift, inc, Sum.elim_inr, Nat.cast_one]
    linear_combination g.r_pos (-10000)

lemma idle_lower (l : ℕ) (hx : x.f.Sound) (hh : ∀ i, x.f.h i ≤ g.r 500000) :
    r.refPrice x - Fintype.card (Letter s.m) * (2 * g.r (-10000)) ≤
      (r.snap l x).resNet C .idle (D^2) (g.r 500000) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => r.net_lower x hx hh i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← Finset.mul_sum] at h
  rw [refPrice, add_sub_assoc]
  refine h.trans (le_of_eq ?_)
  rw [State.resNet, State.cost, State.taps, State.oldMarks, State.reserve, State.resCost,
    Act.idle]
  simp only [add_zero]
  unfold State.oldSlots
  rw [r.width.slice_reserve, Finset.sum_div, Finset.expect_sum_comm,
    ← Finset.sum_sub_distrib]
  rfl

end Widen

/-! ### Prediction along an edge -/

variable {r} {x : Node K A J}

omit [Fintype J] in
lemma Valid.band_of_label (hx : r.Valid l x) (j : J) :
    ∃ t < l, (x.f.reb j).slot.band = band s g t := by
  obtain ⟨_,h,_⟩ := hx.tags
  exact ⟨_, h j⟩

omit [Fintype J] in
lemma Valid.band_len (hx : r.Valid l x) (j : J) :
    (x.f.reb j).slot.band.len = s.window.len := by
  obtain ⟨t, _, h⟩ := hx.band_of_label j
  rw [h]
  exact Band.len_scale ..

variable [Nonempty A]

private lemma slope_b (hx : r.Valid l x) :
    (𝔼 i, x.f.slope i) = (r.snap l x).b - finrank ℚ K * (4 * log D) := by
  rw [x.f.mean_slope hx.sound _ hx.band_len, State.b, State.width, State.h]
  simp only [snap, Width.Family.packet_leaf, inc, Sum.elim_inl, r.width_add,
    Finset.expect_add_distrib, Fintype.expect_const, hx.scale, ← Finset.mul_expect,
    Nat.cast_ofNat]
  ring

variable (a : Move s D)

private theorem pred_bridge [IsGalois R K] (hx : r.Valid l x) :
    Fintype.card (Letter s.m) *
      ((r.child l x a).f.pred (g.r 200000) + r.gap x) =
    r.refPrice x + a.charge (r.snap l x) := by
  rw [gap, ← add_sub_assoc, add_sub_right_comm, mul_add]
  change _ * ((x.f.tensor (a.frame (r.snap l x).band)).pred _ - x.f.pred _) + _ = _
  rw [Frame.pred_tensor, slope_b hx, a.sum_row, a.sum_slope]
  rw [refPrice, Move.charge, State.band, Band.len_scale]
  simp only [Move.frame, snap]
  split <;> ring

variable (r l x)

omit [Nonempty A] [DecidableEq A] in
private lemma price_scale_aux (z : ℝ) :
    z / r.denom A = Fintype.card (Letter s.m) * (z / r.denom (A × Letter s.m)) := by
  rw [denom, denom, Fintype.card_prod, Nat.cast_mul, ← mul_assoc,
    ← div_div _ _ (Fintype.card (Letter s.m) : ℝ), mul_div_cancel₀ _ (by positivity)]

omit [Nonempty A] in
private lemma price_child :
    (r.snap l x).cost C (a.test (r.snap l x)) =
      Fintype.card (Letter s.m) * r.price (r.child l x a) := by
  let S := r.snap l x
  have slots : (r.data (r.child l x a)).slots =
      if a.mark then S.oldSlots + S.newSlots else S.oldSlots := by
    funext i
    change (x.f.tensor (a.frame S.band)).slots i = _
    rw [Frame.slots_tensor, Move.slots]
    split
    · rfl
    · rw [add_zero]; rfl
  have test : (r.data (r.child l x a)).test = a.test S := by
    rw [SweepData.test, Move.test, slots]
    split
    · rw [Packet.markers_add]; rfl
    · rfl
  rw [State.cost, price, test]
  exact r.price_scale_aux _

omit [Nonempty A] in
private lemma price_child_erase :
    (r.snap l x).cost C ((r.snap l x).taps a.act) =
      Fintype.card (Letter s.m) * r.price (r.child l x a).erase := by
  have hs : (r.data (r.child l x a).erase).slots = 0 := by
    funext i; exact Frame.slots_erase (r.child l x a).f i
  rw [State.cost, price, SweepData.test, hs, Packet.markers_zero, zero_add]
  exact r.price_scale_aux _

private theorem child_count [IsGalois R K] (hm : a.mark = true) :
    Fintype.card (Letter s.m) *
      (𝔼 i, (((r.child l x a).f.slots i).card : ℝ)) =
    Fintype.card (Letter s.m) * (r.snap l x).h + finrank R K := by
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
  simp only [Fintype.card_mul_expect]
  simp only [child, Frame.slots_tensor, Multiset.card_add, Nat.cast_add, Finset.sum_add_distrib,
    ← Nat.cast_sum, a.count, hm, ite_true, Finset.expect_add_distrib, Fintype.expect_const]
  simp only [Nat.cast_mul, Nat.cast_id, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Finset.mul_expect]
  rfl

variable {r l x}
variable [IsGalois R K]

theorem upper_exact (hx : r.Chosen l x)
    (hy : r.Valid (l+1) (r.child l x a)) :
    (r.snap l x).cost C (a.test (r.snap l x)) ≤
      r.refPrice x + a.charge (r.snap l x) +
        Fintype.card (Letter s.m) * g.r (-2000) := by
  rw [price_child, ← pred_bridge a hx.toValid, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := hx.next _ ⟨_,_, inferInstance, inferInstance, inferInstance, inferInstance, _, hy, rfl⟩
  rw [gap, sub_le_iff_le_add'] at h
  rw [add_assoc]
  exact h

theorem bare_exact (hx : r.Chosen l x) (hm : a.mark = true)
    (hy : r.Valid (l+1) (r.child l x a))
    (hy' : r.Valid (l+1) (r.child l x a).erase)
    (hreb : ∀ j i, ((r.child l x a).f.reb j).f i ≤ g.r 12000) :
    (r.snap l x).cost C ((r.snap l x).taps a.act) ≤
      r.refPrice x + a.charge (r.snap l x) - (r.snap l x).budget +
        (Fintype.card (Letter s.m) * g.r (-2000) +
         2 * s.window.len * g.r 12000 *
           (Fintype.card (Letter s.m) * (r.snap l x).h + finrank R K)) := by
  let y := r.child l x a
  have h : r.gap y.erase ≤ _ :=
    hx.next _ ⟨_,_, inferInstance, inferInstance, inferInstance, inferInstance, y.erase, hy', rfl⟩
  rw [gap, sub_le_iff_le_add'] at h
  have hp := y.f.pred_erase (g.r 200000) _ _ s.window.len_pos.le hy.band_len hreb
  rw [price_child_erase, ← pred_bridge a hx.toValid, State.budget, ← child_count l r x a hm]
  refine le_trans (mul_le_mul_of_nonneg_left (h.trans (add_le_add hp le_rfl)) (by positivity)) ?_
  apply le_of_eq
  rw [show (r.snap l x).top = g.r 200000 from rfl]
  ring

end Run
end OAI.NumberTheory.Beal.RelativeCalibration.Tree
end

/- TreeValidity.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeCalibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K]
variable {s : Erdos364.Relative.Input R K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A J : Type} {l : ℕ}

section Moment

variable {A' : Type} [Fintype A] [Nonempty A] [Fintype A'] [Nonempty A']

private theorem mgf_product (f : A → ℝ) (h : A' → ℝ) :
    mgf g (fun i : A × A' => f i.1 + h i.2) = mgf g f * mgf g h := by
  unfold mgf
  simp only [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_add_distrib,
    Fintype.expect_const]
  simp only [add_sub_add_comm (𝔼 i, f i), mul_add, exp_add]
  simp only [← Finset.mul_expect, ← Finset.expect_mul]

lemma step_sum {i j k : ℤ} (hi : i < k) (hj : j < k) :
    g.r i + g.r j < g.r k := by
  calc g.r i + g.r j
    _ ≤ g.r (k-1) + g.r (k-1) :=
      add_le_add (g.r_strictMono.monotone (by omega)) (g.r_strictMono.monotone (by omega))
    _ < g.r k := by
      rw [← mul_two, show g.r k = g.r (k-1) * g.r 1 by rw [← g.r_add, sub_add_cancel]]
      exact (mul_lt_mul_of_pos_left (lt_trans (by norm_num) g.big) (g.r_pos _))

private theorem mgf_point {x y : ℝ} (hx : |x| ≤ g.r 1) (hy : |y| ≤ g.r 1) :
    exp (g.r (-5200) * (x-y)) ≤ g.r (-10100) + 1 + g.r (-5200) * (x-y) := by
  have h : |g.r (-5200) * (x-y)| ≤ g.r (-5200 + 2) := by
    rw [abs_mul, abs_of_pos (g.r_pos _), g.r_add (-5200) 2]
    apply mul_le_mul_of_nonneg_left _ (g.r_pos _).le
    exact (abs_sub x y).trans ((add_le_add hx hy).trans (step_sum (by decide) (by decide)).le)
  have hh := (abs_le.mp (abs_exp_sub_one_sub_id_le
    (h.trans (g.r_zero ▸ g.r_strictMono.monotone (by decide))))).2
  rw [← sq_abs] at hh
  have h2 := hh.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
  rw [g.r_pow] at h2
  rw [add_right_comm, ← sub_le_iff_le_add, ← sub_le_iff_le_add]
  exact h2.trans (g.r_strictMono.monotone (by decide))

private theorem mgf_small (f : A → ℝ) (h : ∀ i, |f i| ≤ g.r 1) :
    mgf g f ≤ exp (g.r (-10100)) := by
  have ha : |𝔼 i, f i| ≤ g.r 1 := (Finset.abs_expect_le ..).trans
    (Finset.expect_le Finset.univ_nonempty (fun i _ => h i))
  refine le_trans (Finset.expect_le_expect (fun i _ => mgf_point ha (h i))) ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
    Fintype.expect_const, Fintype.expect_const, sub_self, mul_zero, add_zero]
  exact add_one_le_exp _

omit [Nonempty A] in
theorem mgf_tail {f : A → ℝ} (hl : (l:ℝ) ≤ g.r 10000)
    (h : mgf g f ≤ exp (l * g.r (-10100))) :
    (𝔼 i, max ((𝔼 j, f j) - g.r 6000 - f i) 0) ≤ g.r (-9000000) := by
  apply le_of_mul_le_mul_left _ (g.r_pos (-5200))
  have hpt (x y : ℝ) : g.r (-5200) * max (x - g.r 6000 - y) 0 ≤
      exp (-g.r 800) * exp (g.r (-5200) * (x - y)) := by
    rw [← exp_add, mul_max_of_nonneg _ _ (g.r_pos _).le, mul_zero, sub_right_comm,
      mul_sub, ← g.r_add, neg_add_eq_sub (a := g.r 800)]
    refine max_le ?_ (exp_pos _).le
    exact le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)
  rw [Finset.mul_expect]
  refine le_trans (Finset.expect_le_expect (fun i _ => hpt _ _)) ?_
  rw [← Finset.mul_expect]
  refine le_trans (mul_le_mul_of_nonneg_left h (exp_pos _).le) ?_
  rw [← exp_add, ← g.r_add, ← le_log_iff_exp_le (g.r_pos _), g.log_r, neg_add_eq_sub]
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add, sub_eq_add_neg, ← neg_mul]
  have hlog := (log_le_sub_one_of_pos (g.r_pos 1)).trans (sub_le_self _ zero_le_one)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hl (g.r_pos _).le)
     ((mul_le_mul_of_nonneg_left hlog (by norm_num)).trans (mul_le_mul_of_nonneg_right
      ((by norm_num : _ ≤ (10:ℝ)^30).trans g.big.le) (g.r_pos 1).le))) ?_
  rw [← g.r_add, ← g.r_add]
  exact (step_sum (by decide) (by decide)).le

end Moment

namespace Run

theorem valid_root (r : Run s C D g ε) : r.Valid 0 r.root where
  level := Nat.zero_le _
  sound := Frame.sound_root ..
  ix _ := ⟨le_rfl, le_rfl⟩
  scale _ := rfl
  tags := ⟨Empty.elim, fun j => Empty.elim j, fun {j} => Empty.elim j⟩
  len _ _ := by simp [root, Frame.root]
  h _ := by simp [root, Frame.root]
  rebate j := Empty.elim j
  moment := by simp [mgf, root, Frame.root]

private theorem deviation {x y b : ℝ} (hx : |x - b| ≤ l * g.r 1)
    (hy : |y| ≤ g.r 1) : |x + y - b| ≤ (↑(l+1 : ℕ) : ℝ) * g.r 1 := by
  rw [Nat.cast_add_one, add_mul, one_mul, add_sub_right_comm]
  exact (abs_add_le ..).trans (add_le_add hx hy)

lemma ix_step {n : ℕ} (hn : n ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * l))
    {m : ℕ} (i : Letter m) :
    n + inc i ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * (l+1)) := by
  have : inc i ≤ 2 := by cases i <;> simp [inc]
  rw [Set.mem_Icc] at hn ⊢
  omega

variable {r : Run s C D g ε} {x : Node K A J}
variable [Fintype A] [DecidableEq A]

theorem Valid.erase (hx : r.Valid l x) : r.Valid l x.erase := {
  hx with
  sound := x.f.sound_erase hx.sound
  tags := ⟨Empty.elim, fun j => Empty.elim j, fun {j} => Empty.elim j⟩
  rebate := fun j => Empty.elim j }

theorem Valid.child [Fintype J] [Nonempty A] (hx : r.Valid l x)
    (hl : l < g.n 10000) {a : Move s D} (ha : a.Small g) :
    r.Valid (l+1) (r.child l x a) where
  level := hl
  sound := Frame.sound_tensor hx.sound (a.sound _)
  ix i := ix_step (hx.ix i.1) i.2
  scale i := by
    change x.f.scale i.1 + shift D i.2 = 2 * (r.fam.leaf (x.ix i.1 + inc i.2)).width
    rw [hx.scale, r.width_add, mul_add]
    rfl
  len σ i := deviation (hx.len σ i.1) (ha.len σ i.2)
  h i := deviation (hx.h i.1) (ha.h i.2)
  rebate := by
    rintro (j|j) i
    · exact deviation (hx.rebate j i.1) (ha.h i.2)
    · exact deviation (hx.h i.1) ha.rebate
  moment := by
    change mgf g (fun i : A × Letter s.m => x.f.h i.1 + a.act.h i.2) ≤ _
    rw [mgf_product, Nat.cast_add_one, add_mul, one_mul, exp_add]
    exact mul_le_mul hx.moment (mgf_small _ ha.h)
      (Finset.expect_nonneg (fun _ _ => (exp_pos _).le)) (exp_pos _).le
  tags := by
    obtain ⟨tag,hb,hi⟩ := hx.tags
    refine ⟨Sum.elim tag (fun _ => l), ?_, ?_⟩
    · rintro (j|j)
      · exact ⟨(hb j).1.trans (Nat.lt_succ_self _), (hb j).2⟩
      · exact ⟨Nat.lt_succ_self _, rfl⟩
    · rintro (j|j) (k|k) h
      · exact congrArg Sum.inl (hi h)
      · exact ((hb j).1.ne (congrArg Prod.fst h)).elim
      · exact ((hb k).1.ne (congrArg Prod.fst h.symm)).elim
      · apply congrArg Sum.inr
        have h' : absAut j = absAut k := congrArg Prod.snd h
        ext z
        exact DFunLike.congr_fun h' z

end Run
end OAI.NumberTheory.Beal.RelativeCalibration.Tree
end

