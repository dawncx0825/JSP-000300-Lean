/-
Adapted from OpenAI math d8a83e95,
OAI/NumberTheory/Beal/PrimeEstimate/Strip.lean, Apache License 2.0.
-/
import PrimePositivity
import PrimeBridge
import OAI.NumberTheory.Beal.PrimeEstimate.Disk

namespace Erdos364.Relative.AP12
open Complex Filter Metric OAI.NumberTheory.Beal.PrimeEstimate
open scoped Topology

variable {c : ℂ} {u : ℝ}

lemma disk_Ldiff (hc : 1 < c.re) : DifferentiableOn ℂ L (ball c (1/2)) :=
  fun _ hz => (L_diff (by linarith [real_disk hz])).differentiableWithinAt

lemma L_ratio_bound (h : Large u) (hc : 1 + width u ≤ c.re) (hc₂ : c.re ≤ 2)
    (hi : |c.im| ≤ 4 * height u) :
    ∀ z ∈ ball c (1/2), ‖L z‖ ≤ Real.exp (21*u) * ‖L c‖ := by
  intro z hz
  have hc' : 1 < c.re := by linarith [h.width_pos]
  have hz' : 1/2 ≤ z.re := by linarith [real_disk hz]
  have ht := h.height
  have hzsmall : ‖z‖ ≤ 7 * height u := by
    rw [← dist_zero_right]
    apply (dist_triangle z c 0).trans
    rw [dist_zero_right]
    have hn := norm_le_abs_re_add_abs_im c
    rw [abs_of_pos (show 0 < c.re by linarith)] at hn
    linarith [mem_ball.mp hz, dist_comm c z]
  have hcenter : 140 ≤ Real.exp u * ‖L c‖ := by
    have hlow : (width u)^2 / 2 ≤ ‖L c‖ := by
      have hh : (width u)^2 ≤ (c.re-1)^2 :=
        pow_le_pow_left₀ h.width_pos.le (by linarith) 2
      nlinarith [L_lower hc' hc₂]
    calc
      _ ≤ 10^24 * u^2 * ((width u)^2 / 2) := by
        have := h.pos
        unfold width
        field_simp
        norm_num
      _ ≤ _ := mul_le_mul h.big hlow (by positivity) (by positivity)
  apply (L_bound hz').trans
  calc
    _ ≤ (7 * height u) * (20 * height u) :=
      mul_le_mul hzsmall (by linarith) (by positivity) (by linarith)
    _ = (height u)^2 * 140 := by ring
    _ ≤ (height u)^2 * (Real.exp u * ‖L c‖) := by gcongr
    _ = _ := by
      rw [height, sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show 10*u + 10*u + u = 21*u by ring]

lemma T_strip (h : Large u) (hc : 1 + width u ≤ c.re) (hc₂ : c.re ≤ 2)
    (hi : |c.im| ≤ 4 * height u) :
    (T c).re ≤ 2688 * u ∧
      ∀ ρ : ℂ, dist ρ c < 1/8 → L ρ = 0 →
        (T c).re ≤ 2688 * u - (1/(c-ρ)).re := by
  have hc' : 1 < c.re := by linarith [h.width_pos]
  have hl (z) (_hz : z ∈ ball c (1/2)) (he : L z = 0) : z.re ≤ c.re :=
    le_of_not_gt fun hg => L_ne (hc'.trans hg) he
  obtain ⟨h₁,h₂⟩ := disk_lower (by norm_num) (by linarith [h.one])
    (disk_Ldiff hc') (L_ne hc') hl (L_ratio_bound h hc hc₂ hi)
  rw [T,neg_re]
  refine ⟨by linarith, ?_⟩
  intro ρ hρ he
  linarith [h₂ ρ (mem_ball.mpr (by linarith)) he]

/-- The fixed character is nonvanishing in a neighborhood of 1. -/
def Safe (u : ℝ) := ∀ z : ℂ, ‖z-1‖ < 4/u → L z ≠ 0

lemma eventually_safe : ∀ᶠ u in atTop, Safe u := by
  have h := (L_diff (s:=1) (by simp)).continuousAt.eventually_ne L_one
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [eventually_gt_atTop (4/δ)] with u hu
  intro z hz
  apply hh
  rw [dist_eq]
  have hu' : 0 < u := lt_trans (by positivity) hu
  exact hz.trans ((div_lt_iff₀ hu').mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hu))

lemma high_pole (σ t : ℝ) (hu : 0 < u) (ht : 1/u ≤ |t|) :
    ‖(⟨σ,t⟩ : ℂ) - 1‖⁻¹ ≤ u := by
  have hh : 1/u ≤ ‖(⟨σ,t⟩ : ℂ) - 1‖ :=
    ht.trans (by simpa using abs_im_le_norm ((⟨σ,t⟩ : ℂ) - 1))
  exact (inv_anti₀ (by positivity) hh).trans (by simp)

lemma L_zero_free (h : Large u) (hsafe : Safe u) {ρ : ℂ} (hr : 1 - 100 * width u ≤ ρ.re)
    (hi : |ρ.im| ≤ 2 * height u) : L ρ ≠ 0 := by
  intro he
  have hd := h.width_pos
  have hd' := h.width_le
  have hr' : ρ.re ≤ 1 := le_of_not_gt fun hh => L_ne hh he
  have ht := h.height
  let t := ρ.im
  have ht' : 1/u ≤ |t| := by
    have hn := norm_le_abs_re_add_abs_im (ρ-1)
    rw [sub_re,one_re,abs_of_nonpos (by linarith),sub_im,one_im,sub_zero] at hn
    unfold t
    have hh : 4/u ≤ ‖ρ-1‖ := le_of_not_gt fun hh => hsafe ρ hh he
    have hd'' : 100 * width u ≤ 1/u := by
      have := h.pos
      unfold width
      field_simp
      norm_num
    linarith [show 4/u = 4*(1/u) by ring]
  let σ := 1 + 1000 * width u
  have hs : 1 < σ := by unfold σ; linarith
  have hs' : 1 + width u ≤ σ := by unfold σ; linarith
  have hs₂ : σ ≤ 2 := by unfold σ; linarith
  have hpos := mixed_pos hs t
  have h₁ := (ordinary_strip h (c := ⟨σ,0⟩) hs' hs₂
    (show |(0:ℝ)| ≤ 4 * height u by rw [abs_zero]; linarith))
  have h₂ := (T_strip h (c := ⟨σ,t⟩) hs' hs₂
    (show |ρ.im| ≤ 4 * height u by linarith)).2 ρ
  have h₃ := (ordinary_strip h (c := ⟨σ,2*t⟩) hs' hs₂
    (show |2*ρ.im| ≤ 4 * height u by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith))
  have e₁ : ‖(⟨σ,0⟩ : ℂ) - 1‖⁻¹ = 1000000 * u := by
    change ‖(σ : ℂ) - 1‖⁻¹ = _
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_of_nonneg (by linarith)]
    unfold σ width
    rw [add_sub_cancel_left]
    have := h.pos
    field_simp
    ring
  have hp : 0 < σ - ρ.re := by linarith
  have hp' : σ - ρ.re ≤ 1100 * width u := by unfold σ; linarith
  have e : (⟨σ,t⟩ : ℂ) - ρ = ((σ - ρ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [t]
  have dist' : dist ρ ⟨σ,t⟩ < 1/8 := by
    rw [dist_comm,dist_eq,e,norm_real,Real.norm_of_nonneg hp.le]
    linarith
  specialize h₂ dist' he
  rw [e, ← ofReal_one, ← ofReal_div, ofReal_re] at h₂
  have hinv : 900000 * u ≤ 1 / (σ - ρ.re) := by
    refine le_trans ?_ (one_div_le_one_div_of_le hp hp')
    have := h.pos
    unfold width
    field_simp
    norm_num
  have ht₂ : 1/u ≤ |2*t| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_nonneg t]
  linarith only [hpos,h₁,h₂,h₃,e₁,hinv,h.one,high_pole σ _ h.pos ht₂]

/-- The twisted logarithmic derivative has no pole to subtract. -/
theorem T_uniform (h : Large u) (hsafe : Safe u) {z : ℂ} (hl : 1 - width u ≤ z.re)
    (hr : z.re ≤ 1 + width u) (hi : |z.im| ≤ height u) :
    DifferentiableAt ℂ T z ∧ ‖T z‖ ≤ Real.exp u := by
  have hd := h.width_pos
  have hd' := h.width_le
  have ht := h.height
  let c : ℂ := ⟨1 + width u, z.im⟩
  have hc : c.re = 1 + width u := rfl
  have hz : dist z c ≤ 2 * width u := by
    rw [dist_eq]
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re,sub_im,hc,show z.im - c.im = 0 by simp [c],
      abs_zero,add_zero,abs_of_nonpos (by linarith)]
    linarith
  have hn (w : ℂ) (hw : w ∈ ball c (8 * width u)) : L w ≠ 0 := by
    apply L_zero_free h hsafe (by linarith [real_disk hw])
    have hi' := abs_im_le_norm (w-c)
    rw [sub_im, ← dist_eq, show c.im = z.im from rfl] at hi'
    linarith [abs_sub_abs_le_abs_sub w.im z.im,mem_ball.mp hw]
  refine ⟨T_diff (by linarith) (hn z (mem_ball.mpr (by linarith))), ?_⟩
  have hsub : ball c (8*width u) ⊆ ball c (1/2) := ball_subset_ball (by linarith)
  have hb := L_ratio_bound h hc.ge (by linarith) (show |z.im| ≤ _ by linarith)
  have hL := h.pos
  have hlog := disk_free (z := z) (by positivity) (by positivity)
    ((disk_Ldiff (by linarith)).mono hsub) hn (fun w hw => hb w (hsub hw)) (by linarith)
  rw [T,norm_neg]
  refine hlog.trans (le_trans ?_ h.big)
  rw [show 16 * (21 * u) / (8 * width u) = 42000000000 * u ^ 2 by
    unfold width
    field_simp
    ring]
  linarith [one_le_pow₀ (n := 2) h.one]

end Erdos364.Relative.AP12
