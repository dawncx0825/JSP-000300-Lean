import ThreeAdmits
import ThreePrice
import SharpHeight
import JSP300.ThreeBudget

namespace Erdos364.Relative.Three
open NumberField Real OAI.NumberTheory.Transcendence.Arith ArchRoot CoverField Matrix
open Stability Quadratic OAI.NumberTheory.Beal.RelativeBound OAI.NumberTheory.Beal.Weighted
open scoped Classical
noncomputable section

def θ (n : ℕ) : ℝ :=
  OAI.NumberTheory.Beal.Spectral.theta band -
    if 27 ∣ (n-1)*(n+1) then log 3/8 else 0

def Index : Prop :=
  ∀ n : ℕ, Triple n → 27.4 ≤ log n → ∃ (k : ℕ) (W : ℝ), 2 ≤ k ∧ k ≤ 12 ∧
    W ≤ 2/√3*log n ∧
    Score.total n ≤ (7/√3)*(2*Score.splitHeight n + log ((k:ℝ)/2) + log 8 + log 12 +
      4*θ n) + 2*ArchRoot.allowance n k*W

def Rows : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {n : ℕ} (h : Triple n), 27.4 ≤ log n →
  ∀ {r ζ I z : K} (hr : r^2=3), ζ^2-r*ζ+1=0 → I^2 = -1 →
    z^12-1=2*I*n*z^6 → I=2*ζ-r →
  let q := Orbit.coord r ζ z
  let E := point r q
  IsGalois ℚ E → IsTotallyComplex E → Module.finrank ℚ (base r) = 2 →
  2 ≤ Module.finrank (base r) E →
  ∀ i : FinitePlace E → Fin 12,
    (∀ v, projected (rootAt_sq q hr) (generator r q) n v (i v)) →
    9.69 < rho (active E n h.big) (weight n) i →
    RowInequality h (generator r q) (fun x => uniformJ hr ζ x - shift E + 4*θ n - 4*Score.theta) (uniformFee hr ζ i)

theorem rows (spec : ExactInput) : Rows := by
  intro K _ _ _ _ n h hl r ζ I z hr hζ hi he hI q E hg hc hF hk i hp hs a ha ha' hb s hsup
  let _ : IsGalois ℚ E := hg
  let _ : IsTotallyComplex E := hc
  let _ : IsGalois (base r) E := IsGalois.tower_top_of_isGalois ℚ (base r) E
  have h3 := integralRad_sq hr
  obtain ⟨A,hf,hx,hy,hM⟩ := make_uniform (F:=base r) (E:=E) (K:=K)
    (q:=generator r q) h h3 hF hk hζ i
      (fun v => localFlag_fits (q:=generator r q) h h3 i v hζ hi he rfl (hp _)
        (x:=![a,a*generator r q]) ha rfl) hs ha ha' hb (rank_row hk ha)
  have hα (v : FinPlace E) (hv : v.mathlib ∈ active E n h.big) :
      (A.flag v).α E 0 = embed (rootAt_sq q hr) (basis (i v.mathlib)).x ∧
      (A.flag v).α E 1 = embed (rootAt_sq q hr) (basis (i v.mathlib)).y := by
    rw [hf]
    exact localFlag_alpha h h3 (generator r q) i v hv (rootAt_sq q hr)
  obtain ⟨hj,hS⟩ := uniform_point_cost h hr hi he hI a ha i A hM hα
  have hA : A.AtBound (θ n) := by
    unfold θ
    split
    · rename_i h27
      have hadd := admits (q:=generator r q) h h27 h3 i hζ hi he rfl A hf ha hx hy
      exact at_bound h h27 h3 _ i A hf hadd (exact_flat _ (spec (patch A hadd)))
    · rw [sub_zero]; exact exact_flat A (spec A)
  have hcost := transfer_at h h3 (generator r q) i A hf a hx hy _ _ hj hS s hsup
    hA
  linarith only [hcost]

theorem index (spec : ExactInput) : Index := by
  intro n h hl
  obtain ⟨K,f,nf,hg,hc,r,ζ,I,z,hr,hζ,hi,he,hI⟩ := exists_complex n
  let q := Orbit.coord r ζ z
  let E := point r q
  have hn := h.big
  have hk := point_lower hn hr hζ hi he
  have hk' := point_degree hn hζ hi he hI
  have hg' := point_galois (by omega : 0 < n) hr hζ hi he hI
  have hc' := point_complex hn hr hζ hi he
  obtain ⟨i,hp,_,hw,hs,_⟩ := projected_ready (q:=generator r q) h hl
    (rootAt_sq q hr) hr hζ hi he rfl rfl
  obtain ⟨hu,hint⟩ := generator_form hn hr hζ hi he
  refine ⟨Module.finrank (base r) E,totalWeight E n h.big,hk,hk',hw,?_⟩
  exact sharp_limit (θ n) h (rootAt_sq q hr) hu hint
    (rows spec h hl hr hζ hi he hI hg' hc' (base_degree hr) hk i hp hs)
    (uniform_metric h hl hr hζ hi he hI i)



open Score Erdos364.Three

theorem upper {n : ℕ} (idx : Index) (h : Triple n) (hl : 27.4 ≤ log n) :
    total n + rebate n ≤ 0.673576*log n + 10.1155 := by
  obtain ⟨k,W,hk,hk',hw,he⟩ := idx n h hl
  have hR : (7:ℝ) / √3 ≤ 4.041452 := by
    rw [div_le_iff₀ (by positivity)]
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    have hh : 1.7320508 ≤ √3 := by nlinarith [root_bounds.1]
    linarith
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
  have h72 : log 6 + log 12 = 3*log 2 + 2*log 3 := by
    rw [← log_mul (by norm_num) (by norm_num),show (6:ℝ)*12 = 8*3^2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),Real.log_pow, h8]; norm_num
  have hpos : (0:ℝ) ≤ 7/√3 := by positivity
  have hu : total n ≤ (7/√3) * ((log n + log 2)/6 + 0.00009 + (log 6 + log 12)
      + log 8 + 4*θ n) := by
    linarith only [he,ArchRoot.allowance_cost h.big hl hk hk' hw,
      mul_le_mul_of_nonneg_left (split_bound h.big hl) hpos]
  rw [h72,h8,θ] at hu
  have htu := mul_le_mul_of_nonneg_left sharp_theta hpos
  unfold rebate
  split_ifs at hu ⊢
  · have h1 := mul_le_mul_of_nonneg_right hR (show 0 ≤
        (log n + log 2)/6 + 0.00009 + (3*log 2 + 2*log 3) + 3*log 2 + 4*(-0.9922-log 3/8)
        by linarith [log_two_gt_d9,log_three_gt_d9])
    linarith [log_two_lt_d9,log_three_lt_d9]
  · have h1 := mul_le_mul_of_nonneg_right hR (show 0 ≤
        (log n + log 2)/6 + 0.00009 + (3*log 2 + 2*log 3) + 3*log 2 + 4*(-0.9922)
        by linarith [log_two_gt_d9,log_three_gt_d9])
    linarith [log_two_lt_d9,log_three_lt_d9]

theorem budget : Budget := by
  intro n a b h f hl
  have hpa := f.apos
  have hpb := f.bpos
  have hn : log n = 2*log a + 3*log b := by
    rw [f.eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
      log_pow,log_pow]; norm_num
  have idx := index (target_of_primes split12_result inert12_result)
  linarith only [hn,Sieve.lower_sieve h f,upper idx h hl]

end
end Erdos364.Relative.Three
