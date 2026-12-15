/- Uniform-width specialization for the relative calibration. -/
import JSP300.PointRaw
import JSP300.PointBound

namespace Erdos364.CoverField
open Real NumberField Matrix ArchRoot Stability Quadratic Finset Score
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {r ζ z I q : K} {n : ℕ}

def uniformData (hr : r^2=3) (ζ : K) (x : point r q) (v : InfinitePlace (point r q)) :
    Herm2 × (Fin 12 → Vec2) :=
  letI := baseEmbedding v
  let g : K →ₐ[base r] ℂ := extendBase r
  let t := fibreRoot (q:=q) g ζ
  let l := fun τ : Fibre r q => splitLog (τ x) (t τ)
  (graph (g r) (g ζ) t (multiplier (0:ℝ) l),
    dualFlag (rootAt_sq q hr) v (g ζ))


theorem uniform_local_metric (hn : 1 < n) (hl : 27.4 ≤ log n) (hr : r^2=3)
    (hζ : ζ^2-r*ζ+1=0) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) (hI : I=2*ζ-r)
    {ε L : ℝ} (hε : 0 < ε) :
    let q := Orbit.coord r ζ z
    let k := Module.finrank (base r) (point r q)
    ∀ x : point r q, x ≠ 0 → cutoff (0:ℝ) ε < L →
    (∀ v, |rowLog n (rootAt r q) (generator r q) x v-L| < ε) →
    ∀ v : InfinitePlace (point r q),
    let d := uniformData hr ζ x v
    volumeCost d.1 ≤ scaleLog k L (0:ℝ) + 3*ε ∧
    ∀ i : Fin 12, flagCost d.1 (d.2 i) ≤ flagLog (rootAt r q) i v + (allowance n k + 3*ε) := by
  intro q k x hx hL hrow v d
  let _ := baseEmbedding v
  let g : K →ₐ[base r] ℂ := extendBase r
  let t := fibreRoot (q:=q) g ζ
  let D := (0:ℝ)
  let l := fun τ : Fibre r q => splitLog (τ x) (t τ)
  have hk : 2 ≤ k := point_lower hn hr hζ hi he
  have hk' : k ≤ 12 := point_degree hn hζ hi he hI
  have hc : Fintype.card (Fibre r q) = k := fibre_card
  have hg : (g r)^2=3 := by rw [← map_pow,hr,map_ofNat]
  have hz : (g ζ)^2-g r*g ζ+1=0 := by
    simpa only [map_pow,map_sub,map_add,map_one,map_zero,map_mul] using congrArg g hζ
  have hb := allowance_bound hn hl hk hk'
  have hf := (fibre_metric_allowance hn hr hi he hI g).2
  have hlogs (τ : Fibre r q) : |l τ-L| < ε := by
    have h := hrow (InfinitePlace.mk τ.toRingHom)
    rw [row_split hn hr hζ hi he hI g τ hx] at h
    exact h
  have hcard : 2 ≤ Fintype.card (Fibre r q) := by rwa [hc]
  have hw (i : Fibre r q) : exp (2*(L-ε)-D) ≤ multiplier D l i := by
    apply exp_le_exp.mpr
    linarith [(abs_lt.mp (hlogs i)).1]
  have hp := graph_positive (r:=g r) (ζ:=g ζ) hcard (exp_pos _) hw hb.2 hf
  obtain ⟨hj,hs⟩ := graph_cost hg hz hcard hε hL hlogs hb.1 hb.2 hf hp
  rw [hc] at hj
  refine ⟨hj,fun i => ?_⟩
  have hv : (g ζ)^2-v.embedding (rootAt r q)*g ζ+1=0 := by
    rw [baseEmbedding_root v g]; exact hz
  obtain ⟨hne,hfee⟩ := dualFlag_cost (rootAt_sq q hr) v hv i
  rw [← hfee]
  exact hs _ hne

def uniformRaw (x : point r q) (v : InfinitePlace (point r q)) : Herm2 :=
  letI := baseEmbedding v
  xi (fun τ : Fibre r q => τ x) (fun τ => τ (x*generator r q)) (0:ℝ)


set_option maxHeartbeats 400000 in
theorem uniform_raw_costs (hn : 1 < n) (hr : r^2=3)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) (hI : I=2*ζ-r) :
    let q := Orbit.coord r ζ z
    ∀ x : point r q, x ≠ 0 → ∀ v : InfinitePlace (point r q),
    let d := uniformData hr ζ x v
    volumeCost (uniformRaw x v) = volumeCost d.1 ∧
    ∀ i, flagCost (uniformRaw x v) (rawFlag hr v i) = flagCost d.1 (d.2 i) := by
  intro q x hx v d
  let _ := baseEmbedding v
  let g : K →ₐ[base r] ℂ := extendBase r
  let t := fibreRoot (q:=q) g ζ
  let P := changeBasis (g r) (g ζ)
  have hg : (g I)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  have hg' : (2*g ζ-g r)^2 = -1 := by rw [hI,map_sub,map_mul,map_ofNat] at hg; exact hg
  have ht (τ : Fibre r q) : t τ + 1 ≠ 0 :=
    Orbit.denom (Orbit.off_target hg (by omega : 0 < n) (fibreRoot_equation hn hi he hI g τ))
  have hq : (fun τ : Fibre r q => τ (x*generator r q)) =
      fun τ => τ x * Orbit.coord (g r) (g ζ) (t τ) := by
    funext τ
    rw [map_mul,(fibreRoot_spec hn hi he hI g τ).2]
  have hP : ‖P.det‖ = 1 := change_det hg'
  have hd : Pᴴ * uniformRaw x v * P = d.1 := by
    change Pᴴ * xi (fun τ : Fibre r q => τ x) (fun τ => τ (x*generator r q))
      (0:ℝ) * P = _
    rw [hq]
    have hid := change_xi (ι:=Fibre r q) (x:=fun τ => τ x) (t:=t)
      (r:=g r) (ζ:=g ζ) hg' ht (fun τ => (map_ne_zero τ).mpr hx) (0:ℝ)
    exact hid
  rw [← hd,volume_change hP]
  refine ⟨rfl,fun i => ?_⟩
  have hu : d.2 i = Pᴴ *ᵥ rawFlag hr v i := by
    change dualFlag (rootAt_sq q hr) v (g ζ) i = _
    unfold P rawFlag dualFlag
    rw [change_flag,baseEmbedding_root v g]
    rfl
  rw [hu,fee_change hP]

def uniformJ (hr : r^2=3) (ζ : K) (x : point r q) : ℝ :=
  avg (fun v => volumeCost (uniformData hr ζ x v).1)

def uniformFee (hr : r^2=3) (ζ : K) (i : FinitePlace (point r q) → Fin 12)
    (x : point r q) (w : FinitePlace (point r q)) : ℝ :=
  avg (fun v => let d := uniformData hr ζ x v; flagCost d.1 (d.2 (i w)))

theorem uniform_metric (h : Triple n) (hl : 27.4 ≤ log n) (hr : r^2=3)
    (hζ : ζ^2-r*ζ+1=0) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) (hI : I=2*ζ-r)
    (i : FinitePlace (point r (Orbit.coord r ζ z)) → Fin 12) :
    let q := Orbit.coord r ζ z
    let k := Module.finrank (base r) (point r q)
    MetricEstimate h k (rootAt r q) (generator r q) (fun x => uniformJ hr ζ x - shift (point r q)) (uniformFee hr ζ i) := by
  intro q k ε hε
  refine ⟨cutoff (0:ℝ) ε,?_⟩
  intro x L hx hL hb
  have hm := uniform_local_metric h.big hl hr hζ hi he hI hε x hx hL hb
  constructor
  · have hh := avg_le (g:=fun _ : InfinitePlace (point r q) => 0)
      (t:=scaleLog k L (0:ℝ) + 3*ε)
      (f:=fun v => volumeCost (uniformData hr ζ x v).1)
      (fun v => by rw [zero_add]; exact (hm v).1)
    have h0 : avg (fun _ : InfinitePlace (point r q) => 0) = 0 := by simp [avg]
    rw [h0,zero_add] at hh
    unfold scaleLog at hh
    change uniformJ hr ζ x - shift (point r q) ≤ _
    change uniformJ hr ζ x ≤ _ at hh
    unfold shift
    linarith only [hh]
  · intro w _
    rw [← mean_flagLog (rootAt_sq q hr) (i w)]
    exact avg_le (g:=flagLog (rootAt r q) (i w))
      (f:=fun v => flagCost (uniformData hr ζ x v).1 ((uniformData hr ζ x v).2 (i w)))
      (fun v => (hm v).2 (i w))


end
end Erdos364.CoverField
