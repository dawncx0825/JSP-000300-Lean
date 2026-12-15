import JSP300.PointMetric
import JSP300.GraphInvariant

namespace Erdos364.CoverField
open NumberField ArchRoot Matrix Quadratic
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {r ζ z I q : K} {n : ℕ}

def rawAt (x : point r q) (v : InfinitePlace (point r q)) : Herm2 :=
  letI := baseEmbedding v
  xi (fun τ : Fibre r q => τ x) (fun τ => τ (x*generator r q)) (shift (point r q))

def rawFlag (hr : r^2=3) (v : InfinitePlace (point r q)) (i : Fin 12) : Vec2 :=
  let f := v.embedding.comp (embed (rootAt_sq q hr))
  star ![f (basis i).x, f (basis i).y]

set_option maxHeartbeats 400000 in
theorem raw_costs (hn : 1 < n) (hr : r^2=3)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) (hI : I=2*ζ-r) :
    let q := Orbit.coord r ζ z
    ∀ x : point r q, x ≠ 0 → ∀ v : InfinitePlace (point r q),
    let d := dataAt hr ζ x v
    volumeCost (rawAt x v) = volumeCost d.1 ∧
    ∀ i, flagCost (rawAt x v) (rawFlag hr v i) = flagCost d.1 (d.2 i) := by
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
  have hd : Pᴴ * rawAt x v * P = d.1 := by
    change Pᴴ * xi (fun τ : Fibre r q => τ x) (fun τ => τ (x*generator r q))
      (shift (point r q)) * P = _
    rw [hq]
    have hid := change_xi (ι:=Fibre r q) (x:=fun τ => τ x) (t:=t)
      (r:=g r) (ζ:=g ζ) hg' ht (fun τ => (map_ne_zero τ).mpr hx) (shift (point r q))
    exact hid
  rw [← hd,volume_change hP]
  refine ⟨rfl,fun i => ?_⟩
  have hu : d.2 i = Pᴴ *ᵥ rawFlag hr v i := by
    change dualFlag (rootAt_sq q hr) v (g ζ) i = _
    unfold P rawFlag dualFlag
    rw [change_flag,baseEmbedding_root v g]
    rfl
  rw [hu,fee_change hP]

end
end Erdos364.CoverField
