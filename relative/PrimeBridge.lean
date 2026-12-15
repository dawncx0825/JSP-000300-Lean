module
public import OAI.NumberTheory.Beal.PrimeEstimate.Right
public import OAI.NumberTheory.Beal.PrimeEstimate.Contour
import all OAI.NumberTheory.Beal.PrimeEstimate.Strip
import all OAI.NumberTheory.Beal.PrimeEstimate.Desmooth

namespace Erdos364.Relative.AP12
open Complex Filter Metric OAI.NumberTheory.Beal.PrimeEstimate

public lemma real_disk {c z : ℂ} {r : ℝ} (hz : z ∈ ball c r) : c.re - r < z.re :=
  disk_re hz

public lemma ordinary_strip {c : ℂ} {t : ℝ} (h : Large t) (hc : 1 + width t ≤ c.re)
    (hc₂ : c.re ≤ 2) (hi : |c.im| ≤ 4 * height t) :
    (W c).re ≤ ‖c-1‖⁻¹ + 2688*t :=
  (W_strip h hc hc₂ hi).1

public lemma ordinary_psi {x t : ℝ} (h : Large t) (hx : x = 10^12 * t^2) :
    |error x| ≤ 3 * Real.exp (x - 2*t) :=
  psi_estimate h hx

end Erdos364.Relative.AP12
