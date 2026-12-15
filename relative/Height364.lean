import PrimeMertens
import UniformSpectral
import UniformBridge

namespace Erdos364.Relative

theorem uniform : FlatInequality :=
  uniform_of_primes split12_result inert12_result

theorem comparison : Score.Comparison :=
  ArchRoot.comparison_of_index (CoverField.index_of_uniform (uniform_bridge uniform))

theorem frame : Score.FrameEstimate :=
  Score.frame_of_interval (Score.interval_of_comparison comparison)

theorem height_bound : HeightBound :=
  Score.height frame

theorem conditional_finite (hc : Sieve.FineCensus 32736) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  uniform_conditional uniform hc

end Erdos364.Relative
