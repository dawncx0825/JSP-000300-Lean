import Window12
import CompleteIntervals

namespace Erdos364.Relative

theorem remaining64 (middle : Finite.Block 32 64) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧ Nat.Powerful (n + 2) :=
  remaining12 (Finite.lowerRange Three.budget middle) (Finite.upperRange Three.budget)

end Erdos364.Relative
#check Erdos364.Relative.remaining64
#print axioms Erdos364.Relative.remaining64
