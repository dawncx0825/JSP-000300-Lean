import Reduce64
import JSP300.PartitionForms32

namespace Erdos364
open Nat

theorem erdos_364 :
    ¬ ∃ (n : ℕ),
      Powerful n ∧
      Powerful (n + 1) ∧
      Powerful (n + 2) :=
  Relative.remaining64 (Finite.forms32 Relative.Three.budget)

end Erdos364

#check Erdos364.erdos_364
#print axioms Erdos364.erdos_364
