import JSP300.Partition257
import Height14
import JSP300.SieveSquareChunk20

namespace Erdos364.Relative
open Sieve

theorem no_square : Square.NoSquare := Square.Complete.squares frame

theorem remaining (h : Erdos364.Finite.Block 2 16384) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) := by
  apply Square.conditional14 comparison budget14 no_square
  intro n a b ht f hb hu
  exact h b hb hu ht f (Mid.fine_bound budget14 ht f)

end Erdos364.Relative

#print axioms Erdos364.Relative.no_square
#print axioms Erdos364.Relative.remaining
#check Erdos364.Relative.remaining

theorem Erdos364.Relative.remaining_split
    (hl : Erdos364.Finite.Block 2 257) (hr : Erdos364.Finite.Block 258 16384) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  Erdos364.Relative.remaining (Erdos364.Finite.split257 hl hr)

#print axioms Erdos364.Relative.remaining_split
#check Erdos364.Relative.remaining_split
