import JSP300.SieveSquareTail
import JSP300.SieveBatchFilter

namespace Erdos364.Sieve.Square

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem tail409600 : Tail 409600 := by
  apply tail_of_both Batch.reject_sound
  intro i hi
  rw [show upper 409600=1 by decide +kernel] at hi
  have : i=0 := by omega
  subst i
  decide +kernel

#print axioms tail409600
#print axioms conditional

end Erdos364.Sieve.Square
