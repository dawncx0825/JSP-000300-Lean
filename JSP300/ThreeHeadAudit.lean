import JSP300.ThreeHead
import JSP300.ThreeBridge

namespace Erdos364.Three
open Sieve.Approx.Band.ThreeHead

variable {n a c d : ℕ}

theorem finish_two (hb : Budget) (tail : Tail 2 (2^22) (2^105) gate)
    (h : Triple n) (f : Rep n a 2) (u : Rep (n+1) c d) : False :=
  exclude_two hb (by decide) head2 tail h f u

theorem finish_three (hb : Budget) (tail : Tail 3 (2^19) (2^92) gate3)
    (h : Triple n) (f : Rep n a 3) (u : Rep (n+1) c d) : False :=
  exclude_three hb (by decide) head3 tail h f u

#print axioms head2
#print axioms head3
#print axioms principal
#print axioms Principal.orient
#print axioms certified
#print axioms Certified.join
#print axioms tail
#print axioms finish_two
#print axioms finish_three

end Erdos364.Three
