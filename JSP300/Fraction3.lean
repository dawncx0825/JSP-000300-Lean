import JSP300.Fraction3Run1
import JSP300.Fraction3Run25
import JSP300.Fraction3Run137

namespace Erdos364.Fraction.B3
open Three
theorem checked : Tail 3 524288 4951760157141521099596496896 gate3 :=
  tail (α:=ℕ) (step:=step (b:=3) 524288 4951760157141521099596496896 4294967296 96) (by decide)
    (step_sound (g:=gate3) (H:=4951760157141521099596496896) (T:=524288) (W:=4294967296) (l:=96) (by decide))
    (by rw [show Three.rows 3 524288 4951760157141521099596496896 = 248 by decide +kernel]
        exact (Certified.join rows1 (Certified.join rows25 rows137)))
#print axioms checked
end Erdos364.Fraction.B3
