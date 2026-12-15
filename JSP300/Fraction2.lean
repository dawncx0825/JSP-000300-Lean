import JSP300.Fraction2Run1
import JSP300.Fraction2Run81
import JSP300.Fraction2Run161
import JSP300.Fraction2Run241
import JSP300.Fraction2Run321
import JSP300.Fraction2Run401
import JSP300.Fraction2Run481
import JSP300.Fraction2Run561

namespace Erdos364.Fraction.B2
open Three
theorem checked : Tail 2 4194304 40564819207303340847894502572032 gate :=
  tail (α:=ℕ) (step:=step (b:=2) 4194304 40564819207303340847894502572032 4294967296 96) (by decide)
    (step_sound (g:=gate) (H:=40564819207303340847894502572032) (T:=4194304) (W:=4294967296) (l:=96) (by decide))
    (by rw [show Three.rows 2 4194304 40564819207303340847894502572032 = 608 by decide +kernel]
        exact (Certified.join (Certified.join (Certified.join rows1 rows81) (Certified.join rows161 rows241)) (Certified.join (Certified.join rows321 rows401) (Certified.join rows481 rows561))))
#print axioms checked
end Erdos364.Fraction.B2
