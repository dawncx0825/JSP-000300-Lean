import JSP300.Partition
import JSP300.LiftRun3500
import JSP300.SieveHeads3500

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block3500 (budget : Three.Budget) : Block 3500 3600 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads3500.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=3500) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3501) (by decide) (by decide) ht hf hh
  · exact Lift.B3502.checked budget ht hf hs hh hd
  · exact Lift.B3503.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3504) (by decide) (by decide) ht hf hh
  · exact Lift.B3505.checked budget ht hf hs hh hd
  · exact Lift.B3506.checked budget ht hf hs hh hd
  · exact Lift.B3507.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3508) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=11) (b:=3509) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3510) (by decide) (by decide) ht hf hh
  · exact Lift.B3511.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3512) (by decide) (by decide) ht hf hh
  · exact Lift.B3513.checked budget ht hf hs hh hd
  · exact Lift.B3514.checked budget ht hf hs hh hd
  · exact Lift.B3515.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3516) (by decide) (by decide) ht hf hh
  · exact Lift.B3517.checked budget ht hf hs hh hd
  · exact Lift.B3518.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3519) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3520) (by decide) (by decide) ht hf hh
  · exact Lift.B3521.checked budget ht hf hs hh hd
  · exact Lift.B3522.checked budget ht hf hs hh hd
  · exact Lift.B3523.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3524) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=3525) (by decide) (by decide) ht hf hh
  · exact Lift.B3526.checked budget ht hf hs hh hd
  · exact Lift.B3527.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3528) (by decide) (by decide) ht hf hh
  · exact Lift.B3529.checked budget ht hf hs hh hd
  · exact Lift.B3530.checked budget ht hf hs hh hd
  · exact Lift.B3531.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3532) (by decide) (by decide) ht hf hh
  · exact Lift.B3533.checked budget ht hf hs hh hd
  · exact Lift.B3534.checked budget ht hf hs hh hd
  · exact Lift.B3535.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3536) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3537) (by decide) (by decide) ht hf hh
  · exact Lift.B3538.checked budget ht hf hs hh hd
  · exact Lift.B3539.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3540) (by decide) (by decide) ht hf hh
  · exact Lift.B3541.checked budget ht hf hs hh hd
  · exact Lift.B3542.checked budget ht hf hs hh hd
  · exact Lift.B3543.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3544) (by decide) (by decide) ht hf hh
  · exact Lift.B3545.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3546) (by decide) (by decide) ht hf hh
  · exact Lift.B3547.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3548) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=13) (b:=3549) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=3550) (by decide) (by decide) ht hf hh
  · exact Lift.B3551.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3552) (by decide) (by decide) ht hf hh
  · exact Lift.B3553.checked budget ht hf hs hh hd
  · exact Lift.B3554.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3555) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3556) (by decide) (by decide) ht hf hh
  · exact Lift.B3557.checked budget ht hf hs hh hd
  · exact Lift.B3558.checked budget ht hf hs hh hd
  · exact Lift.B3559.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3560) (by decide) (by decide) ht hf hh
  · exact Lift.B3561.checked budget ht hf hs hh hd
  · exact Lift.B3562.checked budget ht hf hs hh hd
  · exact Lift.B3563.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3564) (by decide) (by decide) ht hf hh
  · exact Lift.B3565.checked budget ht hf hs hh hd
  · exact Lift.B3566.checked budget ht hf hs hh hd
  · exact Lift.B3567.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3568) (by decide) (by decide) ht hf hh
  · exact Lift.B3569.checked budget ht hf hs hh hd
  · exact Lift.B3570.checked budget ht hf hs hh hd
  · exact Lift.B3571.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3572) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3573) (by decide) (by decide) ht hf hh
  · exact Lift.B3574.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=3575) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3576) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=3577) (by decide) (by decide) ht hf hh
  · exact Lift.B3578.checked budget ht hf hs hh hd
  · exact Lift.B3579.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3580) (by decide) (by decide) ht hf hh
  · exact Lift.B3581.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3582) (by decide) (by decide) ht hf hh
  · exact Lift.B3583.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3584) (by decide) (by decide) ht hf hh
  · exact Lift.B3585.checked budget ht hf hs hh hd
  · exact Lift.B3586.checked budget ht hf hs hh hd
  · exact Lift.B3587.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3588) (by decide) (by decide) ht hf hh
  · exact Lift.B3589.checked budget ht hf hs hh hd
  · exact Lift.B3590.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3591) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3592) (by decide) (by decide) ht hf hh
  · exact Lift.B3593.checked budget ht hf hs hh hd
  · exact Lift.B3594.checked budget ht hf hs hh hd
  · exact Lift.B3595.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3596) (by decide) (by decide) ht hf hh
  · exact Lift.B3597.checked budget ht hf hs hh hd
  · exact Lift.B3598.checked budget ht hf hs hh hd
  · exact Lift.B3599.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block3500
#check Erdos364.Finite.block3500
