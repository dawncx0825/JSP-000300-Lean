import JSP300.Partition
import JSP300.LiftRun3600
import JSP300.SieveHeads3600

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block3600 (budget : Three.Budget) : Block 3600 3700 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads3600.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=3600) (by decide) (by decide) ht hf hh
  · exact Lift.B3601.checked budget ht hf hs hh hd
  · exact Lift.B3602.checked budget ht hf hs hh hd
  · exact Lift.B3603.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3604) (by decide) (by decide) ht hf hh
  · exact Lift.B3605.checked budget ht hf hs hh hd
  · exact Lift.B3606.checked budget ht hf hs hh hd
  · exact Lift.B3607.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3608) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3609) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=19) (b:=3610) (by decide) (by decide) ht hf hh
  · exact Lift.B3611.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3612) (by decide) (by decide) ht hf hh
  · exact Lift.B3613.checked budget ht hf hs hh hd
  · exact Lift.B3614.checked budget ht hf hs hh hd
  · exact Lift.B3615.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3616) (by decide) (by decide) ht hf hh
  · exact Lift.B3617.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3618) (by decide) (by decide) ht hf hh
  · exact Lift.B3619.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3620) (by decide) (by decide) ht hf hh
  · exact Lift.B3621.checked budget ht hf hs hh hd
  · exact Lift.B3622.checked budget ht hf hs hh hd
  · exact Lift.B3623.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3624) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=3625) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=3626) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3627) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3628) (by decide) (by decide) ht hf hh
  · exact Lift.B3629.checked budget ht hf hs hh hd
  · exact squareFactor (p:=11) (b:=3630) (by decide) (by decide) ht hf hh
  · exact Lift.B3631.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3632) (by decide) (by decide) ht hf hh
  · exact Lift.B3633.checked budget ht hf hs hh hd
  · exact Lift.B3634.checked budget ht hf hs hh hd
  · exact Lift.B3635.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3636) (by decide) (by decide) ht hf hh
  · exact Lift.B3637.checked budget ht hf hs hh hd
  · exact Lift.B3638.checked budget ht hf hs hh hd
  · exact Lift.B3639.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3640) (by decide) (by decide) ht hf hh
  · exact Lift.B3641.checked budget ht hf hs hh hd
  · exact Lift.B3642.checked budget ht hf hs hh hd
  · exact Lift.B3643.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3644) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3645) (by decide) (by decide) ht hf hh
  · exact Lift.B3646.checked budget ht hf hs hh hd
  · exact Lift.B3647.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3648) (by decide) (by decide) ht hf hh
  · exact Lift.B3649.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=3650) (by decide) (by decide) ht hf hh
  · exact Lift.B3651.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3652) (by decide) (by decide) ht hf hh
  · exact Lift.B3653.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3654) (by decide) (by decide) ht hf hh
  · exact Lift.B3655.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3656) (by decide) (by decide) ht hf hh
  · exact Lift.B3657.checked budget ht hf hs hh hd
  · exact Lift.B3658.checked budget ht hf hs hh hd
  · exact Lift.B3659.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3660) (by decide) (by decide) ht hf hh
  · exact Lift.B3661.checked budget ht hf hs hh hd
  · exact Lift.B3662.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3663) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3664) (by decide) (by decide) ht hf hh
  · exact Lift.B3665.checked budget ht hf hs hh hd
  · exact Lift.B3666.checked budget ht hf hs hh hd
  · exact Lift.B3667.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3668) (by decide) (by decide) ht hf hh
  · exact Lift.B3669.checked budget ht hf hs hh hd
  · exact Lift.B3670.checked budget ht hf hs hh hd
  · exact Lift.B3671.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3672) (by decide) (by decide) ht hf hh
  · exact Lift.B3673.checked budget ht hf hs hh hd
  · exact Lift.B3674.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=3675) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3676) (by decide) (by decide) ht hf hh
  · exact Lift.B3677.checked budget ht hf hs hh hd
  · exact Lift.B3678.checked budget ht hf hs hh hd
  · exact Lift.B3679.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3680) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3681) (by decide) (by decide) ht hf hh
  · exact Lift.B3682.checked budget ht hf hs hh hd
  · exact Lift.B3683.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3684) (by decide) (by decide) ht hf hh
  · exact Lift.B3685.checked budget ht hf hs hh hd
  · exact Lift.B3686.checked budget ht hf hs hh hd
  · exact Lift.B3687.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3688) (by decide) (by decide) ht hf hh
  · exact Lift.B3689.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3690) (by decide) (by decide) ht hf hh
  · exact Lift.B3691.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3692) (by decide) (by decide) ht hf hh
  · exact Lift.B3693.checked budget ht hf hs hh hd
  · exact Lift.B3694.checked budget ht hf hs hh hd
  · exact Lift.B3695.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3696) (by decide) (by decide) ht hf hh
  · exact Lift.B3697.checked budget ht hf hs hh hd
  · exact squareFactor (p:=43) (b:=3698) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3699) (by decide) (by decide) ht hf hh

end Erdos364.Finite
#print axioms Erdos364.Finite.block3600
#check Erdos364.Finite.block3600
