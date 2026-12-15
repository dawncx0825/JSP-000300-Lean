import JSP300.Partition
import JSP300.LiftRun3700
import JSP300.SieveHeads3700

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block3700 (budget : Three.Budget) : Block 3700 3800 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads3700.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=3700) (by decide) (by decide) ht hf hh
  · exact Lift.B3701.checked budget ht hf hs hh hd
  · exact Lift.B3702.checked budget ht hf hs hh hd
  · exact squareFactor (p:=23) (b:=3703) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3704) (by decide) (by decide) ht hf hh
  · exact Lift.B3705.checked budget ht hf hs hh hd
  · exact Lift.B3706.checked budget ht hf hs hh hd
  · exact Lift.B3707.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3708) (by decide) (by decide) ht hf hh
  · exact Lift.B3709.checked budget ht hf hs hh hd
  · exact Lift.B3710.checked budget ht hf hs hh hd
  · exact Lift.B3711.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3712) (by decide) (by decide) ht hf hh
  · exact Lift.B3713.checked budget ht hf hs hh hd
  · exact Lift.B3714.checked budget ht hf hs hh hd
  · exact Lift.B3715.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3716) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3717) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=13) (b:=3718) (by decide) (by decide) ht hf hh
  · exact Lift.B3719.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3720) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=61) (b:=3721) (by decide) (by decide) ht hf hh
  · exact Lift.B3722.checked budget ht hf hs hh hd
  · exact Lift.B3723.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3724) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=3725) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3726) (by decide) (by decide) ht hf hh
  · exact Lift.B3727.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3728) (by decide) (by decide) ht hf hh
  · exact Lift.B3729.checked budget ht hf hs hh hd
  · exact Lift.B3730.checked budget ht hf hs hh hd
  · exact Lift.B3731.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3732) (by decide) (by decide) ht hf hh
  · exact Lift.B3733.checked budget ht hf hs hh hd
  · exact Lift.B3734.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3735) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3736) (by decide) (by decide) ht hf hh
  · exact Lift.B3737.checked budget ht hf hs hh hd
  · exact Lift.B3738.checked budget ht hf hs hh hd
  · exact Lift.B3739.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3740) (by decide) (by decide) ht hf hh
  · exact Lift.B3741.checked budget ht hf hs hh hd
  · exact Lift.B3742.checked budget ht hf hs hh hd
  · exact Lift.B3743.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3744) (by decide) (by decide) ht hf hh
  · exact Lift.B3745.checked budget ht hf hs hh hd
  · exact Lift.B3746.checked budget ht hf hs hh hd
  · exact Lift.B3747.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3748) (by decide) (by decide) ht hf hh
  · exact Lift.B3749.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=3750) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=11) (b:=3751) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3752) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3753) (by decide) (by decide) ht hf hh
  · exact Lift.B3754.checked budget ht hf hs hh hd
  · exact Lift.B3755.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3756) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=17) (b:=3757) (by decide) (by decide) ht hf hh
  · exact Lift.B3758.checked budget ht hf hs hh hd
  · exact Lift.B3759.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3760) (by decide) (by decide) ht hf hh
  · exact Lift.B3761.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3762) (by decide) (by decide) ht hf hh
  · exact Lift.B3763.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3764) (by decide) (by decide) ht hf hh
  · exact Lift.B3765.checked budget ht hf hs hh hd
  · exact Lift.B3766.checked budget ht hf hs hh hd
  · exact Lift.B3767.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3768) (by decide) (by decide) ht hf hh
  · exact Lift.B3769.checked budget ht hf hs hh hd
  · exact Lift.B3770.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3771) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3772) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=3773) (by decide) (by decide) ht hf hh
  · exact Lift.B3774.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=3775) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3776) (by decide) (by decide) ht hf hh
  · exact Lift.B3777.checked budget ht hf hs hh hd
  · exact Lift.B3778.checked budget ht hf hs hh hd
  · exact Lift.B3779.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3780) (by decide) (by decide) ht hf hh
  · exact Lift.B3781.checked budget ht hf hs hh hd
  · exact Lift.B3782.checked budget ht hf hs hh hd
  · exact Lift.B3783.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3784) (by decide) (by decide) ht hf hh
  · exact Lift.B3785.checked budget ht hf hs hh hd
  · exact Lift.B3786.checked budget ht hf hs hh hd
  · exact Lift.B3787.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3788) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3789) (by decide) (by decide) ht hf hh
  · exact Lift.B3790.checked budget ht hf hs hh hd
  · exact Lift.B3791.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3792) (by decide) (by decide) ht hf hh
  · exact Lift.B3793.checked budget ht hf hs hh hd
  · exact Lift.B3794.checked budget ht hf hs hh hd
  · exact Lift.B3795.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3796) (by decide) (by decide) ht hf hh
  · exact Lift.B3797.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3798) (by decide) (by decide) ht hf hh
  · exact Lift.B3799.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block3700
#check Erdos364.Finite.block3700
