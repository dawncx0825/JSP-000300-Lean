import JSP300.Partition
import JSP300.LiftRun3800
import JSP300.SieveHeads3800

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block3800 (budget : Three.Budget) : Block 3800 3900 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads3800.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=3800) (by decide) (by decide) ht hf hh
  · exact Lift.B3801.checked budget ht hf hs hh hd
  · exact Lift.B3802.checked budget ht hf hs hh hd
  · exact Lift.B3803.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3804) (by decide) (by decide) ht hf hh
  · exact Lift.B3805.checked budget ht hf hs hh hd
  · exact Lift.B3806.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3807) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3808) (by decide) (by decide) ht hf hh
  · exact Lift.B3809.checked budget ht hf hs hh hd
  · exact Lift.B3810.checked budget ht hf hs hh hd
  · exact Lift.B3811.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3812) (by decide) (by decide) ht hf hh
  · exact Lift.B3813.checked budget ht hf hs hh hd
  · exact Lift.B3814.checked budget ht hf hs hh hd
  · exact Lift.B3815.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3816) (by decide) (by decide) ht hf hh
  · exact Lift.B3817.checked budget ht hf hs hh hd
  · exact Lift.B3818.checked budget ht hf hs hh hd
  · exact Lift.B3819.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3820) (by decide) (by decide) ht hf hh
  · exact Lift.B3821.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=3822) (by decide) (by decide) ht hf hh
  · exact Lift.B3823.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3824) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3825) (by decide) (by decide) ht hf hh
  · exact Lift.B3826.checked budget ht hf hs hh hd
  · exact Lift.B3827.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3828) (by decide) (by decide) ht hf hh
  · exact Lift.B3829.checked budget ht hf hs hh hd
  · exact Lift.B3830.checked budget ht hf hs hh hd
  · exact Lift.B3831.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3832) (by decide) (by decide) ht hf hh
  · exact Lift.B3833.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3834) (by decide) (by decide) ht hf hh
  · exact Lift.B3835.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3836) (by decide) (by decide) ht hf hh
  · exact Lift.B3837.checked budget ht hf hs hh hd
  · exact Lift.B3838.checked budget ht hf hs hh hd
  · exact Lift.B3839.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3840) (by decide) (by decide) ht hf hh
  · exact Lift.B3841.checked budget ht hf hs hh hd
  · exact Lift.B3842.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3843) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3844) (by decide) (by decide) ht hf hh
  · exact Lift.B3845.checked budget ht hf hs hh hd
  · exact Lift.B3846.checked budget ht hf hs hh hd
  · exact Lift.B3847.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3848) (by decide) (by decide) ht hf hh
  · exact Lift.B3849.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=3850) (by decide) (by decide) ht hf hh
  · exact Lift.B3851.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3852) (by decide) (by decide) ht hf hh
  · exact Lift.B3853.checked budget ht hf hs hh hd
  · exact Lift.B3854.checked budget ht hf hs hh hd
  · exact Lift.B3855.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3856) (by decide) (by decide) ht hf hh
  · exact Lift.B3857.checked budget ht hf hs hh hd
  · exact Lift.B3858.checked budget ht hf hs hh hd
  · exact Lift.B3859.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3860) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3861) (by decide) (by decide) ht hf hh
  · exact Lift.B3862.checked budget ht hf hs hh hd
  · exact Lift.B3863.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3864) (by decide) (by decide) ht hf hh
  · exact Lift.B3865.checked budget ht hf hs hh hd
  · exact Lift.B3866.checked budget ht hf hs hh hd
  · exact Lift.B3867.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3868) (by decide) (by decide) ht hf hh
  · exact Lift.B3869.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3870) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=3871) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3872) (by decide) (by decide) ht hf hh
  · exact Lift.B3873.checked budget ht hf hs hh hd
  · exact Lift.B3874.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=3875) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3876) (by decide) (by decide) ht hf hh
  · exact Lift.B3877.checked budget ht hf hs hh hd
  · exact Lift.B3878.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3879) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3880) (by decide) (by decide) ht hf hh
  · exact Lift.B3881.checked budget ht hf hs hh hd
  · exact Lift.B3882.checked budget ht hf hs hh hd
  · exact Lift.B3883.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3884) (by decide) (by decide) ht hf hh
  · exact Lift.B3885.checked budget ht hf hs hh hd
  · exact Lift.B3886.checked budget ht hf hs hh hd
  · exact squareFactor (p:=13) (b:=3887) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3888) (by decide) (by decide) ht hf hh
  · exact Lift.B3889.checked budget ht hf hs hh hd
  · exact Lift.B3890.checked budget ht hf hs hh hd
  · exact Lift.B3891.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3892) (by decide) (by decide) ht hf hh
  · exact Lift.B3893.checked budget ht hf hs hh hd
  · exact Lift.B3894.checked budget ht hf hs hh hd
  · exact Lift.B3895.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3896) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3897) (by decide) (by decide) ht hf hh
  · exact Lift.B3898.checked budget ht hf hs hh hd
  · exact Lift.B3899.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block3800
#check Erdos364.Finite.block3800
