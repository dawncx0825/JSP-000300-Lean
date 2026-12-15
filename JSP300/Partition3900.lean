import JSP300.Partition
import JSP300.LiftRun3900
import JSP300.SieveHeads3900

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block3900 (budget : Three.Budget) : Block 3900 4000 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads3900.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=3900) (by decide) (by decide) ht hf hh
  · exact Lift.B3901.checked budget ht hf hs hh hd
  · exact Lift.B3902.checked budget ht hf hs hh hd
  · exact Lift.B3903.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3904) (by decide) (by decide) ht hf hh
  · exact Lift.B3905.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3906) (by decide) (by decide) ht hf hh
  · exact Lift.B3907.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3908) (by decide) (by decide) ht hf hh
  · exact Lift.B3909.checked budget ht hf hs hh hd
  · exact Lift.B3910.checked budget ht hf hs hh hd
  · exact Lift.B3911.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3912) (by decide) (by decide) ht hf hh
  · exact Lift.B3913.checked budget ht hf hs hh hd
  · exact Lift.B3914.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3915) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3916) (by decide) (by decide) ht hf hh
  · exact Lift.B3917.checked budget ht hf hs hh hd
  · exact Lift.B3918.checked budget ht hf hs hh hd
  · exact Lift.B3919.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3920) (by decide) (by decide) ht hf hh
  · exact Lift.B3921.checked budget ht hf hs hh hd
  · exact Lift.B3922.checked budget ht hf hs hh hd
  · exact Lift.B3923.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3924) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=3925) (by decide) (by decide) ht hf hh
  · exact Lift.B3926.checked budget ht hf hs hh hd
  · exact Lift.B3927.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3928) (by decide) (by decide) ht hf hh
  · exact Lift.B3929.checked budget ht hf hs hh hd
  · exact Lift.B3930.checked budget ht hf hs hh hd
  · exact Lift.B3931.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3932) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3933) (by decide) (by decide) ht hf hh
  · exact Lift.B3934.checked budget ht hf hs hh hd
  · exact Lift.B3935.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3936) (by decide) (by decide) ht hf hh
  · exact Lift.B3937.checked budget ht hf hs hh hd
  · exact Lift.B3938.checked budget ht hf hs hh hd
  · exact Lift.B3939.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3940) (by decide) (by decide) ht hf hh
  · exact Lift.B3941.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3942) (by decide) (by decide) ht hf hh
  · exact Lift.B3943.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3944) (by decide) (by decide) ht hf hh
  · exact Lift.B3945.checked budget ht hf hs hh hd
  · exact Lift.B3946.checked budget ht hf hs hh hd
  · exact Lift.B3947.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3948) (by decide) (by decide) ht hf hh
  · exact Lift.B3949.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=3950) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3951) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3952) (by decide) (by decide) ht hf hh
  · exact Lift.B3953.checked budget ht hf hs hh hd
  · exact Lift.B3954.checked budget ht hf hs hh hd
  · exact Lift.B3955.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3956) (by decide) (by decide) ht hf hh
  · exact Lift.B3957.checked budget ht hf hs hh hd
  · exact Lift.B3958.checked budget ht hf hs hh hd
  · exact Lift.B3959.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3960) (by decide) (by decide) ht hf hh
  · exact Lift.B3961.checked budget ht hf hs hh hd
  · exact Lift.B3962.checked budget ht hf hs hh hd
  · exact Lift.B3963.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3964) (by decide) (by decide) ht hf hh
  · exact Lift.B3965.checked budget ht hf hs hh hd
  · exact Lift.B3966.checked budget ht hf hs hh hd
  · exact Lift.B3967.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3968) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3969) (by decide) (by decide) ht hf hh
  · exact Lift.B3970.checked budget ht hf hs hh hd
  · exact squareFactor (p:=19) (b:=3971) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3972) (by decide) (by decide) ht hf hh
  · exact Lift.B3973.checked budget ht hf hs hh hd
  · exact Lift.B3974.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=3975) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3976) (by decide) (by decide) ht hf hh
  · exact Lift.B3977.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3978) (by decide) (by decide) ht hf hh
  · exact Lift.B3979.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3980) (by decide) (by decide) ht hf hh
  · exact Lift.B3981.checked budget ht hf hs hh hd
  · exact Lift.B3982.checked budget ht hf hs hh hd
  · exact Lift.B3983.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3984) (by decide) (by decide) ht hf hh
  · exact Lift.B3985.checked budget ht hf hs hh hd
  · exact Lift.B3986.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3987) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3988) (by decide) (by decide) ht hf hh
  · exact Lift.B3989.checked budget ht hf hs hh hd
  · exact Lift.B3990.checked budget ht hf hs hh hd
  · exact Lift.B3991.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3992) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=11) (b:=3993) (by decide) (by decide) ht hf hh
  · exact Lift.B3994.checked budget ht hf hs hh hd
  · exact Lift.B3995.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3996) (by decide) (by decide) ht hf hh
  · exact Lift.B3997.checked budget ht hf hs hh hd
  · exact Lift.B3998.checked budget ht hf hs hh hd
  · exact Lift.B3999.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block3900
#check Erdos364.Finite.block3900
