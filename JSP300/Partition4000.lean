import JSP300.Partition
import JSP300.LiftRun4000
import JSP300.SieveHeads4000

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block4000 (budget : Three.Budget) : Block 4000 4096 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads4000.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=4000) (by decide) (by decide) ht hf hh
  · exact Lift.B4001.checked budget ht hf hs hh hd
  · exact Lift.B4002.checked budget ht hf hs hh hd
  · exact Lift.B4003.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4004) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=4005) (by decide) (by decide) ht hf hh
  · exact Lift.B4006.checked budget ht hf hs hh hd
  · exact Lift.B4007.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4008) (by decide) (by decide) ht hf hh
  · exact Lift.B4009.checked budget ht hf hs hh hd
  · exact Lift.B4010.checked budget ht hf hs hh hd
  · exact Lift.B4011.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4012) (by decide) (by decide) ht hf hh
  · exact Lift.B4013.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=4014) (by decide) (by decide) ht hf hh
  · exact Lift.B4015.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4016) (by decide) (by decide) ht hf hh
  · exact Lift.B4017.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=4018) (by decide) (by decide) ht hf hh
  · exact Lift.B4019.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4020) (by decide) (by decide) ht hf hh
  · exact Lift.B4021.checked budget ht hf hs hh hd
  · exact Lift.B4022.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=4023) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=4024) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=4025) (by decide) (by decide) ht hf hh
  · exact Lift.B4026.checked budget ht hf hs hh hd
  · exact Lift.B4027.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4028) (by decide) (by decide) ht hf hh
  · exact Lift.B4029.checked budget ht hf hs hh hd
  · exact Lift.B4030.checked budget ht hf hs hh hd
  · exact Lift.B4031.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4032) (by decide) (by decide) ht hf hh
  · exact Lift.B4033.checked budget ht hf hs hh hd
  · exact Lift.B4034.checked budget ht hf hs hh hd
  · exact Lift.B4035.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4036) (by decide) (by decide) ht hf hh
  · exact Lift.B4037.checked budget ht hf hs hh hd
  · exact Lift.B4038.checked budget ht hf hs hh hd
  · exact Lift.B4039.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4040) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=4041) (by decide) (by decide) ht hf hh
  · exact Lift.B4042.checked budget ht hf hs hh hd
  · exact Lift.B4043.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4044) (by decide) (by decide) ht hf hh
  · exact Lift.B4045.checked budget ht hf hs hh hd
  · exact squareFactor (p:=17) (b:=4046) (by decide) (by decide) ht hf hh
  · exact Lift.B4047.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4048) (by decide) (by decide) ht hf hh
  · exact Lift.B4049.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=4050) (by decide) (by decide) ht hf hh
  · exact Lift.B4051.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4052) (by decide) (by decide) ht hf hh
  · exact Lift.B4053.checked budget ht hf hs hh hd
  · exact Lift.B4054.checked budget ht hf hs hh hd
  · exact Lift.B4055.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4056) (by decide) (by decide) ht hf hh
  · exact Lift.B4057.checked budget ht hf hs hh hd
  · exact Lift.B4058.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=4059) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=4060) (by decide) (by decide) ht hf hh
  · exact Lift.B4061.checked budget ht hf hs hh hd
  · exact Lift.B4062.checked budget ht hf hs hh hd
  · exact Lift.B4063.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4064) (by decide) (by decide) ht hf hh
  · exact Lift.B4065.checked budget ht hf hs hh hd
  · exact Lift.B4066.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=4067) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=4068) (by decide) (by decide) ht hf hh
  · exact Lift.B4069.checked budget ht hf hs hh hd
  · exact Lift.B4070.checked budget ht hf hs hh hd
  · exact Lift.B4071.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4072) (by decide) (by decide) ht hf hh
  · exact Lift.B4073.checked budget ht hf hs hh hd
  · exact Lift.B4074.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=4075) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=4076) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=4077) (by decide) (by decide) ht hf hh
  · exact Lift.B4078.checked budget ht hf hs hh hd
  · exact Lift.B4079.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4080) (by decide) (by decide) ht hf hh
  · exact Lift.B4081.checked budget ht hf hs hh hd
  · exact Lift.B4082.checked budget ht hf hs hh hd
  · exact Lift.B4083.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4084) (by decide) (by decide) ht hf hh
  · exact Lift.B4085.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=4086) (by decide) (by decide) ht hf hh
  · exact Lift.B4087.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4088) (by decide) (by decide) ht hf hh
  · exact Lift.B4089.checked budget ht hf hs hh hd
  · exact Lift.B4090.checked budget ht hf hs hh hd
  · exact Lift.B4091.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=4092) (by decide) (by decide) ht hf hh
  · exact Lift.B4093.checked budget ht hf hs hh hd
  · exact Lift.B4094.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=4095) (by decide) (by decide) ht hf hh

end Erdos364.Finite
#print axioms Erdos364.Finite.block4000
#check Erdos364.Finite.block4000
