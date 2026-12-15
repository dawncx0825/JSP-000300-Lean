import JSP300.Partition
import JSP300.LiftRun3400
import JSP300.SieveHeads3400

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block3400 (budget : Three.Budget) : Block 3400 3500 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads3400.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=3400) (by decide) (by decide) ht hf hh
  · exact Lift.B3401.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3402) (by decide) (by decide) ht hf hh
  · exact Lift.B3403.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3404) (by decide) (by decide) ht hf hh
  · exact Lift.B3405.checked budget ht hf hs hh hd
  · exact Lift.B3406.checked budget ht hf hs hh hd
  · exact Lift.B3407.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3408) (by decide) (by decide) ht hf hh
  · exact Lift.B3409.checked budget ht hf hs hh hd
  · exact Lift.B3410.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3411) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3412) (by decide) (by decide) ht hf hh
  · exact Lift.B3413.checked budget ht hf hs hh hd
  · exact Lift.B3414.checked budget ht hf hs hh hd
  · exact Lift.B3415.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3416) (by decide) (by decide) ht hf hh
  · exact Lift.B3417.checked budget ht hf hs hh hd
  · exact Lift.B3418.checked budget ht hf hs hh hd
  · exact Lift.B3419.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3420) (by decide) (by decide) ht hf hh
  · exact Lift.B3421.checked budget ht hf hs hh hd
  · exact Lift.B3422.checked budget ht hf hs hh hd
  · exact Lift.B3423.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3424) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=3425) (by decide) (by decide) ht hf hh
  · exact Lift.B3426.checked budget ht hf hs hh hd
  · exact Lift.B3427.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3428) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3429) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=3430) (by decide) (by decide) ht hf hh
  · exact Lift.B3431.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3432) (by decide) (by decide) ht hf hh
  · exact Lift.B3433.checked budget ht hf hs hh hd
  · exact Lift.B3434.checked budget ht hf hs hh hd
  · exact Lift.B3435.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3436) (by decide) (by decide) ht hf hh
  · exact Lift.B3437.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3438) (by decide) (by decide) ht hf hh
  · exact Lift.B3439.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3440) (by decide) (by decide) ht hf hh
  · exact Lift.B3441.checked budget ht hf hs hh hd
  · exact Lift.B3442.checked budget ht hf hs hh hd
  · exact Lift.B3443.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3444) (by decide) (by decide) ht hf hh
  · exact Lift.B3445.checked budget ht hf hs hh hd
  · exact Lift.B3446.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3447) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3448) (by decide) (by decide) ht hf hh
  · exact Lift.B3449.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=3450) (by decide) (by decide) ht hf hh
  · exact Lift.B3451.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3452) (by decide) (by decide) ht hf hh
  · exact Lift.B3453.checked budget ht hf hs hh hd
  · exact Lift.B3454.checked budget ht hf hs hh hd
  · exact Lift.B3455.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3456) (by decide) (by decide) ht hf hh
  · exact Lift.B3457.checked budget ht hf hs hh hd
  · exact Lift.B3458.checked budget ht hf hs hh hd
  · exact Lift.B3459.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3460) (by decide) (by decide) ht hf hh
  · exact Lift.B3461.checked budget ht hf hs hh hd
  · exact Lift.B3462.checked budget ht hf hs hh hd
  · exact Lift.B3463.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3464) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3465) (by decide) (by decide) ht hf hh
  · exact Lift.B3466.checked budget ht hf hs hh hd
  · exact Lift.B3467.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3468) (by decide) (by decide) ht hf hh
  · exact Lift.B3469.checked budget ht hf hs hh hd
  · exact Lift.B3470.checked budget ht hf hs hh hd
  · exact Lift.B3471.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3472) (by decide) (by decide) ht hf hh
  · exact Lift.B3473.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3474) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=3475) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3476) (by decide) (by decide) ht hf hh
  · exact Lift.B3477.checked budget ht hf hs hh hd
  · exact Lift.B3478.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=3479) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3480) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=59) (b:=3481) (by decide) (by decide) ht hf hh
  · exact Lift.B3482.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3483) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3484) (by decide) (by decide) ht hf hh
  · exact Lift.B3485.checked budget ht hf hs hh hd
  · exact Lift.B3486.checked budget ht hf hs hh hd
  · exact Lift.B3487.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3488) (by decide) (by decide) ht hf hh
  · exact Lift.B3489.checked budget ht hf hs hh hd
  · exact Lift.B3490.checked budget ht hf hs hh hd
  · exact Lift.B3491.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3492) (by decide) (by decide) ht hf hh
  · exact Lift.B3493.checked budget ht hf hs hh hd
  · exact Lift.B3494.checked budget ht hf hs hh hd
  · exact Lift.B3495.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3496) (by decide) (by decide) ht hf hh
  · exact Lift.B3497.checked budget ht hf hs hh hd
  · exact Lift.B3498.checked budget ht hf hs hh hd
  · exact Lift.B3499.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block3400
#check Erdos364.Finite.block3400
