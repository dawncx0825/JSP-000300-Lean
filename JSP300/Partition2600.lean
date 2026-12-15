import JSP300.Partition
import JSP300.LiftRun2600
import JSP300.SieveHeads2600

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block2600 (budget : Three.Budget) : Block 2600 2700 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads2600.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=2600) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2601) (by decide) (by decide) ht hf hh
  · exact Lift.B2602.checked budget ht hf hs hh hd
  · exact Lift.B2603.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2604) (by decide) (by decide) ht hf hh
  · exact Lift.B2605.checked budget ht hf hs hh hd
  · exact Lift.B2606.checked budget ht hf hs hh hd
  · exact Lift.B2607.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2608) (by decide) (by decide) ht hf hh
  · exact Lift.B2609.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2610) (by decide) (by decide) ht hf hh
  · exact Lift.B2611.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2612) (by decide) (by decide) ht hf hh
  · exact Lift.B2613.checked budget ht hf hs hh hd
  · exact Lift.B2614.checked budget ht hf hs hh hd
  · exact Lift.B2615.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2616) (by decide) (by decide) ht hf hh
  · exact Lift.B2617.checked budget ht hf hs hh hd
  · exact Lift.B2618.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2619) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2620) (by decide) (by decide) ht hf hh
  · exact Lift.B2621.checked budget ht hf hs hh hd
  · exact Lift.B2622.checked budget ht hf hs hh hd
  · exact Lift.B2623.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2624) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=2625) (by decide) (by decide) ht hf hh
  · exact Lift.B2626.checked budget ht hf hs hh hd
  · exact Lift.B2627.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2628) (by decide) (by decide) ht hf hh
  · exact Lift.B2629.checked budget ht hf hs hh hd
  · exact Lift.B2630.checked budget ht hf hs hh hd
  · exact Lift.B2631.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2632) (by decide) (by decide) ht hf hh
  · exact Lift.B2633.checked budget ht hf hs hh hd
  · exact Lift.B2634.checked budget ht hf hs hh hd
  · exact Lift.B2635.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2636) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2637) (by decide) (by decide) ht hf hh
  · exact Lift.B2638.checked budget ht hf hs hh hd
  · exact Lift.B2639.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2640) (by decide) (by decide) ht hf hh
  · exact Lift.B2641.checked budget ht hf hs hh hd
  · exact Lift.B2642.checked budget ht hf hs hh hd
  · exact Lift.B2643.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2644) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=23) (b:=2645) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2646) (by decide) (by decide) ht hf hh
  · exact Lift.B2647.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2648) (by decide) (by decide) ht hf hh
  · exact Lift.B2649.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=2650) (by decide) (by decide) ht hf hh
  · exact Lift.B2651.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2652) (by decide) (by decide) ht hf hh
  · exact Lift.B2653.checked budget ht hf hs hh hd
  · exact Lift.B2654.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2655) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2656) (by decide) (by decide) ht hf hh
  · exact Lift.B2657.checked budget ht hf hs hh hd
  · exact Lift.B2658.checked budget ht hf hs hh hd
  · exact Lift.B2659.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2660) (by decide) (by decide) ht hf hh
  · exact Lift.B2661.checked budget ht hf hs hh hd
  · exact squareFactor (p:=11) (b:=2662) (by decide) (by decide) ht hf hh
  · exact Lift.B2663.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2664) (by decide) (by decide) ht hf hh
  · exact Lift.B2665.checked budget ht hf hs hh hd
  · exact Lift.B2666.checked budget ht hf hs hh hd
  · exact Lift.B2667.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2668) (by decide) (by decide) ht hf hh
  · exact Lift.B2669.checked budget ht hf hs hh hd
  · exact Lift.B2670.checked budget ht hf hs hh hd
  · exact Lift.B2671.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2672) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2673) (by decide) (by decide) ht hf hh
  · exact Lift.B2674.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=2675) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2676) (by decide) (by decide) ht hf hh
  · exact Lift.B2677.checked budget ht hf hs hh hd
  · exact Lift.B2678.checked budget ht hf hs hh hd
  · exact Lift.B2679.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2680) (by decide) (by decide) ht hf hh
  · exact Lift.B2681.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2682) (by decide) (by decide) ht hf hh
  · exact Lift.B2683.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2684) (by decide) (by decide) ht hf hh
  · exact Lift.B2685.checked budget ht hf hs hh hd
  · exact Lift.B2686.checked budget ht hf hs hh hd
  · exact Lift.B2687.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2688) (by decide) (by decide) ht hf hh
  · exact Lift.B2689.checked budget ht hf hs hh hd
  · exact Lift.B2690.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2691) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2692) (by decide) (by decide) ht hf hh
  · exact Lift.B2693.checked budget ht hf hs hh hd
  · exact Lift.B2694.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=2695) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2696) (by decide) (by decide) ht hf hh
  · exact Lift.B2697.checked budget ht hf hs hh hd
  · exact Lift.B2698.checked budget ht hf hs hh hd
  · exact Lift.B2699.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block2600
#check Erdos364.Finite.block2600
