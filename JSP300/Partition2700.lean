import JSP300.Partition
import JSP300.LiftRun2700
import JSP300.SieveHeads2700

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block2700 (budget : Three.Budget) : Block 2700 2800 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads2700.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=2700) (by decide) (by decide) ht hf hh
  · exact Lift.B2701.checked budget ht hf hs hh hd
  · exact Lift.B2702.checked budget ht hf hs hh hd
  · exact Lift.B2703.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2704) (by decide) (by decide) ht hf hh
  · exact Lift.B2705.checked budget ht hf hs hh hd
  · exact Lift.B2706.checked budget ht hf hs hh hd
  · exact Lift.B2707.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2708) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2709) (by decide) (by decide) ht hf hh
  · exact Lift.B2710.checked budget ht hf hs hh hd
  · exact Lift.B2711.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2712) (by decide) (by decide) ht hf hh
  · exact Lift.B2713.checked budget ht hf hs hh hd
  · exact Lift.B2714.checked budget ht hf hs hh hd
  · exact Lift.B2715.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2716) (by decide) (by decide) ht hf hh
  · exact Lift.B2717.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2718) (by decide) (by decide) ht hf hh
  · exact Lift.B2719.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2720) (by decide) (by decide) ht hf hh
  · exact Lift.B2721.checked budget ht hf hs hh hd
  · exact Lift.B2722.checked budget ht hf hs hh hd
  · exact Lift.B2723.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2724) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=2725) (by decide) (by decide) ht hf hh
  · exact Lift.B2726.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2727) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2728) (by decide) (by decide) ht hf hh
  · exact Lift.B2729.checked budget ht hf hs hh hd
  · exact Lift.B2730.checked budget ht hf hs hh hd
  · exact Lift.B2731.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2732) (by decide) (by decide) ht hf hh
  · exact Lift.B2733.checked budget ht hf hs hh hd
  · exact Lift.B2734.checked budget ht hf hs hh hd
  · exact Lift.B2735.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2736) (by decide) (by decide) ht hf hh
  · exact Lift.B2737.checked budget ht hf hs hh hd
  · exact squareFactor (p:=37) (b:=2738) (by decide) (by decide) ht hf hh
  · exact Lift.B2739.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2740) (by decide) (by decide) ht hf hh
  · exact Lift.B2741.checked budget ht hf hs hh hd
  · exact Lift.B2742.checked budget ht hf hs hh hd
  · exact Lift.B2743.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2744) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2745) (by decide) (by decide) ht hf hh
  · exact Lift.B2746.checked budget ht hf hs hh hd
  · exact Lift.B2747.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2748) (by decide) (by decide) ht hf hh
  · exact Lift.B2749.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=2750) (by decide) (by decide) ht hf hh
  · exact Lift.B2751.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2752) (by decide) (by decide) ht hf hh
  · exact Lift.B2753.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2754) (by decide) (by decide) ht hf hh
  · exact Lift.B2755.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2756) (by decide) (by decide) ht hf hh
  · exact Lift.B2757.checked budget ht hf hs hh hd
  · exact Lift.B2758.checked budget ht hf hs hh hd
  · exact Lift.B2759.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2760) (by decide) (by decide) ht hf hh
  · exact Lift.B2761.checked budget ht hf hs hh hd
  · exact Lift.B2762.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2763) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2764) (by decide) (by decide) ht hf hh
  · exact Lift.B2765.checked budget ht hf hs hh hd
  · exact Lift.B2766.checked budget ht hf hs hh hd
  · exact Lift.B2767.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2768) (by decide) (by decide) ht hf hh
  · exact Lift.B2769.checked budget ht hf hs hh hd
  · exact Lift.B2770.checked budget ht hf hs hh hd
  · exact Lift.B2771.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2772) (by decide) (by decide) ht hf hh
  · exact Lift.B2773.checked budget ht hf hs hh hd
  · exact Lift.B2774.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=2775) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2776) (by decide) (by decide) ht hf hh
  · exact Lift.B2777.checked budget ht hf hs hh hd
  · exact Lift.B2778.checked budget ht hf hs hh hd
  · exact Lift.B2779.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2780) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2781) (by decide) (by decide) ht hf hh
  · exact Lift.B2782.checked budget ht hf hs hh hd
  · exact squareFactor (p:=11) (b:=2783) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2784) (by decide) (by decide) ht hf hh
  · exact Lift.B2785.checked budget ht hf hs hh hd
  · exact Lift.B2786.checked budget ht hf hs hh hd
  · exact Lift.B2787.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2788) (by decide) (by decide) ht hf hh
  · exact Lift.B2789.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2790) (by decide) (by decide) ht hf hh
  · exact Lift.B2791.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2792) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=2793) (by decide) (by decide) ht hf hh
  · exact Lift.B2794.checked budget ht hf hs hh hd
  · exact Lift.B2795.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2796) (by decide) (by decide) ht hf hh
  · exact Lift.B2797.checked budget ht hf hs hh hd
  · exact Lift.B2798.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2799) (by decide) (by decide) ht hf hh

end Erdos364.Finite
#print axioms Erdos364.Finite.block2700
#check Erdos364.Finite.block2700
