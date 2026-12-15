import JSP300.Partition
import JSP300.LiftRun2900
import JSP300.SieveHeads2900

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block2900 (budget : Three.Budget) : Block 2900 3000 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads2900.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=2900) (by decide) (by decide) ht hf hh
  · exact Lift.B2901.checked budget ht hf hs hh hd
  · exact Lift.B2902.checked budget ht hf hs hh hd
  · exact Lift.B2903.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2904) (by decide) (by decide) ht hf hh
  · exact Lift.B2905.checked budget ht hf hs hh hd
  · exact Lift.B2906.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2907) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2908) (by decide) (by decide) ht hf hh
  · exact Lift.B2909.checked budget ht hf hs hh hd
  · exact Lift.B2910.checked budget ht hf hs hh hd
  · exact Lift.B2911.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2912) (by decide) (by decide) ht hf hh
  · exact Lift.B2913.checked budget ht hf hs hh hd
  · exact Lift.B2914.checked budget ht hf hs hh hd
  · exact Lift.B2915.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2916) (by decide) (by decide) ht hf hh
  · exact Lift.B2917.checked budget ht hf hs hh hd
  · exact Lift.B2918.checked budget ht hf hs hh hd
  · exact Lift.B2919.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2920) (by decide) (by decide) ht hf hh
  · exact Lift.B2921.checked budget ht hf hs hh hd
  · exact Lift.B2922.checked budget ht hf hs hh hd
  · exact Lift.B2923.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2924) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2925) (by decide) (by decide) ht hf hh
  · exact Lift.B2926.checked budget ht hf hs hh hd
  · exact Lift.B2927.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2928) (by decide) (by decide) ht hf hh
  · exact Lift.B2929.checked budget ht hf hs hh hd
  · exact Lift.B2930.checked budget ht hf hs hh hd
  · exact Lift.B2931.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2932) (by decide) (by decide) ht hf hh
  · exact Lift.B2933.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2934) (by decide) (by decide) ht hf hh
  · exact Lift.B2935.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2936) (by decide) (by decide) ht hf hh
  · exact Lift.B2937.checked budget ht hf hs hh hd
  · exact Lift.B2938.checked budget ht hf hs hh hd
  · exact Lift.B2939.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2940) (by decide) (by decide) ht hf hh
  · exact Lift.B2941.checked budget ht hf hs hh hd
  · exact Lift.B2942.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2943) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2944) (by decide) (by decide) ht hf hh
  · exact Lift.B2945.checked budget ht hf hs hh hd
  · exact Lift.B2946.checked budget ht hf hs hh hd
  · exact Lift.B2947.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2948) (by decide) (by decide) ht hf hh
  · exact Lift.B2949.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=2950) (by decide) (by decide) ht hf hh
  · exact Lift.B2951.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2952) (by decide) (by decide) ht hf hh
  · exact Lift.B2953.checked budget ht hf hs hh hd
  · exact Lift.B2954.checked budget ht hf hs hh hd
  · exact Lift.B2955.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2956) (by decide) (by decide) ht hf hh
  · exact Lift.B2957.checked budget ht hf hs hh hd
  · exact Lift.B2958.checked budget ht hf hs hh hd
  · exact Lift.B2959.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2960) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2961) (by decide) (by decide) ht hf hh
  · exact Lift.B2962.checked budget ht hf hs hh hd
  · exact Lift.B2963.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2964) (by decide) (by decide) ht hf hh
  · exact Lift.B2965.checked budget ht hf hs hh hd
  · exact Lift.B2966.checked budget ht hf hs hh hd
  · exact Lift.B2967.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2968) (by decide) (by decide) ht hf hh
  · exact Lift.B2969.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2970) (by decide) (by decide) ht hf hh
  · exact Lift.B2971.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2972) (by decide) (by decide) ht hf hh
  · exact Lift.B2973.checked budget ht hf hs hh hd
  · exact Lift.B2974.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=2975) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2976) (by decide) (by decide) ht hf hh
  · exact Lift.B2977.checked budget ht hf hs hh hd
  · exact Lift.B2978.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2979) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2980) (by decide) (by decide) ht hf hh
  · exact Lift.B2981.checked budget ht hf hs hh hd
  · exact Lift.B2982.checked budget ht hf hs hh hd
  · exact Lift.B2983.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2984) (by decide) (by decide) ht hf hh
  · exact Lift.B2985.checked budget ht hf hs hh hd
  · exact Lift.B2986.checked budget ht hf hs hh hd
  · exact Lift.B2987.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2988) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=2989) (by decide) (by decide) ht hf hh
  · exact Lift.B2990.checked budget ht hf hs hh hd
  · exact Lift.B2991.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2992) (by decide) (by decide) ht hf hh
  · exact Lift.B2993.checked budget ht hf hs hh hd
  · exact Lift.B2994.checked budget ht hf hs hh hd
  · exact Lift.B2995.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2996) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2997) (by decide) (by decide) ht hf hh
  · exact Lift.B2998.checked budget ht hf hs hh hd
  · exact Lift.B2999.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block2900
#check Erdos364.Finite.block2900
