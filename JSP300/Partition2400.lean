import JSP300.Partition
import JSP300.LiftRun2400
import JSP300.SieveHeads2400

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block2400 (budget : Three.Budget) : Block 2400 2500 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads2400.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=2400) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=2401) (by decide) (by decide) ht hf hh
  · exact Lift.B2402.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2403) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2404) (by decide) (by decide) ht hf hh
  · exact Lift.B2405.checked budget ht hf hs hh hd
  · exact Lift.B2406.checked budget ht hf hs hh hd
  · exact Lift.B2407.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2408) (by decide) (by decide) ht hf hh
  · exact Lift.B2409.checked budget ht hf hs hh hd
  · exact Lift.B2410.checked budget ht hf hs hh hd
  · exact Lift.B2411.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2412) (by decide) (by decide) ht hf hh
  · exact Lift.B2413.checked budget ht hf hs hh hd
  · exact Lift.B2414.checked budget ht hf hs hh hd
  · exact Lift.B2415.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2416) (by decide) (by decide) ht hf hh
  · exact Lift.B2417.checked budget ht hf hs hh hd
  · exact Lift.B2418.checked budget ht hf hs hh hd
  · exact Lift.B2419.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2420) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2421) (by decide) (by decide) ht hf hh
  · exact Lift.B2422.checked budget ht hf hs hh hd
  · exact Lift.B2423.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2424) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=2425) (by decide) (by decide) ht hf hh
  · exact Lift.B2426.checked budget ht hf hs hh hd
  · exact Lift.B2427.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2428) (by decide) (by decide) ht hf hh
  · exact Lift.B2429.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2430) (by decide) (by decide) ht hf hh
  · exact Lift.B2431.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2432) (by decide) (by decide) ht hf hh
  · exact Lift.B2433.checked budget ht hf hs hh hd
  · exact Lift.B2434.checked budget ht hf hs hh hd
  · exact Lift.B2435.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2436) (by decide) (by decide) ht hf hh
  · exact Lift.B2437.checked budget ht hf hs hh hd
  · exact Lift.B2438.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2439) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2440) (by decide) (by decide) ht hf hh
  · exact Lift.B2441.checked budget ht hf hs hh hd
  · exact Lift.B2442.checked budget ht hf hs hh hd
  · exact Lift.B2443.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2444) (by decide) (by decide) ht hf hh
  · exact Lift.B2445.checked budget ht hf hs hh hd
  · exact Lift.B2446.checked budget ht hf hs hh hd
  · exact Lift.B2447.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2448) (by decide) (by decide) ht hf hh
  · exact Lift.B2449.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=2450) (by decide) (by decide) ht hf hh
  · exact Lift.B2451.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2452) (by decide) (by decide) ht hf hh
  · exact Lift.B2453.checked budget ht hf hs hh hd
  · exact Lift.B2454.checked budget ht hf hs hh hd
  · exact Lift.B2455.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2456) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2457) (by decide) (by decide) ht hf hh
  · exact Lift.B2458.checked budget ht hf hs hh hd
  · exact Lift.B2459.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2460) (by decide) (by decide) ht hf hh
  · exact Lift.B2461.checked budget ht hf hs hh hd
  · exact Lift.B2462.checked budget ht hf hs hh hd
  · exact Lift.B2463.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2464) (by decide) (by decide) ht hf hh
  · exact Lift.B2465.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2466) (by decide) (by decide) ht hf hh
  · exact Lift.B2467.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2468) (by decide) (by decide) ht hf hh
  · exact Lift.B2469.checked budget ht hf hs hh hd
  · exact Lift.B2470.checked budget ht hf hs hh hd
  · exact Lift.B2471.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2472) (by decide) (by decide) ht hf hh
  · exact Lift.B2473.checked budget ht hf hs hh hd
  · exact Lift.B2474.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2475) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2476) (by decide) (by decide) ht hf hh
  · exact Lift.B2477.checked budget ht hf hs hh hd
  · exact Lift.B2478.checked budget ht hf hs hh hd
  · exact Lift.B2479.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2480) (by decide) (by decide) ht hf hh
  · exact Lift.B2481.checked budget ht hf hs hh hd
  · exact Lift.B2482.checked budget ht hf hs hh hd
  · exact Lift.B2483.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2484) (by decide) (by decide) ht hf hh
  · exact Lift.B2485.checked budget ht hf hs hh hd
  · exact Lift.B2486.checked budget ht hf hs hh hd
  · exact Lift.B2487.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2488) (by decide) (by decide) ht hf hh
  · exact Lift.B2489.checked budget ht hf hs hh hd
  · exact Lift.B2490.checked budget ht hf hs hh hd
  · exact Lift.B2491.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2492) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2493) (by decide) (by decide) ht hf hh
  · exact Lift.B2494.checked budget ht hf hs hh hd
  · exact Lift.B2495.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2496) (by decide) (by decide) ht hf hh
  · exact Lift.B2497.checked budget ht hf hs hh hd
  · exact Lift.B2498.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=2499) (by decide) (by decide) ht hf hh

end Erdos364.Finite
#print axioms Erdos364.Finite.block2400
#check Erdos364.Finite.block2400
