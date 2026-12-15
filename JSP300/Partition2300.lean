import JSP300.Partition
import JSP300.LiftRun2300
import JSP300.SieveHeads2300

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block2300 (budget : Three.Budget) : Block 2300 2400 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads2300.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=2300) (by decide) (by decide) ht hf hh
  · exact Lift.B2301.checked budget ht hf hs hh hd
  · exact Lift.B2302.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=2303) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2304) (by decide) (by decide) ht hf hh
  · exact Lift.B2305.checked budget ht hf hs hh hd
  · exact Lift.B2306.checked budget ht hf hs hh hd
  · exact Lift.B2307.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2308) (by decide) (by decide) ht hf hh
  · exact Lift.B2309.checked budget ht hf hs hh hd
  · exact Lift.B2310.checked budget ht hf hs hh hd
  · exact Lift.B2311.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2312) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2313) (by decide) (by decide) ht hf hh
  · exact Lift.B2314.checked budget ht hf hs hh hd
  · exact Lift.B2315.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2316) (by decide) (by decide) ht hf hh
  · exact Lift.B2317.checked budget ht hf hs hh hd
  · exact Lift.B2318.checked budget ht hf hs hh hd
  · exact Lift.B2319.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2320) (by decide) (by decide) ht hf hh
  · exact Lift.B2321.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2322) (by decide) (by decide) ht hf hh
  · exact Lift.B2323.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2324) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=2325) (by decide) (by decide) ht hf hh
  · exact Lift.B2326.checked budget ht hf hs hh hd
  · exact Lift.B2327.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2328) (by decide) (by decide) ht hf hh
  · exact Lift.B2329.checked budget ht hf hs hh hd
  · exact Lift.B2330.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2331) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2332) (by decide) (by decide) ht hf hh
  · exact Lift.B2333.checked budget ht hf hs hh hd
  · exact Lift.B2334.checked budget ht hf hs hh hd
  · exact Lift.B2335.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2336) (by decide) (by decide) ht hf hh
  · exact Lift.B2337.checked budget ht hf hs hh hd
  · exact Lift.B2338.checked budget ht hf hs hh hd
  · exact Lift.B2339.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2340) (by decide) (by decide) ht hf hh
  · exact Lift.B2341.checked budget ht hf hs hh hd
  · exact Lift.B2342.checked budget ht hf hs hh hd
  · exact Lift.B2343.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2344) (by decide) (by decide) ht hf hh
  · exact Lift.B2345.checked budget ht hf hs hh hd
  · exact Lift.B2346.checked budget ht hf hs hh hd
  · exact Lift.B2347.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2348) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2349) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=2350) (by decide) (by decide) ht hf hh
  · exact Lift.B2351.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2352) (by decide) (by decide) ht hf hh
  · exact Lift.B2353.checked budget ht hf hs hh hd
  · exact Lift.B2354.checked budget ht hf hs hh hd
  · exact Lift.B2355.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2356) (by decide) (by decide) ht hf hh
  · exact Lift.B2357.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2358) (by decide) (by decide) ht hf hh
  · exact Lift.B2359.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2360) (by decide) (by decide) ht hf hh
  · exact Lift.B2361.checked budget ht hf hs hh hd
  · exact Lift.B2362.checked budget ht hf hs hh hd
  · exact Lift.B2363.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2364) (by decide) (by decide) ht hf hh
  · exact Lift.B2365.checked budget ht hf hs hh hd
  · exact squareFactor (p:=13) (b:=2366) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2367) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2368) (by decide) (by decide) ht hf hh
  · exact Lift.B2369.checked budget ht hf hs hh hd
  · exact Lift.B2370.checked budget ht hf hs hh hd
  · exact Lift.B2371.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2372) (by decide) (by decide) ht hf hh
  · exact Lift.B2373.checked budget ht hf hs hh hd
  · exact Lift.B2374.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=2375) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2376) (by decide) (by decide) ht hf hh
  · exact Lift.B2377.checked budget ht hf hs hh hd
  · exact Lift.B2378.checked budget ht hf hs hh hd
  · exact Lift.B2379.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2380) (by decide) (by decide) ht hf hh
  · exact Lift.B2381.checked budget ht hf hs hh hd
  · exact Lift.B2382.checked budget ht hf hs hh hd
  · exact Lift.B2383.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2384) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2385) (by decide) (by decide) ht hf hh
  · exact Lift.B2386.checked budget ht hf hs hh hd
  · exact Lift.B2387.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2388) (by decide) (by decide) ht hf hh
  · exact Lift.B2389.checked budget ht hf hs hh hd
  · exact Lift.B2390.checked budget ht hf hs hh hd
  · exact Lift.B2391.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2392) (by decide) (by decide) ht hf hh
  · exact Lift.B2393.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2394) (by decide) (by decide) ht hf hh
  · exact Lift.B2395.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2396) (by decide) (by decide) ht hf hh
  · exact Lift.B2397.checked budget ht hf hs hh hd
  · exact Lift.B2398.checked budget ht hf hs hh hd
  · exact Lift.B2399.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block2300
#check Erdos364.Finite.block2300
