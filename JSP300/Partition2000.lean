import JSP300.Partition
import JSP300.LiftRun2000
import JSP300.SieveHeads2000

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block2000 (budget : Three.Budget) : Block 2000 2100 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads2000.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=2000) (by decide) (by decide) ht hf hh
  · exact Lift.B2001.checked budget ht hf hs hh hd
  · exact Lift.B2002.checked budget ht hf hs hh hd
  · exact Lift.B2003.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2004) (by decide) (by decide) ht hf hh
  · exact Lift.B2005.checked budget ht hf hs hh hd
  · exact Lift.B2006.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2007) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2008) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=2009) (by decide) (by decide) ht hf hh
  · exact Lift.B2010.checked budget ht hf hs hh hd
  · exact Lift.B2011.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2012) (by decide) (by decide) ht hf hh
  · exact Lift.B2013.checked budget ht hf hs hh hd
  · exact Lift.B2014.checked budget ht hf hs hh hd
  · exact Lift.B2015.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2016) (by decide) (by decide) ht hf hh
  · exact Lift.B2017.checked budget ht hf hs hh hd
  · exact Lift.B2018.checked budget ht hf hs hh hd
  · exact Lift.B2019.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2020) (by decide) (by decide) ht hf hh
  · exact Lift.B2021.checked budget ht hf hs hh hd
  · exact Lift.B2022.checked budget ht hf hs hh hd
  · exact squareFactor (p:=17) (b:=2023) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2024) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2025) (by decide) (by decide) ht hf hh
  · exact Lift.B2026.checked budget ht hf hs hh hd
  · exact Lift.B2027.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2028) (by decide) (by decide) ht hf hh
  · exact Lift.B2029.checked budget ht hf hs hh hd
  · exact Lift.B2030.checked budget ht hf hs hh hd
  · exact Lift.B2031.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2032) (by decide) (by decide) ht hf hh
  · exact Lift.B2033.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2034) (by decide) (by decide) ht hf hh
  · exact Lift.B2035.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2036) (by decide) (by decide) ht hf hh
  · exact Lift.B2037.checked budget ht hf hs hh hd
  · exact Lift.B2038.checked budget ht hf hs hh hd
  · exact Lift.B2039.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2040) (by decide) (by decide) ht hf hh
  · exact Lift.B2041.checked budget ht hf hs hh hd
  · exact Lift.B2042.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2043) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2044) (by decide) (by decide) ht hf hh
  · exact Lift.B2045.checked budget ht hf hs hh hd
  · exact Lift.B2046.checked budget ht hf hs hh hd
  · exact Lift.B2047.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2048) (by decide) (by decide) ht hf hh
  · exact Lift.B2049.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=2050) (by decide) (by decide) ht hf hh
  · exact Lift.B2051.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2052) (by decide) (by decide) ht hf hh
  · exact Lift.B2053.checked budget ht hf hs hh hd
  · exact Lift.B2054.checked budget ht hf hs hh hd
  · exact Lift.B2055.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2056) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=11) (b:=2057) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=2058) (by decide) (by decide) ht hf hh
  · exact Lift.B2059.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2060) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2061) (by decide) (by decide) ht hf hh
  · exact Lift.B2062.checked budget ht hf hs hh hd
  · exact Lift.B2063.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2064) (by decide) (by decide) ht hf hh
  · exact Lift.B2065.checked budget ht hf hs hh hd
  · exact Lift.B2066.checked budget ht hf hs hh hd
  · exact Lift.B2067.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2068) (by decide) (by decide) ht hf hh
  · exact Lift.B2069.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2070) (by decide) (by decide) ht hf hh
  · exact Lift.B2071.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2072) (by decide) (by decide) ht hf hh
  · exact Lift.B2073.checked budget ht hf hs hh hd
  · exact Lift.B2074.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=2075) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2076) (by decide) (by decide) ht hf hh
  · exact Lift.B2077.checked budget ht hf hs hh hd
  · exact Lift.B2078.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2079) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2080) (by decide) (by decide) ht hf hh
  · exact Lift.B2081.checked budget ht hf hs hh hd
  · exact Lift.B2082.checked budget ht hf hs hh hd
  · exact Lift.B2083.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2084) (by decide) (by decide) ht hf hh
  · exact Lift.B2085.checked budget ht hf hs hh hd
  · exact Lift.B2086.checked budget ht hf hs hh hd
  · exact Lift.B2087.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2088) (by decide) (by decide) ht hf hh
  · exact Lift.B2089.checked budget ht hf hs hh hd
  · exact Lift.B2090.checked budget ht hf hs hh hd
  · exact Lift.B2091.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2092) (by decide) (by decide) ht hf hh
  · exact Lift.B2093.checked budget ht hf hs hh hd
  · exact Lift.B2094.checked budget ht hf hs hh hd
  · exact Lift.B2095.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2096) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2097) (by decide) (by decide) ht hf hh
  · exact Lift.B2098.checked budget ht hf hs hh hd
  · exact Lift.B2099.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block2000
#check Erdos364.Finite.block2000
