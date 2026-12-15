import JSP300.Partition
import JSP300.LiftRun1900
import JSP300.SieveHeads1900

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block1900 (budget : Three.Budget) : Block 1900 2000 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads1900.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=1900) (by decide) (by decide) ht hf hh
  · exact Lift.B1901.checked budget ht hf hs hh hd
  · exact Lift.B1902.checked budget ht hf hs hh hd
  · exact Lift.B1903.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1904) (by decide) (by decide) ht hf hh
  · exact Lift.B1905.checked budget ht hf hs hh hd
  · exact Lift.B1906.checked budget ht hf hs hh hd
  · exact Lift.B1907.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1908) (by decide) (by decide) ht hf hh
  · exact Lift.B1909.checked budget ht hf hs hh hd
  · exact Lift.B1910.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=1911) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1912) (by decide) (by decide) ht hf hh
  · exact Lift.B1913.checked budget ht hf hs hh hd
  · exact Lift.B1914.checked budget ht hf hs hh hd
  · exact Lift.B1915.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1916) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1917) (by decide) (by decide) ht hf hh
  · exact Lift.B1918.checked budget ht hf hs hh hd
  · exact Lift.B1919.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1920) (by decide) (by decide) ht hf hh
  · exact Lift.B1921.checked budget ht hf hs hh hd
  · exact squareFactor (p:=31) (b:=1922) (by decide) (by decide) ht hf hh
  · exact Lift.B1923.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1924) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=1925) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1926) (by decide) (by decide) ht hf hh
  · exact Lift.B1927.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1928) (by decide) (by decide) ht hf hh
  · exact Lift.B1929.checked budget ht hf hs hh hd
  · exact Lift.B1930.checked budget ht hf hs hh hd
  · exact Lift.B1931.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1932) (by decide) (by decide) ht hf hh
  · exact Lift.B1933.checked budget ht hf hs hh hd
  · exact Lift.B1934.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1935) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1936) (by decide) (by decide) ht hf hh
  · exact Lift.B1937.checked budget ht hf hs hh hd
  · exact Lift.B1938.checked budget ht hf hs hh hd
  · exact Lift.B1939.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1940) (by decide) (by decide) ht hf hh
  · exact Lift.B1941.checked budget ht hf hs hh hd
  · exact Lift.B1942.checked budget ht hf hs hh hd
  · exact Lift.B1943.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1944) (by decide) (by decide) ht hf hh
  · exact Lift.B1945.checked budget ht hf hs hh hd
  · exact Lift.B1946.checked budget ht hf hs hh hd
  · exact Lift.B1947.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1948) (by decide) (by decide) ht hf hh
  · exact Lift.B1949.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=1950) (by decide) (by decide) ht hf hh
  · exact Lift.B1951.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1952) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1953) (by decide) (by decide) ht hf hh
  · exact Lift.B1954.checked budget ht hf hs hh hd
  · exact Lift.B1955.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1956) (by decide) (by decide) ht hf hh
  · exact Lift.B1957.checked budget ht hf hs hh hd
  · exact Lift.B1958.checked budget ht hf hs hh hd
  · exact Lift.B1959.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1960) (by decide) (by decide) ht hf hh
  · exact Lift.B1961.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1962) (by decide) (by decide) ht hf hh
  · exact Lift.B1963.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1964) (by decide) (by decide) ht hf hh
  · exact Lift.B1965.checked budget ht hf hs hh hd
  · exact Lift.B1966.checked budget ht hf hs hh hd
  · exact Lift.B1967.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1968) (by decide) (by decide) ht hf hh
  · exact Lift.B1969.checked budget ht hf hs hh hd
  · exact Lift.B1970.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1971) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1972) (by decide) (by decide) ht hf hh
  · exact Lift.B1973.checked budget ht hf hs hh hd
  · exact Lift.B1974.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=1975) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1976) (by decide) (by decide) ht hf hh
  · exact Lift.B1977.checked budget ht hf hs hh hd
  · exact Lift.B1978.checked budget ht hf hs hh hd
  · exact Lift.B1979.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1980) (by decide) (by decide) ht hf hh
  · exact Lift.B1981.checked budget ht hf hs hh hd
  · exact Lift.B1982.checked budget ht hf hs hh hd
  · exact Lift.B1983.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1984) (by decide) (by decide) ht hf hh
  · exact Lift.B1985.checked budget ht hf hs hh hd
  · exact Lift.B1986.checked budget ht hf hs hh hd
  · exact Lift.B1987.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1988) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1989) (by decide) (by decide) ht hf hh
  · exact Lift.B1990.checked budget ht hf hs hh hd
  · exact Lift.B1991.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1992) (by decide) (by decide) ht hf hh
  · exact Lift.B1993.checked budget ht hf hs hh hd
  · exact Lift.B1994.checked budget ht hf hs hh hd
  · exact Lift.B1995.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1996) (by decide) (by decide) ht hf hh
  · exact Lift.B1997.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1998) (by decide) (by decide) ht hf hh
  · exact Lift.B1999.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block1900
#check Erdos364.Finite.block1900
