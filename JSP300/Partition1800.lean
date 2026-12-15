import JSP300.Partition
import JSP300.LiftRun1800
import JSP300.SieveHeads1800

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block1800 (budget : Three.Budget) : Block 1800 1900 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads1800.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=1800) (by decide) (by decide) ht hf hh
  · exact Lift.B1801.checked budget ht hf hs hh hd
  · exact Lift.B1802.checked budget ht hf hs hh hd
  · exact Lift.B1803.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1804) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=19) (b:=1805) (by decide) (by decide) ht hf hh
  · exact Lift.B1806.checked budget ht hf hs hh hd
  · exact Lift.B1807.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1808) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1809) (by decide) (by decide) ht hf hh
  · exact Lift.B1810.checked budget ht hf hs hh hd
  · exact Lift.B1811.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1812) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=1813) (by decide) (by decide) ht hf hh
  · exact Lift.B1814.checked budget ht hf hs hh hd
  · exact squareFactor (p:=11) (b:=1815) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1816) (by decide) (by decide) ht hf hh
  · exact Lift.B1817.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1818) (by decide) (by decide) ht hf hh
  · exact Lift.B1819.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1820) (by decide) (by decide) ht hf hh
  · exact Lift.B1821.checked budget ht hf hs hh hd
  · exact Lift.B1822.checked budget ht hf hs hh hd
  · exact Lift.B1823.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1824) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=1825) (by decide) (by decide) ht hf hh
  · exact Lift.B1826.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1827) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1828) (by decide) (by decide) ht hf hh
  · exact Lift.B1829.checked budget ht hf hs hh hd
  · exact Lift.B1830.checked budget ht hf hs hh hd
  · exact Lift.B1831.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1832) (by decide) (by decide) ht hf hh
  · exact Lift.B1833.checked budget ht hf hs hh hd
  · exact Lift.B1834.checked budget ht hf hs hh hd
  · exact Lift.B1835.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1836) (by decide) (by decide) ht hf hh
  · exact Lift.B1837.checked budget ht hf hs hh hd
  · exact Lift.B1838.checked budget ht hf hs hh hd
  · exact Lift.B1839.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1840) (by decide) (by decide) ht hf hh
  · exact Lift.B1841.checked budget ht hf hs hh hd
  · exact Lift.B1842.checked budget ht hf hs hh hd
  · exact Lift.B1843.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1844) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1845) (by decide) (by decide) ht hf hh
  · exact Lift.B1846.checked budget ht hf hs hh hd
  · exact Lift.B1847.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1848) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=43) (b:=1849) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=1850) (by decide) (by decide) ht hf hh
  · exact Lift.B1851.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1852) (by decide) (by decide) ht hf hh
  · exact Lift.B1853.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1854) (by decide) (by decide) ht hf hh
  · exact Lift.B1855.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1856) (by decide) (by decide) ht hf hh
  · exact Lift.B1857.checked budget ht hf hs hh hd
  · exact Lift.B1858.checked budget ht hf hs hh hd
  · exact squareFactor (p:=13) (b:=1859) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1860) (by decide) (by decide) ht hf hh
  · exact Lift.B1861.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=1862) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1863) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1864) (by decide) (by decide) ht hf hh
  · exact Lift.B1865.checked budget ht hf hs hh hd
  · exact Lift.B1866.checked budget ht hf hs hh hd
  · exact Lift.B1867.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1868) (by decide) (by decide) ht hf hh
  · exact Lift.B1869.checked budget ht hf hs hh hd
  · exact Lift.B1870.checked budget ht hf hs hh hd
  · exact Lift.B1871.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1872) (by decide) (by decide) ht hf hh
  · exact Lift.B1873.checked budget ht hf hs hh hd
  · exact Lift.B1874.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=1875) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1876) (by decide) (by decide) ht hf hh
  · exact Lift.B1877.checked budget ht hf hs hh hd
  · exact Lift.B1878.checked budget ht hf hs hh hd
  · exact Lift.B1879.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1880) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1881) (by decide) (by decide) ht hf hh
  · exact Lift.B1882.checked budget ht hf hs hh hd
  · exact Lift.B1883.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1884) (by decide) (by decide) ht hf hh
  · exact Lift.B1885.checked budget ht hf hs hh hd
  · exact Lift.B1886.checked budget ht hf hs hh hd
  · exact Lift.B1887.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1888) (by decide) (by decide) ht hf hh
  · exact Lift.B1889.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1890) (by decide) (by decide) ht hf hh
  · exact Lift.B1891.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1892) (by decide) (by decide) ht hf hh
  · exact Lift.B1893.checked budget ht hf hs hh hd
  · exact Lift.B1894.checked budget ht hf hs hh hd
  · exact Lift.B1895.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1896) (by decide) (by decide) ht hf hh
  · exact Lift.B1897.checked budget ht hf hs hh hd
  · exact Lift.B1898.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1899) (by decide) (by decide) ht hf hh

end Erdos364.Finite
#print axioms Erdos364.Finite.block1800
#check Erdos364.Finite.block1800
