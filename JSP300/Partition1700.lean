import JSP300.Partition
import JSP300.LiftRun1700
import JSP300.SieveHeads1700

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block1700 (budget : Three.Budget) : Block 1700 1800 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads1700.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=1700) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1701) (by decide) (by decide) ht hf hh
  · exact Lift.B1702.checked budget ht hf hs hh hd
  · exact Lift.B1703.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1704) (by decide) (by decide) ht hf hh
  · exact Lift.B1705.checked budget ht hf hs hh hd
  · exact Lift.B1706.checked budget ht hf hs hh hd
  · exact Lift.B1707.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1708) (by decide) (by decide) ht hf hh
  · exact Lift.B1709.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1710) (by decide) (by decide) ht hf hh
  · exact Lift.B1711.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1712) (by decide) (by decide) ht hf hh
  · exact Lift.B1713.checked budget ht hf hs hh hd
  · exact Lift.B1714.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=1715) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1716) (by decide) (by decide) ht hf hh
  · exact Lift.B1717.checked budget ht hf hs hh hd
  · exact Lift.B1718.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1719) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1720) (by decide) (by decide) ht hf hh
  · exact Lift.B1721.checked budget ht hf hs hh hd
  · exact Lift.B1722.checked budget ht hf hs hh hd
  · exact Lift.B1723.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1724) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=1725) (by decide) (by decide) ht hf hh
  · exact Lift.B1726.checked budget ht hf hs hh hd
  · exact Lift.B1727.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1728) (by decide) (by decide) ht hf hh
  · exact Lift.B1729.checked budget ht hf hs hh hd
  · exact Lift.B1730.checked budget ht hf hs hh hd
  · exact Lift.B1731.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1732) (by decide) (by decide) ht hf hh
  · exact Lift.B1733.checked budget ht hf hs hh hd
  · exact squareFactor (p:=17) (b:=1734) (by decide) (by decide) ht hf hh
  · exact Lift.B1735.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1736) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1737) (by decide) (by decide) ht hf hh
  · exact Lift.B1738.checked budget ht hf hs hh hd
  · exact Lift.B1739.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1740) (by decide) (by decide) ht hf hh
  · exact Lift.B1741.checked budget ht hf hs hh hd
  · exact Lift.B1742.checked budget ht hf hs hh hd
  · exact Lift.B1743.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1744) (by decide) (by decide) ht hf hh
  · exact Lift.B1745.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1746) (by decide) (by decide) ht hf hh
  · exact Lift.B1747.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1748) (by decide) (by decide) ht hf hh
  · exact Lift.B1749.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=1750) (by decide) (by decide) ht hf hh
  · exact Lift.B1751.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1752) (by decide) (by decide) ht hf hh
  · exact Lift.B1753.checked budget ht hf hs hh hd
  · exact Lift.B1754.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1755) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1756) (by decide) (by decide) ht hf hh
  · exact Lift.B1757.checked budget ht hf hs hh hd
  · exact Lift.B1758.checked budget ht hf hs hh hd
  · exact Lift.B1759.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1760) (by decide) (by decide) ht hf hh
  · exact Lift.B1761.checked budget ht hf hs hh hd
  · exact Lift.B1762.checked budget ht hf hs hh hd
  · exact Lift.B1763.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1764) (by decide) (by decide) ht hf hh
  · exact Lift.B1765.checked budget ht hf hs hh hd
  · exact Lift.B1766.checked budget ht hf hs hh hd
  · exact Lift.B1767.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1768) (by decide) (by decide) ht hf hh
  · exact Lift.B1769.checked budget ht hf hs hh hd
  · exact Lift.B1770.checked budget ht hf hs hh hd
  · exact Lift.B1771.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1772) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1773) (by decide) (by decide) ht hf hh
  · exact Lift.B1774.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=1775) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1776) (by decide) (by decide) ht hf hh
  · exact Lift.B1777.checked budget ht hf hs hh hd
  · exact Lift.B1778.checked budget ht hf hs hh hd
  · exact Lift.B1779.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1780) (by decide) (by decide) ht hf hh
  · exact Lift.B1781.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1782) (by decide) (by decide) ht hf hh
  · exact Lift.B1783.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1784) (by decide) (by decide) ht hf hh
  · exact Lift.B1785.checked budget ht hf hs hh hd
  · exact Lift.B1786.checked budget ht hf hs hh hd
  · exact Lift.B1787.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1788) (by decide) (by decide) ht hf hh
  · exact Lift.B1789.checked budget ht hf hs hh hd
  · exact Lift.B1790.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1791) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1792) (by decide) (by decide) ht hf hh
  · exact Lift.B1793.checked budget ht hf hs hh hd
  · exact Lift.B1794.checked budget ht hf hs hh hd
  · exact Lift.B1795.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1796) (by decide) (by decide) ht hf hh
  · exact Lift.B1797.checked budget ht hf hs hh hd
  · exact Lift.B1798.checked budget ht hf hs hh hd
  · exact Lift.B1799.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block1700
#check Erdos364.Finite.block1700
