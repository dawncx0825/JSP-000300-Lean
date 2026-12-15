import JSP300.Partition
import JSP300.LiftRun1600
import JSP300.SieveHeads1600

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block1600 (budget : Three.Budget) : Block 1600 1700 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads1600.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=1600) (by decide) (by decide) ht hf hh
  · exact Lift.B1601.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1602) (by decide) (by decide) ht hf hh
  · exact Lift.B1603.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1604) (by decide) (by decide) ht hf hh
  · exact Lift.B1605.checked budget ht hf hs hh hd
  · exact Lift.B1606.checked budget ht hf hs hh hd
  · exact Lift.B1607.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1608) (by decide) (by decide) ht hf hh
  · exact Lift.B1609.checked budget ht hf hs hh hd
  · exact Lift.B1610.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1611) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1612) (by decide) (by decide) ht hf hh
  · exact Lift.B1613.checked budget ht hf hs hh hd
  · exact Lift.B1614.checked budget ht hf hs hh hd
  · exact Lift.B1615.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1616) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=1617) (by decide) (by decide) ht hf hh
  · exact Lift.B1618.checked budget ht hf hs hh hd
  · exact Lift.B1619.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1620) (by decide) (by decide) ht hf hh
  · exact Lift.B1621.checked budget ht hf hs hh hd
  · exact Lift.B1622.checked budget ht hf hs hh hd
  · exact Lift.B1623.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1624) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=1625) (by decide) (by decide) ht hf hh
  · exact Lift.B1626.checked budget ht hf hs hh hd
  · exact Lift.B1627.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1628) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1629) (by decide) (by decide) ht hf hh
  · exact Lift.B1630.checked budget ht hf hs hh hd
  · exact Lift.B1631.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1632) (by decide) (by decide) ht hf hh
  · exact Lift.B1633.checked budget ht hf hs hh hd
  · exact Lift.B1634.checked budget ht hf hs hh hd
  · exact Lift.B1635.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1636) (by decide) (by decide) ht hf hh
  · exact Lift.B1637.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1638) (by decide) (by decide) ht hf hh
  · exact Lift.B1639.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1640) (by decide) (by decide) ht hf hh
  · exact Lift.B1641.checked budget ht hf hs hh hd
  · exact Lift.B1642.checked budget ht hf hs hh hd
  · exact Lift.B1643.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1644) (by decide) (by decide) ht hf hh
  · exact Lift.B1645.checked budget ht hf hs hh hd
  · exact Lift.B1646.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1647) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1648) (by decide) (by decide) ht hf hh
  · exact Lift.B1649.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=1650) (by decide) (by decide) ht hf hh
  · exact Lift.B1651.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1652) (by decide) (by decide) ht hf hh
  · exact Lift.B1653.checked budget ht hf hs hh hd
  · exact Lift.B1654.checked budget ht hf hs hh hd
  · exact Lift.B1655.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1656) (by decide) (by decide) ht hf hh
  · exact Lift.B1657.checked budget ht hf hs hh hd
  · exact Lift.B1658.checked budget ht hf hs hh hd
  · exact Lift.B1659.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1660) (by decide) (by decide) ht hf hh
  · exact Lift.B1661.checked budget ht hf hs hh hd
  · exact Lift.B1662.checked budget ht hf hs hh hd
  · exact Lift.B1663.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1664) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1665) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=1666) (by decide) (by decide) ht hf hh
  · exact Lift.B1667.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1668) (by decide) (by decide) ht hf hh
  · exact Lift.B1669.checked budget ht hf hs hh hd
  · exact Lift.B1670.checked budget ht hf hs hh hd
  · exact Lift.B1671.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1672) (by decide) (by decide) ht hf hh
  · exact Lift.B1673.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1674) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=1675) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1676) (by decide) (by decide) ht hf hh
  · exact Lift.B1677.checked budget ht hf hs hh hd
  · exact Lift.B1678.checked budget ht hf hs hh hd
  · exact Lift.B1679.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1680) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=41) (b:=1681) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=29) (b:=1682) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1683) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1684) (by decide) (by decide) ht hf hh
  · exact Lift.B1685.checked budget ht hf hs hh hd
  · exact Lift.B1686.checked budget ht hf hs hh hd
  · exact Lift.B1687.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1688) (by decide) (by decide) ht hf hh
  · exact Lift.B1689.checked budget ht hf hs hh hd
  · exact squareFactor (p:=13) (b:=1690) (by decide) (by decide) ht hf hh
  · exact Lift.B1691.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1692) (by decide) (by decide) ht hf hh
  · exact Lift.B1693.checked budget ht hf hs hh hd
  · exact squareFactor (p:=11) (b:=1694) (by decide) (by decide) ht hf hh
  · exact Lift.B1695.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1696) (by decide) (by decide) ht hf hh
  · exact Lift.B1697.checked budget ht hf hs hh hd
  · exact Lift.B1698.checked budget ht hf hs hh hd
  · exact Lift.B1699.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block1600
#check Erdos364.Finite.block1600
