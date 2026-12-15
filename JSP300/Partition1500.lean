import JSP300.Partition
import JSP300.LiftRun1500
import JSP300.SieveHeads1500

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block1500 (budget : Three.Budget) : Block 1500 1600 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads1500.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=1500) (by decide) (by decide) ht hf hh
  · exact Lift.B1501.checked budget ht hf hs hh hd
  · exact Lift.B1502.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1503) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1504) (by decide) (by decide) ht hf hh
  · exact Lift.B1505.checked budget ht hf hs hh hd
  · exact Lift.B1506.checked budget ht hf hs hh hd
  · exact Lift.B1507.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1508) (by decide) (by decide) ht hf hh
  · exact Lift.B1509.checked budget ht hf hs hh hd
  · exact Lift.B1510.checked budget ht hf hs hh hd
  · exact Lift.B1511.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1512) (by decide) (by decide) ht hf hh
  · exact Lift.B1513.checked budget ht hf hs hh hd
  · exact Lift.B1514.checked budget ht hf hs hh hd
  · exact Lift.B1515.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1516) (by decide) (by decide) ht hf hh
  · exact Lift.B1517.checked budget ht hf hs hh hd
  · exact Lift.B1518.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=1519) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1520) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1521) (by decide) (by decide) ht hf hh
  · exact Lift.B1522.checked budget ht hf hs hh hd
  · exact Lift.B1523.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1524) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=1525) (by decide) (by decide) ht hf hh
  · exact Lift.B1526.checked budget ht hf hs hh hd
  · exact Lift.B1527.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1528) (by decide) (by decide) ht hf hh
  · exact Lift.B1529.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1530) (by decide) (by decide) ht hf hh
  · exact Lift.B1531.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1532) (by decide) (by decide) ht hf hh
  · exact Lift.B1533.checked budget ht hf hs hh hd
  · exact Lift.B1534.checked budget ht hf hs hh hd
  · exact Lift.B1535.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1536) (by decide) (by decide) ht hf hh
  · exact Lift.B1537.checked budget ht hf hs hh hd
  · exact Lift.B1538.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1539) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1540) (by decide) (by decide) ht hf hh
  · exact Lift.B1541.checked budget ht hf hs hh hd
  · exact Lift.B1542.checked budget ht hf hs hh hd
  · exact Lift.B1543.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1544) (by decide) (by decide) ht hf hh
  · exact Lift.B1545.checked budget ht hf hs hh hd
  · exact Lift.B1546.checked budget ht hf hs hh hd
  · exact Lift.B1547.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1548) (by decide) (by decide) ht hf hh
  · exact Lift.B1549.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=1550) (by decide) (by decide) ht hf hh
  · exact Lift.B1551.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1552) (by decide) (by decide) ht hf hh
  · exact Lift.B1553.checked budget ht hf hs hh hd
  · exact Lift.B1554.checked budget ht hf hs hh hd
  · exact Lift.B1555.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1556) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1557) (by decide) (by decide) ht hf hh
  · exact Lift.B1558.checked budget ht hf hs hh hd
  · exact Lift.B1559.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1560) (by decide) (by decide) ht hf hh
  · exact Lift.B1561.checked budget ht hf hs hh hd
  · exact Lift.B1562.checked budget ht hf hs hh hd
  · exact Lift.B1563.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1564) (by decide) (by decide) ht hf hh
  · exact Lift.B1565.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1566) (by decide) (by decide) ht hf hh
  · exact Lift.B1567.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1568) (by decide) (by decide) ht hf hh
  · exact Lift.B1569.checked budget ht hf hs hh hd
  · exact Lift.B1570.checked budget ht hf hs hh hd
  · exact Lift.B1571.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1572) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=11) (b:=1573) (by decide) (by decide) ht hf hh
  · exact Lift.B1574.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1575) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1576) (by decide) (by decide) ht hf hh
  · exact Lift.B1577.checked budget ht hf hs hh hd
  · exact Lift.B1578.checked budget ht hf hs hh hd
  · exact Lift.B1579.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1580) (by decide) (by decide) ht hf hh
  · exact Lift.B1581.checked budget ht hf hs hh hd
  · exact Lift.B1582.checked budget ht hf hs hh hd
  · exact Lift.B1583.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1584) (by decide) (by decide) ht hf hh
  · exact Lift.B1585.checked budget ht hf hs hh hd
  · exact Lift.B1586.checked budget ht hf hs hh hd
  · exact squareFactor (p:=23) (b:=1587) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1588) (by decide) (by decide) ht hf hh
  · exact Lift.B1589.checked budget ht hf hs hh hd
  · exact Lift.B1590.checked budget ht hf hs hh hd
  · exact Lift.B1591.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1592) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1593) (by decide) (by decide) ht hf hh
  · exact Lift.B1594.checked budget ht hf hs hh hd
  · exact Lift.B1595.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1596) (by decide) (by decide) ht hf hh
  · exact Lift.B1597.checked budget ht hf hs hh hd
  · exact Lift.B1598.checked budget ht hf hs hh hd
  · exact Lift.B1599.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block1500
#check Erdos364.Finite.block1500
