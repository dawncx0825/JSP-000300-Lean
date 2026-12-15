import JSP300.Partition
import JSP300.LiftRun1400
import JSP300.SieveHeads1400

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block1400 (budget : Three.Budget) : Block 1400 1500 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads1400.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=1400) (by decide) (by decide) ht hf hh
  · exact Lift.B1401.checked budget ht hf hs hh hd
  · exact Lift.B1402.checked budget ht hf hs hh hd
  · exact Lift.B1403.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1404) (by decide) (by decide) ht hf hh
  · exact Lift.B1405.checked budget ht hf hs hh hd
  · exact Lift.B1406.checked budget ht hf hs hh hd
  · exact Lift.B1407.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1408) (by decide) (by decide) ht hf hh
  · exact Lift.B1409.checked budget ht hf hs hh hd
  · exact Lift.B1410.checked budget ht hf hs hh hd
  · exact Lift.B1411.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1412) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1413) (by decide) (by decide) ht hf hh
  · exact Lift.B1414.checked budget ht hf hs hh hd
  · exact Lift.B1415.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1416) (by decide) (by decide) ht hf hh
  · exact Lift.B1417.checked budget ht hf hs hh hd
  · exact Lift.B1418.checked budget ht hf hs hh hd
  · exact Lift.B1419.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1420) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=1421) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1422) (by decide) (by decide) ht hf hh
  · exact Lift.B1423.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1424) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=1425) (by decide) (by decide) ht hf hh
  · exact Lift.B1426.checked budget ht hf hs hh hd
  · exact Lift.B1427.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1428) (by decide) (by decide) ht hf hh
  · exact Lift.B1429.checked budget ht hf hs hh hd
  · exact Lift.B1430.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1431) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1432) (by decide) (by decide) ht hf hh
  · exact Lift.B1433.checked budget ht hf hs hh hd
  · exact Lift.B1434.checked budget ht hf hs hh hd
  · exact Lift.B1435.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1436) (by decide) (by decide) ht hf hh
  · exact Lift.B1437.checked budget ht hf hs hh hd
  · exact Lift.B1438.checked budget ht hf hs hh hd
  · exact Lift.B1439.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1440) (by decide) (by decide) ht hf hh
  · exact Lift.B1441.checked budget ht hf hs hh hd
  · exact Lift.B1442.checked budget ht hf hs hh hd
  · exact Lift.B1443.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1444) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=17) (b:=1445) (by decide) (by decide) ht hf hh
  · exact Lift.B1446.checked budget ht hf hs hh hd
  · exact Lift.B1447.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1448) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1449) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=1450) (by decide) (by decide) ht hf hh
  · exact Lift.B1451.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1452) (by decide) (by decide) ht hf hh
  · exact Lift.B1453.checked budget ht hf hs hh hd
  · exact Lift.B1454.checked budget ht hf hs hh hd
  · exact Lift.B1455.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1456) (by decide) (by decide) ht hf hh
  · exact Lift.B1457.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1458) (by decide) (by decide) ht hf hh
  · exact Lift.B1459.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1460) (by decide) (by decide) ht hf hh
  · exact Lift.B1461.checked budget ht hf hs hh hd
  · exact Lift.B1462.checked budget ht hf hs hh hd
  · exact Lift.B1463.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1464) (by decide) (by decide) ht hf hh
  · exact Lift.B1465.checked budget ht hf hs hh hd
  · exact Lift.B1466.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1467) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1468) (by decide) (by decide) ht hf hh
  · exact Lift.B1469.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=1470) (by decide) (by decide) ht hf hh
  · exact Lift.B1471.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1472) (by decide) (by decide) ht hf hh
  · exact Lift.B1473.checked budget ht hf hs hh hd
  · exact Lift.B1474.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=1475) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1476) (by decide) (by decide) ht hf hh
  · exact Lift.B1477.checked budget ht hf hs hh hd
  · exact Lift.B1478.checked budget ht hf hs hh hd
  · exact Lift.B1479.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1480) (by decide) (by decide) ht hf hh
  · exact Lift.B1481.checked budget ht hf hs hh hd
  · exact Lift.B1482.checked budget ht hf hs hh hd
  · exact Lift.B1483.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1484) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1485) (by decide) (by decide) ht hf hh
  · exact Lift.B1486.checked budget ht hf hs hh hd
  · exact Lift.B1487.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1488) (by decide) (by decide) ht hf hh
  · exact Lift.B1489.checked budget ht hf hs hh hd
  · exact Lift.B1490.checked budget ht hf hs hh hd
  · exact Lift.B1491.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1492) (by decide) (by decide) ht hf hh
  · exact Lift.B1493.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1494) (by decide) (by decide) ht hf hh
  · exact Lift.B1495.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1496) (by decide) (by decide) ht hf hh
  · exact Lift.B1497.checked budget ht hf hs hh hd
  · exact Lift.B1498.checked budget ht hf hs hh hd
  · exact Lift.B1499.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block1400
#check Erdos364.Finite.block1400
