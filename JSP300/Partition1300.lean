import JSP300.Partition
import JSP300.LiftRun1300
import JSP300.SieveHeads1300

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block1300 (budget : Three.Budget) : Block 1300 1400 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads1300.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=1300) (by decide) (by decide) ht hf hh
  · exact Lift.B1301.checked budget ht hf hs hh hd
  · exact Lift.B1302.checked budget ht hf hs hh hd
  · exact Lift.B1303.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1304) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1305) (by decide) (by decide) ht hf hh
  · exact Lift.B1306.checked budget ht hf hs hh hd
  · exact Lift.B1307.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1308) (by decide) (by decide) ht hf hh
  · exact Lift.B1309.checked budget ht hf hs hh hd
  · exact Lift.B1310.checked budget ht hf hs hh hd
  · exact Lift.B1311.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1312) (by decide) (by decide) ht hf hh
  · exact Lift.B1313.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1314) (by decide) (by decide) ht hf hh
  · exact Lift.B1315.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1316) (by decide) (by decide) ht hf hh
  · exact Lift.B1317.checked budget ht hf hs hh hd
  · exact Lift.B1318.checked budget ht hf hs hh hd
  · exact Lift.B1319.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1320) (by decide) (by decide) ht hf hh
  · exact Lift.B1321.checked budget ht hf hs hh hd
  · exact Lift.B1322.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1323) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1324) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=1325) (by decide) (by decide) ht hf hh
  · exact Lift.B1326.checked budget ht hf hs hh hd
  · exact Lift.B1327.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1328) (by decide) (by decide) ht hf hh
  · exact Lift.B1329.checked budget ht hf hs hh hd
  · exact Lift.B1330.checked budget ht hf hs hh hd
  · exact squareFactor (p:=11) (b:=1331) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1332) (by decide) (by decide) ht hf hh
  · exact Lift.B1333.checked budget ht hf hs hh hd
  · exact Lift.B1334.checked budget ht hf hs hh hd
  · exact Lift.B1335.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1336) (by decide) (by decide) ht hf hh
  · exact Lift.B1337.checked budget ht hf hs hh hd
  · exact Lift.B1338.checked budget ht hf hs hh hd
  · exact Lift.B1339.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1340) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1341) (by decide) (by decide) ht hf hh
  · exact Lift.B1342.checked budget ht hf hs hh hd
  · exact Lift.B1343.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1344) (by decide) (by decide) ht hf hh
  · exact Lift.B1345.checked budget ht hf hs hh hd
  · exact Lift.B1346.checked budget ht hf hs hh hd
  · exact Lift.B1347.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1348) (by decide) (by decide) ht hf hh
  · exact Lift.B1349.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1350) (by decide) (by decide) ht hf hh
  · exact Lift.B1351.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1352) (by decide) (by decide) ht hf hh
  · exact Lift.B1353.checked budget ht hf hs hh hd
  · exact Lift.B1354.checked budget ht hf hs hh hd
  · exact Lift.B1355.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1356) (by decide) (by decide) ht hf hh
  · exact Lift.B1357.checked budget ht hf hs hh hd
  · exact Lift.B1358.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1359) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1360) (by decide) (by decide) ht hf hh
  · exact Lift.B1361.checked budget ht hf hs hh hd
  · exact Lift.B1362.checked budget ht hf hs hh hd
  · exact Lift.B1363.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1364) (by decide) (by decide) ht hf hh
  · exact Lift.B1365.checked budget ht hf hs hh hd
  · exact Lift.B1366.checked budget ht hf hs hh hd
  · exact Lift.B1367.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1368) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=37) (b:=1369) (by decide) (by decide) ht hf hh
  · exact Lift.B1370.checked budget ht hf hs hh hd
  · exact Lift.B1371.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1372) (by decide) (by decide) ht hf hh
  · exact Lift.B1373.checked budget ht hf hs hh hd
  · exact Lift.B1374.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=1375) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1376) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1377) (by decide) (by decide) ht hf hh
  · exact Lift.B1378.checked budget ht hf hs hh hd
  · exact Lift.B1379.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1380) (by decide) (by decide) ht hf hh
  · exact Lift.B1381.checked budget ht hf hs hh hd
  · exact Lift.B1382.checked budget ht hf hs hh hd
  · exact Lift.B1383.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1384) (by decide) (by decide) ht hf hh
  · exact Lift.B1385.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1386) (by decide) (by decide) ht hf hh
  · exact Lift.B1387.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1388) (by decide) (by decide) ht hf hh
  · exact Lift.B1389.checked budget ht hf hs hh hd
  · exact Lift.B1390.checked budget ht hf hs hh hd
  · exact Lift.B1391.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1392) (by decide) (by decide) ht hf hh
  · exact Lift.B1393.checked budget ht hf hs hh hd
  · exact Lift.B1394.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1395) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1396) (by decide) (by decide) ht hf hh
  · exact Lift.B1397.checked budget ht hf hs hh hd
  · exact Lift.B1398.checked budget ht hf hs hh hd
  · exact Lift.B1399.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block1300
#check Erdos364.Finite.block1300
