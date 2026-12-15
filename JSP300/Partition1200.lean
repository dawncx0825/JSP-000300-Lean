import JSP300.Partition
import JSP300.LiftRun1200
import JSP300.SieveHeads1200

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block1200 (budget : Three.Budget) : Block 1200 1300 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads1200.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=1200) (by decide) (by decide) ht hf hh
  · exact Lift.B1201.checked budget ht hf hs hh hd
  · exact Lift.B1202.checked budget ht hf hs hh hd
  · exact Lift.B1203.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1204) (by decide) (by decide) ht hf hh
  · exact Lift.B1205.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1206) (by decide) (by decide) ht hf hh
  · exact Lift.B1207.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1208) (by decide) (by decide) ht hf hh
  · exact Lift.B1209.checked budget ht hf hs hh hd
  · exact squareFactor (p:=11) (b:=1210) (by decide) (by decide) ht hf hh
  · exact Lift.B1211.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1212) (by decide) (by decide) ht hf hh
  · exact Lift.B1213.checked budget ht hf hs hh hd
  · exact Lift.B1214.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1215) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1216) (by decide) (by decide) ht hf hh
  · exact Lift.B1217.checked budget ht hf hs hh hd
  · exact Lift.B1218.checked budget ht hf hs hh hd
  · exact Lift.B1219.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1220) (by decide) (by decide) ht hf hh
  · exact Lift.B1221.checked budget ht hf hs hh hd
  · exact Lift.B1222.checked budget ht hf hs hh hd
  · exact Lift.B1223.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1224) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=1225) (by decide) (by decide) ht hf hh
  · exact Lift.B1226.checked budget ht hf hs hh hd
  · exact Lift.B1227.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1228) (by decide) (by decide) ht hf hh
  · exact Lift.B1229.checked budget ht hf hs hh hd
  · exact Lift.B1230.checked budget ht hf hs hh hd
  · exact Lift.B1231.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1232) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1233) (by decide) (by decide) ht hf hh
  · exact Lift.B1234.checked budget ht hf hs hh hd
  · exact Lift.B1235.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1236) (by decide) (by decide) ht hf hh
  · exact Lift.B1237.checked budget ht hf hs hh hd
  · exact Lift.B1238.checked budget ht hf hs hh hd
  · exact Lift.B1239.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1240) (by decide) (by decide) ht hf hh
  · exact Lift.B1241.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1242) (by decide) (by decide) ht hf hh
  · exact Lift.B1243.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1244) (by decide) (by decide) ht hf hh
  · exact Lift.B1245.checked budget ht hf hs hh hd
  · exact Lift.B1246.checked budget ht hf hs hh hd
  · exact Lift.B1247.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1248) (by decide) (by decide) ht hf hh
  · exact Lift.B1249.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=1250) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1251) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1252) (by decide) (by decide) ht hf hh
  · exact Lift.B1253.checked budget ht hf hs hh hd
  · exact Lift.B1254.checked budget ht hf hs hh hd
  · exact Lift.B1255.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1256) (by decide) (by decide) ht hf hh
  · exact Lift.B1257.checked budget ht hf hs hh hd
  · exact Lift.B1258.checked budget ht hf hs hh hd
  · exact Lift.B1259.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1260) (by decide) (by decide) ht hf hh
  · exact Lift.B1261.checked budget ht hf hs hh hd
  · exact Lift.B1262.checked budget ht hf hs hh hd
  · exact Lift.B1263.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1264) (by decide) (by decide) ht hf hh
  · exact Lift.B1265.checked budget ht hf hs hh hd
  · exact Lift.B1266.checked budget ht hf hs hh hd
  · exact Lift.B1267.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1268) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1269) (by decide) (by decide) ht hf hh
  · exact Lift.B1270.checked budget ht hf hs hh hd
  · exact Lift.B1271.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1272) (by decide) (by decide) ht hf hh
  · exact Lift.B1273.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=1274) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=1275) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1276) (by decide) (by decide) ht hf hh
  · exact Lift.B1277.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1278) (by decide) (by decide) ht hf hh
  · exact Lift.B1279.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1280) (by decide) (by decide) ht hf hh
  · exact Lift.B1281.checked budget ht hf hs hh hd
  · exact Lift.B1282.checked budget ht hf hs hh hd
  · exact Lift.B1283.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1284) (by decide) (by decide) ht hf hh
  · exact Lift.B1285.checked budget ht hf hs hh hd
  · exact Lift.B1286.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1287) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1288) (by decide) (by decide) ht hf hh
  · exact Lift.B1289.checked budget ht hf hs hh hd
  · exact Lift.B1290.checked budget ht hf hs hh hd
  · exact Lift.B1291.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1292) (by decide) (by decide) ht hf hh
  · exact Lift.B1293.checked budget ht hf hs hh hd
  · exact Lift.B1294.checked budget ht hf hs hh hd
  · exact Lift.B1295.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1296) (by decide) (by decide) ht hf hh
  · exact Lift.B1297.checked budget ht hf hs hh hd
  · exact Lift.B1298.checked budget ht hf hs hh hd
  · exact Lift.B1299.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block1200
#check Erdos364.Finite.block1200
