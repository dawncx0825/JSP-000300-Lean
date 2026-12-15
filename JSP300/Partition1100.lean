import JSP300.Partition
import JSP300.LiftRun1100
import JSP300.SieveHeads1100

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block1100 (budget : Three.Budget) : Block 1100 1200 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads1100.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=1100) (by decide) (by decide) ht hf hh
  · exact Lift.B1101.checked budget ht hf hs hh hd
  · exact Lift.B1102.checked budget ht hf hs hh hd
  · exact Lift.B1103.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1104) (by decide) (by decide) ht hf hh
  · exact Lift.B1105.checked budget ht hf hs hh hd
  · exact Lift.B1106.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1107) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1108) (by decide) (by decide) ht hf hh
  · exact Lift.B1109.checked budget ht hf hs hh hd
  · exact Lift.B1110.checked budget ht hf hs hh hd
  · exact Lift.B1111.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1112) (by decide) (by decide) ht hf hh
  · exact Lift.B1113.checked budget ht hf hs hh hd
  · exact Lift.B1114.checked budget ht hf hs hh hd
  · exact Lift.B1115.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1116) (by decide) (by decide) ht hf hh
  · exact Lift.B1117.checked budget ht hf hs hh hd
  · exact Lift.B1118.checked budget ht hf hs hh hd
  · exact Lift.B1119.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1120) (by decide) (by decide) ht hf hh
  · exact Lift.B1121.checked budget ht hf hs hh hd
  · exact Lift.B1122.checked budget ht hf hs hh hd
  · exact Lift.B1123.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1124) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1125) (by decide) (by decide) ht hf hh
  · exact Lift.B1126.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=1127) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1128) (by decide) (by decide) ht hf hh
  · exact Lift.B1129.checked budget ht hf hs hh hd
  · exact Lift.B1130.checked budget ht hf hs hh hd
  · exact Lift.B1131.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1132) (by decide) (by decide) ht hf hh
  · exact Lift.B1133.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1134) (by decide) (by decide) ht hf hh
  · exact Lift.B1135.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1136) (by decide) (by decide) ht hf hh
  · exact Lift.B1137.checked budget ht hf hs hh hd
  · exact Lift.B1138.checked budget ht hf hs hh hd
  · exact Lift.B1139.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1140) (by decide) (by decide) ht hf hh
  · exact Lift.B1141.checked budget ht hf hs hh hd
  · exact Lift.B1142.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1143) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1144) (by decide) (by decide) ht hf hh
  · exact Lift.B1145.checked budget ht hf hs hh hd
  · exact Lift.B1146.checked budget ht hf hs hh hd
  · exact Lift.B1147.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1148) (by decide) (by decide) ht hf hh
  · exact Lift.B1149.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=1150) (by decide) (by decide) ht hf hh
  · exact Lift.B1151.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1152) (by decide) (by decide) ht hf hh
  · exact Lift.B1153.checked budget ht hf hs hh hd
  · exact Lift.B1154.checked budget ht hf hs hh hd
  · exact Lift.B1155.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1156) (by decide) (by decide) ht hf hh
  · exact Lift.B1157.checked budget ht hf hs hh hd
  · exact Lift.B1158.checked budget ht hf hs hh hd
  · exact Lift.B1159.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1160) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1161) (by decide) (by decide) ht hf hh
  · exact Lift.B1162.checked budget ht hf hs hh hd
  · exact Lift.B1163.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1164) (by decide) (by decide) ht hf hh
  · exact Lift.B1165.checked budget ht hf hs hh hd
  · exact Lift.B1166.checked budget ht hf hs hh hd
  · exact Lift.B1167.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1168) (by decide) (by decide) ht hf hh
  · exact Lift.B1169.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1170) (by decide) (by decide) ht hf hh
  · exact Lift.B1171.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1172) (by decide) (by decide) ht hf hh
  · exact Lift.B1173.checked budget ht hf hs hh hd
  · exact Lift.B1174.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=1175) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1176) (by decide) (by decide) ht hf hh
  · exact Lift.B1177.checked budget ht hf hs hh hd
  · exact Lift.B1178.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1179) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1180) (by decide) (by decide) ht hf hh
  · exact Lift.B1181.checked budget ht hf hs hh hd
  · exact Lift.B1182.checked budget ht hf hs hh hd
  · exact squareFactor (p:=13) (b:=1183) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1184) (by decide) (by decide) ht hf hh
  · exact Lift.B1185.checked budget ht hf hs hh hd
  · exact Lift.B1186.checked budget ht hf hs hh hd
  · exact Lift.B1187.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1188) (by decide) (by decide) ht hf hh
  · exact Lift.B1189.checked budget ht hf hs hh hd
  · exact Lift.B1190.checked budget ht hf hs hh hd
  · exact Lift.B1191.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1192) (by decide) (by decide) ht hf hh
  · exact Lift.B1193.checked budget ht hf hs hh hd
  · exact Lift.B1194.checked budget ht hf hs hh hd
  · exact Lift.B1195.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1196) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1197) (by decide) (by decide) ht hf hh
  · exact Lift.B1198.checked budget ht hf hs hh hd
  · exact Lift.B1199.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block1100
#check Erdos364.Finite.block1100
