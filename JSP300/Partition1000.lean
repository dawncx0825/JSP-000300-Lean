import JSP300.Partition
import JSP300.LiftRun1000
import JSP300.SieveHeads1000

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block1000 (budget : Three.Budget) : Block 1000 1100 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads1000.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=1000) (by decide) (by decide) ht hf hh
  · exact Lift.B1001.checked budget ht hf hs hh hd
  · exact Lift.B1002.checked budget ht hf hs hh hd
  · exact Lift.B1003.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1004) (by decide) (by decide) ht hf hh
  · exact Lift.B1005.checked budget ht hf hs hh hd
  · exact Lift.B1006.checked budget ht hf hs hh hd
  · exact Lift.B1007.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1008) (by decide) (by decide) ht hf hh
  · exact Lift.B1009.checked budget ht hf hs hh hd
  · exact Lift.B1010.checked budget ht hf hs hh hd
  · exact Lift.B1011.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1012) (by decide) (by decide) ht hf hh
  · exact Lift.B1013.checked budget ht hf hs hh hd
  · exact squareFactor (p:=13) (b:=1014) (by decide) (by decide) ht hf hh
  · exact Lift.B1015.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1016) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1017) (by decide) (by decide) ht hf hh
  · exact Lift.B1018.checked budget ht hf hs hh hd
  · exact Lift.B1019.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1020) (by decide) (by decide) ht hf hh
  · exact Lift.B1021.checked budget ht hf hs hh hd
  · exact Lift.B1022.checked budget ht hf hs hh hd
  · exact Lift.B1023.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1024) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=1025) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1026) (by decide) (by decide) ht hf hh
  · exact Lift.B1027.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1028) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=1029) (by decide) (by decide) ht hf hh
  · exact Lift.B1030.checked budget ht hf hs hh hd
  · exact Lift.B1031.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1032) (by decide) (by decide) ht hf hh
  · exact Lift.B1033.checked budget ht hf hs hh hd
  · exact Lift.B1034.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1035) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1036) (by decide) (by decide) ht hf hh
  · exact Lift.B1037.checked budget ht hf hs hh hd
  · exact Lift.B1038.checked budget ht hf hs hh hd
  · exact Lift.B1039.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1040) (by decide) (by decide) ht hf hh
  · exact Lift.B1041.checked budget ht hf hs hh hd
  · exact Lift.B1042.checked budget ht hf hs hh hd
  · exact Lift.B1043.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1044) (by decide) (by decide) ht hf hh
  · exact Lift.B1045.checked budget ht hf hs hh hd
  · exact Lift.B1046.checked budget ht hf hs hh hd
  · exact Lift.B1047.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1048) (by decide) (by decide) ht hf hh
  · exact Lift.B1049.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=1050) (by decide) (by decide) ht hf hh
  · exact Lift.B1051.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1052) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1053) (by decide) (by decide) ht hf hh
  · exact Lift.B1054.checked budget ht hf hs hh hd
  · exact Lift.B1055.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1056) (by decide) (by decide) ht hf hh
  · exact Lift.B1057.checked budget ht hf hs hh hd
  · exact squareFactor (p:=23) (b:=1058) (by decide) (by decide) ht hf hh
  · exact Lift.B1059.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1060) (by decide) (by decide) ht hf hh
  · exact Lift.B1061.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1062) (by decide) (by decide) ht hf hh
  · exact Lift.B1063.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1064) (by decide) (by decide) ht hf hh
  · exact Lift.B1065.checked budget ht hf hs hh hd
  · exact Lift.B1066.checked budget ht hf hs hh hd
  · exact Lift.B1067.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1068) (by decide) (by decide) ht hf hh
  · exact Lift.B1069.checked budget ht hf hs hh hd
  · exact Lift.B1070.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1071) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1072) (by decide) (by decide) ht hf hh
  · exact Lift.B1073.checked budget ht hf hs hh hd
  · exact Lift.B1074.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=1075) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1076) (by decide) (by decide) ht hf hh
  · exact Lift.B1077.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=1078) (by decide) (by decide) ht hf hh
  · exact Lift.B1079.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1080) (by decide) (by decide) ht hf hh
  · exact Lift.B1081.checked budget ht hf hs hh hd
  · exact Lift.B1082.checked budget ht hf hs hh hd
  · exact squareFactor (p:=19) (b:=1083) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=1084) (by decide) (by decide) ht hf hh
  · exact Lift.B1085.checked budget ht hf hs hh hd
  · exact Lift.B1086.checked budget ht hf hs hh hd
  · exact Lift.B1087.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1088) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=1089) (by decide) (by decide) ht hf hh
  · exact Lift.B1090.checked budget ht hf hs hh hd
  · exact Lift.B1091.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1092) (by decide) (by decide) ht hf hh
  · exact Lift.B1093.checked budget ht hf hs hh hd
  · exact Lift.B1094.checked budget ht hf hs hh hd
  · exact Lift.B1095.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=1096) (by decide) (by decide) ht hf hh
  · exact Lift.B1097.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=1098) (by decide) (by decide) ht hf hh
  · exact Lift.B1099.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block1000
#check Erdos364.Finite.block1000
