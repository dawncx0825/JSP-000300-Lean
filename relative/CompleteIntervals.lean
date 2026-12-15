import JSP300.PartitionForms5
import JSP300.Partition64
import JSP300.Partition128
import JSP300.Partition400
import JSP300.Partition500
import JSP300.Partition600
import JSP300.Partition700
import JSP300.Partition800
import JSP300.Partition900
import JSP300.Partition1000
import JSP300.Partition1100
import JSP300.Partition1200
import JSP300.Partition1300
import JSP300.Partition1400
import JSP300.Partition1500
import JSP300.Partition1600
import JSP300.Partition1700
import JSP300.Partition1800
import JSP300.Partition1900
import JSP300.Partition2000
import JSP300.Partition2100
import JSP300.Partition2200
import JSP300.Partition2300
import JSP300.Partition2400
import JSP300.Partition2500
import JSP300.Partition2600
import JSP300.Partition2700
import JSP300.Partition2800
import JSP300.Partition2900
import JSP300.Partition3000
import JSP300.Partition3100
import JSP300.Partition3200
import JSP300.Partition3300
import JSP300.Partition3400
import JSP300.Partition3500
import JSP300.Partition3600
import JSP300.Partition3700
import JSP300.Partition3800
import JSP300.Partition3900
import JSP300.Partition4000

namespace Erdos364.Finite

theorem lowerRange (h : Three.Budget) (middle : Block 32 64) : Block 5 257 :=
  let h0 : Block 5 257 := (join (join (forms5 h) middle) (join (block64 h) (block128 h)))
  h0

theorem upperRange (h : Three.Budget) : Block 400 4096 :=
  let h0 : Block 400 900 := (join (join (block400 h) (block500 h)) (join (block600 h) (join (block700 h) (block800 h))))
  let h5 : Block 900 1400 := (join (join (block900 h) (block1000 h)) (join (block1100 h) (join (block1200 h) (block1300 h))))
  let h10 : Block 1400 1900 := (join (join (block1400 h) (block1500 h)) (join (block1600 h) (join (block1700 h) (block1800 h))))
  let h15 : Block 1900 2400 := (join (join (block1900 h) (block2000 h)) (join (block2100 h) (join (block2200 h) (block2300 h))))
  let h20 : Block 2400 2900 := (join (join (block2400 h) (block2500 h)) (join (block2600 h) (join (block2700 h) (block2800 h))))
  let h25 : Block 2900 3400 := (join (join (block2900 h) (block3000 h)) (join (block3100 h) (join (block3200 h) (block3300 h))))
  let h30 : Block 3400 3900 := (join (join (block3400 h) (block3500 h)) (join (block3600 h) (join (block3700 h) (block3800 h))))
  let h35 : Block 3900 4096 := (join (block3900 h) (block4000 h))
  (join h0 (join h5 (join h10 (join h15 (join h20 (join h25 (join h30 h35)))))))

end Erdos364.Finite
#print axioms Erdos364.Finite.lowerRange
#print axioms Erdos364.Finite.upperRange
