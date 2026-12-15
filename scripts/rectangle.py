from pathlib import Path
import sys
from cones import jumps
root=Path(__file__).resolve().parents[1]
N=int(sys.argv[1]) if len(sys.argv)>1 else 32
out=['import JSP300.Rectangle','namespace Erdos364.Cone','set_option maxRecDepth 8192','set_option maxHeartbeats 2000000']
for l in range(1,N+1,4):
    u=min(l+3,N)
    rows=[[jumps(b,d) for d in range(1,33,2)] for b in range(l,u+1)]
    out+=[f'private def box{l} : List (List (List ℕ)) := [',',\n'.join(str(r) for r in rows),']',
          f'private theorem ok{l} : box {l} box{l} = true := by decide +kernel',
          f'private theorem len{l} : box{l}.length = {u-l+1} := rfl']
out += ['theorem rectangle {n a b c d : ℕ} (s : Search n a b c d)',
        f'    (hb : b ≤ {N}) (hd : d ≤ 32) (ho : d%2 = 1) : n ∈ candidateCenters := by',
        '  have := s.center.bpos']
for l in range(1,N+1,4):
    u=min(l+3,N)
    out+=[f'  by_cases h{l} : b ≤ {u}',f'  · exact box_complete s box{l} ok{l} (by omega) (by rw [len{l}]; omega) hd ho']
out+=['  omega','end Erdos364.Cone']
(root/('JSP300/Boxes.lean' if N==32 else 'tests/SmallBox.lean')).write_text('\n'.join(out)+'\n')
