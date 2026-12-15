"""Assemble contiguous blocks. Every endpoint and application is rechecked by Lean."""
from pathlib import Path
import argparse

root = Path(__file__).resolve().parents[1]

def intervals():
    left = [(5,32),(32,64),(64,128),(128,257)]
    right = [(b,min(b+100,4096)) for b in range(400,4096,100)]
    for rows,lo,hi in [(left,5,257),(right,400,4096)]:
        assert rows[0][0] == lo and rows[-1][1] == hi
        assert all(x[1] == y[0] for x,y in zip(rows,rows[1:]))
        assert all(l < u for l,u in rows)
    return left,right

def module(l):
    return 'Partition'+('Forms' if l < 64 else '')+str(l)

def proof(rows):
    if len(rows)==1:
        l,_ = rows[0]
        if l==32: return 'middle'
        return '('+('forms' if l < 64 else 'block')+str(l)+' h)'
    i = len(rows)//2
    return '(join '+proof(rows[:i])+' '+proof(rows[i:])+')'

def generate():
    left,right=intervals()
    imports=['import JSP300.'+module(l) for l,u in left+right if l!=32]
    body=['','namespace Erdos364.Finite','']
    for name,rows in [('lowerRange',left),('upperRange',right)]:
        arg=' (middle : Block 32 64)' if name=='lowerRange' else ''
        body.append(f'theorem {name} (h : Three.Budget){arg} : Block {rows[0][0]} {rows[-1][1]} :=')
        for start in range(0,len(rows),5):
            part=rows[start:start+5]
            body.append(f'  let h{start} : Block {part[0][0]} {part[-1][1]} := '+proof(part))
        s = [f'h{i}' for i in range(0,len(rows),5)]
        while len(s)>1:
            s[-2:] = [f'(join {s[-2]} {s[-1]})']
        body.extend(['  '+s[0],''])
    body.extend(['end Erdos364.Finite','#print axioms Erdos364.Finite.lowerRange',
                 '#print axioms Erdos364.Finite.upperRange',''])
    reduction = """import Window12
import CompleteIntervals

namespace Erdos364.Relative

theorem remaining64 (middle : Finite.Block 32 64) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧ Nat.Powerful (n + 2) :=
  remaining12 (Finite.lowerRange Three.budget middle) (Finite.upperRange Three.budget)

end Erdos364.Relative
#check Erdos364.Relative.remaining64
#print axioms Erdos364.Relative.remaining64
"""
    final = """import Reduce64
import JSP300.PartitionForms32

namespace Erdos364
open Nat

theorem erdos_364 :
    ¬ ∃ (n : ℕ),
      Powerful n ∧
      Powerful (n + 1) ∧
      Powerful (n + 2) :=
  Relative.remaining64 (Finite.forms32 Relative.Three.budget)

end Erdos364

#check Erdos364.erdos_364
#print axioms Erdos364.erdos_364
"""
    return {'CompleteIntervals':'\n'.join(imports+body),'Reduce64':reduction,'Solution':final}

def write(path,data):
    path.parent.mkdir(exist_ok=True,parents=True)
    if path.exists():
        if path.read_text()!=data: raise ValueError(f'Unexpected contents of {path}')
    else:
        path.write_text(data)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--preview',action='store_true',help='write to build/preview even before all inputs exist')
    p.add_argument('--reduction',action='store_true',help='leave the last small block as an explicit hypothesis')
    args=p.parse_args()
    left,right=intervals()
    missing=[module(l) for l,u in left+right if not (args.reduction and l==32) and not (root/'build/JSP300'/(module(l)+'.olean')).is_file()]
    if not (root/'relative/build/Window12.olean').is_file(): missing.append('Window12')
    if missing:
        print('Awaiting',len(missing),'modules:',*missing)
        if not args.preview: raise SystemExit(1)
    for name,data in generate().items():
        if args.reduction and name=='Solution': continue
        write(root/('build/preview' if args.preview else 'relative')/(name+'.lean'),data)
