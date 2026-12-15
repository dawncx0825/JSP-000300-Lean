"""Produce the reverse direction of the finite list correspondence."""
from pathlib import Path
root=Path(__file__).resolve().parents[1]
rows=[tuple(map(int,l.split())) for l in (root/'certificates/pairs.tsv').read_text().splitlines()[1:]]
out=['import JSP300.Branches','namespace Erdos364','open Nat','',
     '-- Generated from pairs.tsv by scripts/rows.py.',
     'def Listed (n : ℕ) : Prop := ∃ a b c d, Search n a b c d ∧ (b,d) ∈ knownKernels','',
     'private theorem row (n a b c d : ℕ) (big : 1 < n) (four : 4 ∣ n)',
     '    (ha : 0 < a) (hb : 0 < b) (sb : Squarefree b) (e : n = a^2*b^3)',
     '    (hc : 0 < c) (hd : 0 < d) (sd : Squarefree d) (f : n+1 = c^2*d^3)',
     '    (cap : n*b^3 ≤ 2^114) (hk : (b,d) ∈ knownKernels) : Listed n :=',
     '  ⟨a,b,c,d,⟨big,four,⟨ha,hb,sb,e⟩,⟨hc,hd,sd,f⟩,cap⟩,hk⟩','']
for i,(n,a,b,c,d,p,hits) in enumerate(rows):
    out += [f'private theorem row{i} : Listed {n} := by',
            f'  apply row {n} {a} {b} {c} {d} <;> decide +kernel']
out+=['','theorem mem_iff_listed (n : ℕ) : n ∈ candidateCenters ↔ Listed n := by',
      '  constructor','  · intro hn',
      '    simp only [candidateCenters, List.mem_cons, List.not_mem_nil, or_false] at hn',
      '    rcases hn with '+' | '.join('rfl' for _ in rows)]
out += [f'    · exact row{i}' for i in range(len(rows))]
out += ['  · rintro ⟨a,b,c,d,h,hk⟩','    exact known_complete h hk','end Erdos364']
(root/'JSP300/Rows.lean').write_text('\n'.join(out)+'\n')
