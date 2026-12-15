"""Reject unexpected axioms and missing declarations in the partial-project audit."""
from pathlib import Path
import re,sys
raw=Path(sys.argv[1] if len(sys.argv)>1 else 'logs/axioms.log')
log=raw.read_text()
if re.search(r'error:|sorryAx',log):raise ValueError('unclean audit')
expected=re.findall(r"^#print axioms (\S+)", Path("tests/Audit.lean").read_text(),re.M)
rows=[]
for name in expected:
    match=re.search(r"^'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",log,re.M)
    if not match: raise ValueError(name)
    axioms=set((match.group(1) or '').split(', '))-{''}
    if axioms-{'Classical.choice','propext','Quot.sound'}:raise ValueError((name,axioms))
    rows.append('| `'+name+'` | '+(', '.join(sorted(axioms)) or 'none')+' |')
if len(set(expected))!=len(expected):raise ValueError('duplicate declarations')
if len(rows)<26: raise ValueError('incomplete audit')
Path('AXIOMS.md').write_text('# Axiom audit\n\n'+str(len(rows))+' declarations. The [unconditional theorem](logs/Solution.log) and its [restatement](logs/statement-live.log) use only propext, Classical.choice and Quot.sound. The table below audits the auxiliary library.\n\n| Declaration | Dependencies |\n|---|---|\n'+'\n'.join(rows)+'\n\n[Raw audit]('+str(raw)+') · [Checks](tests/Audit.lean)\n')
print('standard axioms only:',len(rows))
