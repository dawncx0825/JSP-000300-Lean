"""Review the cached Lean checks of the relative and finite reductions."""
from pathlib import Path
import re
checks=['RelativeJetsAudit','NeutralAudit','PrimeAudit','UniformAudit','HeightAudit',
        'SharpAudit','Sieve14Audit','Height14','sieveSquareChunk20','Partition257','Finite364',
        'ThreeAudit','Partition258','Partition270','Window300','Sieve13Audit','Window13',
        'FractionPrincipal','FractionCover','FractionScan','FractionRange','FractionMask','FractionReflect','ThreeMask','ThreeTight','LiftSift',
        'ThreeHeadAudit','Fraction3','Partition3','Window3','Fraction2','FormB21',
        'PartitionSmall','Partition300','Window5','Window400',
        'Sieve12Audit','ThreeHeadSmall','FormB5','FormB6','FormB7','LiftRun64',
        'PartitionEarly','Window12','Window10','LiftRun128','PartitionForms5','Window32To3200',
        'Partition64','Partition128','CompleteIntervals','Reduce64','PartitionForms32','Solution','statement-live',
        *['Partition'+str(i) for i in range(400,4096,100)]]
accepted={'propext','Classical.choice','Quot.sound'}
seen={}
for check in checks:
    log=Path('logs',check+'.log').read_text()
    assert not re.search('error[:(]|sorryAx',log),check
    items=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$",log,re.M)
    assert items,check
    for name,ax in items:
        deps=set(ax.split(', '))
        assert deps<=accepted,(check,name,deps)
        if name in seen:assert seen[name][0]==deps
        seen[name]=deps,check
for n in ['Relative.comparison','Relative.height_bound','Relative.budget14','Relative.tightened',
          'Relative.radius109','Relative.small_kernel','Finite.case257','Relative.no_square','Relative.remaining_split',
          'Relative.Three.budget','Relative.kernel13','Relative.window300','Relative.remaining13','Relative.three_excluded','Relative.remaining3',
          'Relative.first_three','Relative.remaining5','Relative.window400','Relative.remaining400',
          'Relative.kernel12','Relative.remaining12','Relative.first_ten','Relative.remaining10','Relative.Window32To3200.remaining','Relative.remaining64','erdos_364']:
    assert 'Erdos364.'+n in seen,n
print('standard axioms only:',len(seen))
lines=['## Additional direct checks','',
       'These checks concern the uniform spectral estimate, height bounds and finite subcases. PartitionForms32 and the proved budget discharge the last hypothesis of Relative.remaining64. The final audit includes Erdos364.erdos_364.','',
       '| Declaration | Axioms | Raw log |','|---|---|---|']
for name,(deps,check) in seen.items():
    lines.append('| `'+name+'` | '+', '.join(sorted(deps))+' | ['+check+'](logs/'+check+'.log) |')
p=Path('AXIOMS.md')
p.write_text(p.read_text().split('## Additional direct checks')[0].rstrip()+'\n\n'+'\n'.join(lines)+'\n')
