"""Fetch the pinned git object IDs for precisely the required OAI source folders."""
import subprocess,json
from pathlib import Path
rev='d8a83e95f2784780115951f4e26343f0de305676'
def tree(oid, deep=False):
 data=json.loads(subprocess.check_output(['gh','api','repos/openai/math/git/trees/'+oid+('?recursive=1' if deep else '')]))
 assert not data['truncated'],oid
 return {v['path']:v['sha'] for v in data['tree']}
oai=tree(tree(tree(rev)['lean'])['OAI'])
num=tree(oai['NumberTheory'])
out={}
for folder in ['Beal','Transcendence','ABC','ExtendedRiemannHypothesis']:
 for name,h in tree(num[folder],True).items():
  if name.endswith('.lean'):out['OAI/NumberTheory/'+folder+'/'+name]=h
for folder,name in [('SetTheory','CountableIncompleteness.lean'),('Combinatorics','WeakComposition.lean')]:
 out['OAI/'+folder+'/'+name]=tree(oai[folder])[name]
Path('reference/oai-tree.tsv').write_text(''.join(out[n]+'\t'+n+'\n' for n in sorted(out)))
print('checked tree at',rev,len(out))
