"""Reject missing declarations or any additional axiom, including compiler trust."""
from pathlib import Path
import re,sys
data=Path(sys.argv[1]).read_text()
if re.search('error[:(]|sorryAx|declaration uses .sorry.',data):
    raise SystemExit('unclean Lean output')
for name in ['Erdos364.erdos_364','StatementCheck.original']:
    matches=re.findall("^'"+re.escape(name)+r"' depends on axioms: \[([^\]]+)\]$",data,re.M)
    if len(matches)!=1 or set(matches[0].split(', '))!={'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(f'Unexpected audit for {name}: {matches}')
    print(name,matches[0])
