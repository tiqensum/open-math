"""Compare the independent Lean endpoint list, table and compiled search inputs."""
from pathlib import Path
import re
from layers import limits

if not __debug__: raise RuntimeError("Enable assertions")
def read(name):
    return Path(__file__).with_name(name).read_text(encoding='utf-8')
for r in (8,9):
    rows=[limits(r,j) for j in range(1,r+1)]
    table=[line.split('|')[r-6] for line in read('LAYERS.md').splitlines() if re.match(r'^\|\d',line)]
    e=[v for _,v in rows]
    assert e==[int(x.replace(',','')) for x in table[:r]]
    def numbers(name,pattern):
        return list(map(int,re.search(pattern,read(name))[1].split(',')))
    assert [h-1 for h,_ in rows]==numbers('Layers.lean',rf'checks {r} \[(.*?)\]')
    e[0]={8:841356,9:7420240}[r]
    assert [0]+e==numbers('four.cpp',rf'cuts{r}\[\]=\{{(.*?)\}}')
    print('Cross-check passed for rank',r)
