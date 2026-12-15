"""Generate possible certificates. Run check.py separately to verify."""
from tri import gen,sizes
import json
from fractions import Fraction
out=[]
for r,d,n in [(8,4,2),(8,4,3),(9,4,2),(9,5,2),(9,4,3)]:
 ms=[(c,0,0,d-c,d-c,0,0) for c in range(d+1)] if n==2 else sizes(d,d,r-4)
 for m in ms:
  pts,rows,cap,sol=gen(r,m)
  cert=[]
  for row,z in zip(rows,sol.x):
   if z>1e-7:
    w=Fraction(float(z)).limit_denominator(10000)
    cert.append([list(row),w.numerator,w.denominator])
  out.append([r,d,n,m,cert])
with open('four.json','w') as f:json.dump(out,f,separators=(',',':'))
