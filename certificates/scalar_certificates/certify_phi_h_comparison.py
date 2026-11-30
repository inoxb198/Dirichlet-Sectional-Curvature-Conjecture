#!/usr/bin/env python3
"""Exact-rational certificate for phi(x) < (12/5) h(x), h=x-f(x).

The analytic tails are given in the preprint.  On [1/100,100] this script
uses monotonicity of h and phi and exact rational Euler--Maclaurin enclosures
for S_2 and S_3.  Every leaf is accepted only if its exact rational lower
bound (12/5) h(left)-phi(right) is strictly positive.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from pathlib import Path

BERN={2:F(1,6),4:F(-1,30),6:F(1,42),8:F(-1,30),10:F(5,66),12:F(-691,2730),14:F(7,6),16:F(-3617,510),18:F(43867,798)}
N=20; P=8

def rising(m,k):
 z=1
 for j in range(k): z*=m+j
 return z
@lru_cache(None)
def tail(m,y):
 z=y**(1-m)/F(m-1)+F(1,2)*y**(-m)
 for r in range(1,P+1):
  z+=BERN[2*r]*F(rising(m,2*r-1),factorial(2*r))*y**(-m-2*r+1)
 omitted=BERN[2*P+2]*F(rising(m,2*P+1),factorial(2*P+2))*y**(-m-2*P-1)
 assert omitted>0
 return z,z+omitted
@lru_cache(None)
def Sm(m,x):
 partial=sum((F(1)/(x+k)**m for k in range(N)),F(0))
 lo,hi=tail(m,x+N)
 return partial+lo,partial+hi
@lru_cache(None)
def vals(x):
 s2l,s2u=Sm(2,x); s3l,s3u=Sm(3,x)
 flo,fhi=F(1)/s2u,F(1)/s2l
 plo=2*s3l/(s2u*s2u); phi=2*s3u/(s2l*s2l)
 return flo,fhi,plo,phi

count=0; maxdepth=0; minlo=None; leaves=[]
def cert(l,u,depth=0):
 global count,maxdepth,minlo
 count+=1; maxdepth=max(maxdepth,depth)
 _,fhi,_,_=vals(l)
 _,_,_,phiu=vals(u)
 lower=F(12,5)*(l-fhi)-phiu
 if lower>0:
  leaves.append((l,u,depth,lower))
  if minlo is None or lower<minlo: minlo=lower
  return
 if depth>=40:
  raise RuntimeError(f'failed: {l}, {u}, lower={float(lower)}')
 mid=(l+u)/2
 cert(l,mid,depth+1); cert(mid,u,depth+1)

def main():
 global minlo
 for l,u in [(F(1,100),F(1,10)),(F(1,10),F(1)),(F(1),F(10)),(F(10),F(100))]: cert(l,u)
 assert F(100)-vals(F(100))[1] > F(49,100)
 out=Path(__file__).with_name('phi_h_comparison_leaves.txt')
 out.write_text('\n'.join(f'{l} {u} {d} {v.numerator}/{v.denominator}' for l,u,d,v in leaves)+'\n')
 print('PASS: phi(x) < (12/5) h(x) on [1/100,100]')
 print(f'accepted leaves={len(leaves)} boxes checked={count} max_depth={maxdepth}')
 print(f'min exact lower bound > 0; diagnostic={float(minlo):.12g}')
 print(f'h(100) exact-rational lower bound={float(F(100)-vals(F(100))[1]):.12g}')
 print(f'endpoint cache={vals.cache_info().currsize}')
if __name__=='__main__': main()
