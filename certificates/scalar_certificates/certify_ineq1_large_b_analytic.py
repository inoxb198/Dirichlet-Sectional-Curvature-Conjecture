"""Exact-rational Euler--Maclaurin/Bernstein certificate for large-b estimates.
Proves for b>=100:
  1-phi(b) <= 1/(10*b^2), phi'(b) <= 1/(5*b^3), phi(b) >= 99/100, phi'(b)>0.
All polynomial inequalities are certified by exact rational Bernstein coefficients on z=1/b in [0,1/100].
"""
import sympy as sp
from math import comb
from fractions import Fraction as F
z=sp.symbols('z', nonnegative=True)
B={2:sp.Rational(1,6),4:sp.Rational(-1,30),6:sp.Rational(1,42),8:sp.Rational(-1,30),10:sp.Rational(5,66),12:sp.Rational(-691,2730)}
P=5
A0=sp.expand(1+z/2+sum(B[2*r]*z**(2*r) for r in range(1,P+1)))
Alo=sp.expand(A0+B[12]*z**12); Ahi=A0
B0=sp.expand(sp.Rational(1,2)+z/2+sum(B[2*r]*sp.Rational(2*r+1,2)*z**(2*r) for r in range(1,P+1)))
Blo=sp.expand(B0+B[12]*sp.Rational(13,2)*z**12); Bhi=B0
C0=sp.expand(sp.Rational(1,3)+z/2+sum(B[2*r]*sp.Rational((2*r+2)*(2*r+1),6)*z**(2*r) for r in range(1,P+1)))
Clo=sp.expand(C0+B[12]*sp.Rational(14*13,6)*z**12); Chi=C0
# Exact bound polynomials; all lower/upper tails are from Euler--Maclaurin with the next term bounding its remainder.
Pphi=sp.Poly(sp.expand(2*Blo-sp.Rational(99,100)*Ahi**2),z)
Pone=sp.Poly(sp.expand(z**2*Alo**2/sp.Integer(10)-Ahi**2+2*Blo),z)
Nup=sp.expand(8*Bhi**2-6*Clo*Alo)
Pder=sp.Poly(sp.expand(z**2*Alo**3/sp.Integer(5)-Nup),z)
Nlo=sp.expand(8*Blo**2-6*Chi*Ahi)
# Need prove Pphi>=0 and Pone/z^2>0, Pder/z^2>0, Nlo/z^2>0.
def bern_coeffs(expr, rr=sp.Rational(1,100)):
    poly=sp.Poly(sp.expand(expr),z); d=poly.degree()
    arr=[]
    for i in range(d+1):
        arr.append(sp.factor(sum(poly.nth(k)*rr**k*sp.Rational(comb(i,k),comb(d,k)) for k in range(i+1))))
    return arr
checks={
 'phi lower .99': Pphi.as_expr(),
 '1-phi upper': sp.cancel(Pone.as_expr()/z**2),
 "phi' upper 1/(5b^3)": sp.cancel(Pder.as_expr()/z**2),
 "phi' positive": sp.cancel(Nlo/z**2),
}
print('Alo/Ahi:',sp.degree(Alo,z),sp.degree(Ahi,z),'Blo/Bhi:',sp.degree(Blo,z),sp.degree(Bhi,z),'Clo/Chi:',sp.degree(Clo,z),sp.degree(Chi,z))
for name,expr in checks.items():
    bs=bern_coeffs(expr)
    minb=min(bs); maxb=max(bs)
    print(name, 'degree',sp.degree(sp.expand(expr),z),'Bernstein min',minb,'max',maxb,'min_decimal',float(minb))
    assert minb>0, (name,minb)
print('PASS: all rational Bernstein coefficients are strictly positive.')
# Verify tail interval remainders have expected sign (B12 < 0).
assert B[12]<0
