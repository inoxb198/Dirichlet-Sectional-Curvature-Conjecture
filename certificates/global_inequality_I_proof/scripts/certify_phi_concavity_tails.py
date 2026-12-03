"""Exact/analytic tail proofs for phi''=f'''<0, f=1/trigamma, phi=f'.

Small x: coefficient majorant for the convergent power series at 0.
Large x: Euler--Maclaurin enclosures and an exact Bernstein-basis certificate
for a rational polynomial on z=1/x in [0,1/10].
"""
from fractions import Fraction as F
from math import comb
import sympy as sp

# ---------- Small x: 0 < x <= 1/20 ----------
x=sp.symbols('x', nonnegative=True)
Z=sp.Rational(33,20) # zeta(2) < 33/20
r=sp.Rational(1,20)
Fmaj=x**2/(1-Z*x**2/(1-x)**2)
R=sp.factor(sp.diff(Fmaj,x,3)-24*Z*x)
Rr=sp.factor(R.subs(x,r))
# exact upper; R has nonnegative Taylor coefficients beginning at x^2
assert Rr < sp.Rational(13,20)
# zeta(2)>41/25 by partial sum to 20 plus integral lower tail
zeta2_lower=sum((F(1,k*k) for k in range(1,21)),F(0))+F(1,21)
# zeta(2)<33/20 by partial sum to 10 plus integral upper tail
zeta2_upper=sum((F(1,k*k) for k in range(1,11)),F(0))+F(1,10)
assert zeta2_lower > F(41,25)
assert zeta2_upper < F(33,20)
# For x<=r, R(x)/x <= R(r)/r < 13.
# Hence f'''(x) <= -24*(41/25)*x + 13*x < 0.

# ---------- Large x: x >= 10, set z=1/x in (0,1/10] ----------
z=sp.symbols('z', nonnegative=True)
bern={2:sp.Rational(1,6),4:sp.Rational(-1,30),6:sp.Rational(1,42),
      8:sp.Rational(-1,30),10:sp.Rational(5,66),12:sp.Rational(-691,2730)}
P=5
A0=sp.expand(1+z/2+sum(bern[2*j]*z**(2*j) for j in range(1,P+1)))
Alo=sp.expand(A0+bern[12]*z**12); Ahi=A0
B0=sp.expand(sp.Rational(1,2)+z/2+sum(bern[2*j]*sp.Rational(2*j+1,2)*z**(2*j) for j in range(1,P+1)))
Blo=sp.expand(B0+bern[12]*sp.Rational(13,2)*z**12); Bhi=B0
C0=sp.expand(sp.Rational(1,3)+z/2+sum(bern[2*j]*sp.Rational((2*j+2)*(2*j+1),6)*z**(2*j) for j in range(1,P+1)))
Clo=sp.expand(C0+bern[12]*sp.Rational(14*13,6)*z**12); Chi=C0
D0=sp.expand(sp.Rational(1,4)+z/2+sum(bern[2*j]*sp.Rational((2*j+3)*(2*j+2)*(2*j+1),24)*z**(2*j) for j in range(1,P+1)))
Dlo=sp.expand(D0+bern[12]*sp.Rational(15*14*13,24)*z**12); Dhi=D0
# If S2=z*A, S3=z^2*B, S4=z^3*C, S5=z^4*D, then
# phi'' = 24 z^2/A^4 * (D*A^2 - 3*B*C*A + 2*B^3).
# The expression in parentheses is bounded above by Wup below.
Wup=sp.Poly(sp.expand(Dhi*Ahi**2-3*Blo*Clo*Alo+2*Bhi**3),z)
assert Wup.nth(0)==0 and Wup.nth(1)==0
Q=sp.Poly(sp.cancel(Wup.as_expr()/z**2),z)
d=Q.degree(); radius=sp.Rational(1,10)
bernstein=[]
for i in range(d+1):
    bi=sum(Q.coeff_monomial(z**k)*radius**k*sp.Rational(comb(i,k),comb(d,k)) for k in range(i+1))
    bernstein.append(sp.factor(bi))
assert all(q<0 for q in bernstein)

print('phi''<0 tail proof: PASS')
print('small tail: R(1/20)=',Rr, '< 13/20; zeta2 lower>',zeta2_lower,'> 41/25; upper partial-tail bound',zeta2_upper,'<33/20')
print('large tail: degree',d,'Bernstein coefficient max',max(bernstein),'min',min(bernstein))
print('large-tail curvature numerator bound W <= z^2*Q(z), Q<0 on [0,1/10]')
