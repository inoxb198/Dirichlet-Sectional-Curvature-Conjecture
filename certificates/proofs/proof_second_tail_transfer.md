# Proof of the Schur-complement tail-transfer inequality

## Statement and hypotheses

Let
\[
 f(x)=\frac1{\psi_1(x)},\qquad \phi=f',\qquad
 \Delta(x,y)=f(x+y)-f(x)-f(y),\qquad h(x)=x-f(x).
\]
In the active region of the Dirichlet reduction, parameters are ordered
\[
 a\ge b\ge c>0,\qquad t=\sum_{j\ge3}\alpha_j<b,\qquad c\le t,
\]
and we set
\[
 u=a+b,\quad s=u+t,\quad q=\sum_{j\ge3}f(\alpha_j),\quad
 A=f(s)-f(a)-f(b)-q,
\]
\[
 A_0=\Delta(a,b),\qquad E=A-A_0=f(u+t)-f(u)-q,
 \qquad E_0=\Delta(u,t).
\]
The tail bounds in the reduction give \(q\le f(t)\), hence \(E\ge E_0>0\), and \(A=A_0+E\). The active condition is
\[
 2A<\phi(a)\phi(b).
 \tag{A}
\]
We use the scalar lemma already established in the accompanying reciprocal-trigamma work:
\[
 I(x,y):=\Delta(x,y)^2-\phi(x)f(y)\bigl(\phi(x+y)-\phi(y)\bigr)>0
 \quad(x,y>0).
 \tag{I}
\]
We also use the proved one-variable bounds \(0<\phi<1\), \(\phi'>0\), and \(\Delta\) increasing in each argument.

**Claim.** Under these hypotheses,
\[
\boxed{
 A_0\phi(a)\phi(s)f(t)
 < E^2\bigl(2A-\phi(a)\phi(c)\bigr).
}
\tag{T}
\]
This is stronger than the requested weak inequality.

## 1. A strengthened increment lemma

We first establish the auxiliary estimate
\[
\boxed{\Delta(x,y)>\frac25\phi(x)\phi(y)\quad(x,y>0).}
\tag{L}
\]
The compact part of the domain is certified by `certify_increment_2_5.py`; the small and large tails are proved analytically below.

### 1.1. Small second argument: \(0<y\le1/100\)

By symmetry assume \(x\ge y\). Recall
\[
\Delta(x,y)=\int_0^y\phi(x+r)\,dr-f(y),\qquad f(y)<y^2,\qquad \phi(y)<2y.
\tag{1}
\]
The supplied analytic expansion gives \(\phi(y)>19y/10\) for \(y\le1/100\). The exact-rational checker verifies the pointwise enclosures
\[
 \phi'(11/100)>\frac32,\qquad \phi(1/10)>\frac1{20},\qquad \phi(10)>\frac9{10}.
\]
The first two are used in the small-parameter proof; the last is used in the large-parameter proof. Since \(\phi''<0\), \(\phi'\) is decreasing, so \(\phi'(z)>3/2\) for \(0<z\le11/100\).

If \(x\le1/10\), then \(x+y\le11/100\), and therefore
\[
\begin{aligned}
\Delta(x,y)
&> y\phi(x)+\frac34y^2-y^2\\
&=y\phi(x)-\frac14y^2.
\end{aligned}
\]
As \(\phi(x)\ge\phi(y)>19y/10\) and \((2/5)\phi(x)\phi(y)<(4/5)y\phi(x)\),
\[
\Delta(x,y)-\frac25\phi(x)\phi(y)
>\frac15y\phi(x)-\frac14y^2
>\left(\frac{19}{50}-\frac14\right)y^2>0.
\]

If \(x\ge1/10\), (1) instead gives
\[
\Delta(x,y)>y\phi(x)-y^2.
\]
Because \(\phi(x)\ge\phi(1/10)>1/20\) and \(y\le1/100<\phi(x)/5\),
\[
y\phi(x)-y^2>\frac45 y\phi(x)>\frac25\phi(x)\phi(y).
\]
This proves (L) when \(y\le1/100\).

### 1.2. Large first argument: \(x\ge100\)

Assume \(x\ge y\). Since \(h'=1-\phi\), and \(\phi\) is increasing,
\[
\Delta(x,y)=h(y)-\bigl(h(x+y)-h(x)\bigr)
\ge h(y)-y(1-\phi(x)).
\]
The already certified one-variable comparison \(\phi(z)<(12/5)h(z)\) implies \(h(y)>5\phi(y)/12\). The analytic tail estimate gives \(1-\phi(x)\le1/(10x^2)\) for \(x\ge100\). Since \(\phi(x)<1\),
\[
\Delta(x,y)-\frac25\phi(x)\phi(y)
>\frac1{60}\phi(y)-\frac{y}{10x^2}.
\tag{2}
\]
It remains to check \(6y/x^2<\phi(y)\). If \(y\le10\), concavity of \(\phi\), \(\phi(0+)=0\), and the rational point bound \(\phi(10)>9/10\) give
\[
\phi(y)\ge\frac{y}{10}\phi(10)>\frac9{100}y
>\frac6{x^2}y.
\]
If \(10\le y\le x\), then \(\phi(y)\ge\phi(10)>9/10\), while \(6y/x^2\le6/x\le3/50\). Thus (2) is positive, proving (L) for \(x\ge100\).

### 1.3. Compact remainder

It remains to check \(1/100\le x,y\le100\). The exact-rational checker uses
\[
S_m(z)=\sum_{k=0}^{\infty}(z+k)^{-m},\quad
f(z)=S_2(z)^{-1},\quad
\phi(z)=\frac{2S_3(z)}{S_2(z)^2}.
\]
At rational endpoints it sums 20 terms exactly and encloses the rest by Euler–Maclaurin through \(B_{16}\), with the \(B_{18}\) term bounding the remainder. Consequently every endpoint enclosure is rational.

For a rectangle \([x_0,x_1]\times[y_0,y_1]\), monotonicity gives the exact-rational lower bound
\[
\Delta(x,y)-\frac25\phi(x)\phi(y)
\ge f(x_0+y_0)_{\rm lo}-f(x_0)_{\rm hi}-f(y_0)_{\rm hi}
-\frac25\phi(x_1)_{\rm hi}\phi(y_1)_{\rm hi}.
\tag{3}
\]
A box is accepted only when the right side of (3), computed with `Fraction`, is strictly positive; otherwise it is bisected at an exact rational midpoint. Initial scale rectangles partition \([1/100,100]^2\); symmetry covers the reflected rectangles. Running

```bash
python certify_increment_2_5.py
```

certifies the compact square with 3,832 accepted terminal boxes (7,654 boxes including internal subdivision nodes; maximum depth 13). The smallest accepted lower bound is strictly positive (its displayed decimal is diagnostic only). Together with §§1.1–1.2, this proves (L) globally.

## 2. The active condition forces the tail parameter to be small

From (L),
\[
 A_0=\Delta(a,b)>\frac25\phi(a)\phi(b).
\tag{4}
\]
Combining (A) and \(A=A_0+E\),
\[
0<E<\frac12\phi(a)\phi(b)-A_0
<\frac1{10}\phi(a)\phi(b).
\tag{5}
\]
On the other hand, \(u=a+b\ge a\) and \(b>t\), so monotonicity of \(\Delta\) yields
\[
E\ge E_0=\Delta(u,t)\ge\Delta(a,t)
>\frac25\phi(a)\phi(t).
\tag{6}
\]
Combining (5)–(6) and dividing by \(\phi(a)>0\) gives
\[
\boxed{\phi(t)<\frac14\phi(b)\le\frac14\phi(s).}
\tag{7}
\]
In particular,
\[
\phi(s)-\phi(t)>\frac34\phi(s).
\tag{8}
\]
This is the key strengthening of the geometric fact \(t<b\): in the active region the tail has less than one quarter of the top parameter's \(\phi\)-mass.

## 3. A denominator margin

By monotonicity, \(A_0\ge\Delta(a,t)\) and \(E_0\ge\Delta(a,t)\). Thus (L) gives
\[
 A_0+4E_0\ge5\Delta(a,t)>2\phi(a)\phi(t).
\tag{9}
\]
Define
\[
D_0=2A_0+2E_0-\phi(a)\phi(t).
\]
Then (9) is equivalent to
\[
D_0-\frac32A_0
=\frac12\bigl(A_0+4E_0-2\phi(a)\phi(t)\bigr)>0,
\]
so
\[
\boxed{D_0>\frac32A_0>0.}
\tag{10}
\]

## 4. Use the global inequality \(I(u,t)>0\)

By (I), with \(u=a+b\) and \(s=u+t\),
\[
E_0^2>\phi(u)f(t)\bigl(\phi(s)-\phi(t)\bigr).
\tag{11}
\]
Multiplying by \(D_0>0\), then using \(\phi(u)\ge\phi(a)\), (8), and (10), yields
\[
\begin{aligned}
E_0^2D_0
&>\phi(u)f(t)(\phi(s)-\phi(t))D_0\\
&>\phi(a)f(t)\left(\frac34\phi(s)\right)
  \left(\frac32A_0\right)\\
&=\frac98 A_0\phi(a)\phi(s)f(t)\\
&>A_0\phi(a)\phi(s)f(t).
\end{aligned}
\tag{12}
\]
Thus the desired inequality already holds at the worst-case tail replacement \(q=f(t)\), \(c=t\).

## 5. Restore the actual tail

Because \(E\ge E_0\), \(c\le t\), and \(\phi\) is increasing,
\[
E^2\bigl(2A-\phi(a)\phi(c)\bigr)
\ge E^2\bigl(2A_0+2E-\phi(a)\phi(t)\bigr).
\]
Let
\[
F(x)=x^2\bigl(2A_0+2x-\phi(a)\phi(t)\bigr).
\]
For \(x\ge E_0\),
\[
F'(x)=2x\bigl(2A_0+3x-\phi(a)\phi(t)\bigr)>0,
\]
because at \(x=E_0\) the second factor equals \(D_0+E_0>0\), and it increases with \(x\). Hence
\[
\begin{aligned}
E^2\bigl(2A-\phi(a)\phi(c)\bigr)
&\ge F(E)\ge F(E_0)\\
&=E_0^2D_0\\
&>A_0\phi(a)\phi(s)f(t),
\end{aligned}
\]
which proves the first tail-transfer inequality. The symmetric version used in the manuscript follows by interchanging the two leading coordinates in the corresponding estimates.

## Verification scope

The increment lemma (L) is backed by the exact-rational generator and terminal-box cover in `../scalar_certificates/`; its compact cover is independently checked by `audit_new_scalar_certificates.py`. The proof uses the global theorem `I(x,y)>0` as an input. The previously flagged strip in that theorem has now been independently recomputed and checked; see `../audit_reports/INDEPENDENT_AUDIT_REPORT_I.md`. The one-variable comparison `phi < (12/5) h` is separately certified and independently rechecked. This is a mixed analytic/computer-assisted proof, not a kernel-checked proof-assistant formalization.
