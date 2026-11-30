# Global positivity of a reciprocal-trigamma inequality

## Theorem

Let
\[
f(x)=\frac1{\psi_1(x)},\qquad \phi(x)=f'(x),\qquad
\Delta(a,b)=f(a+b)-f(a)-f(b),
\]
where \(\psi_1\) is the trigamma function. Then
\[
\boxed{I(a,b):=\Delta(a,b)^2-\phi(a)f(b)\bigl(\phi(a+b)-\phi(b)\bigr)>0\quad(a,b>0).}
\]

The proof below is a mixed analytic/computer-assisted proof. The unbounded regions are handled analytically; compact regions are certified by rational interval arithmetic. It is not a Lean-kernel proof. It establishes this auxiliary scalar inequality only, not the separate Dirichlet Schur-complement inequality needed for the full all-dimensional curvature conjecture.

## 1. Special-function facts used

For \(m\ge2\), put
\[
S_m(x)=\sum_{k=0}^\infty(x+k)^{-m}.
\]
Then
\[
\psi_1(x)=S_2(x),\quad f(x)=S_2(x)^{-1},\quad
\phi(x)=\frac{2S_3(x)}{S_2(x)^2},
\]
\[
\phi'(x)=\frac{8S_3(x)^2}{S_2(x)^3}-\frac{6S_4(x)}{S_2(x)^2},
\]
\[
\phi''(x)=\frac{24S_5(x)}{S_2(x)^2}-\frac{72S_3(x)S_4(x)}{S_2(x)^3}
+\frac{48S_3(x)^3}{S_2(x)^4}.
\]

We use the classical strict convexity of the reciprocal trigamma function: \(f''=\phi'>0\). This follows from the polygamma inequality of Trimble–Wells–Wright / Alzer–Wells and is recorded in the Dirichlet Fisher–Rao geometry literature. In particular, \(f\) and \(\phi\) are increasing. The limits at the origin and infinity are
\[
f(x)=x^2+O(x^4),\quad \phi(x)=2x+O(x^3)\quad(x\downarrow0),
\]
\[
f(x)=x-\tfrac12+O(x^{-1}),\quad \phi(x)\to1\quad(x\to\infty).
\]

We also need global strict concavity of \(\phi\), i.e. \(\phi''<0\). This is proved by an analytic/interval certificate in Section 3. Consequences used below include
\[
0<\phi(x)<1,\quad 0<f(x)<x,\quad f(x)<x^2,\quad 0<\phi(x)<2x.
\tag{1}
\]
The inequality \(f(x)<x\) follows from \(S_2(x)>\int_0^\infty(x+t)^{-2}dt=1/x\); \(f(x)<x^2\) follows from \(S_2(x)>x^{-2}\); and \(\phi(x)<2x\) follows from \(S_3(x)\le S_2(x)/x\) and \(S_2(x)>x^{-2}\). The bound \(\phi<1\) follows from strict convexity of \(f\) and \(\phi(x)\to1\).

## 2. Exact interval bounds for \(S_m\)

All interval decisions are made with exact rational arithmetic. At a positive rational argument \(x\), split the series after \(N\) terms:
\[
S_m(x)=\sum_{k=0}^{N-1}(x+k)^{-m}+S_m(x+N).
\]
For the tail use Euler–Maclaurin:
\[
S_m(y)=\frac{y^{1-m}}{m-1}+\frac1{2y^m}
+\sum_{r=1}^{P}\frac{B_{2r}}{(2r)!}(m)_{2r-1}y^{-m-2r+1}+\mathcal R_{P+1}(y),
\]
where \((m)_j\) is the rising factorial. The standard Hurwitz-zeta remainder theorem bounds the remainder by the first omitted Bernoulli term with its sign. The scripts use this to enclose \(S_m,f,\phi,\phi'\) by rational intervals. For an interval \([l,u]\), the fact that \(S_m\) is decreasing gives \(S_m([l,u])\subseteq[S_m(u)_{\rm lo},S_m(l)_{\rm hi}]\).

## 3. Global certificate that \(\phi''<0\)

Since the denominator in the formula for \(\phi''\) is positive, its sign is the sign of
\[
W(x)=S_5S_2^2-3S_3S_4S_2+2S_3^3.
\]
We prove \(W<0\) on three regimes.

### 3.1. Near zero: \(0<x\le1/20\)

Write
\[
f(x)=\frac{x^2}{Q(x)},\qquad
Q(x)=1+\sum_{m=2}^\infty(-1)^m(m-1)\zeta(m)x^m.
\]
Use \(\zeta(m)\le\zeta(2)<33/20\) to majorize the absolute values of the coefficients after the quadratic term by
\[
F_{\rm maj}(x)=\frac{x^2}{1-(33/20)x^2/(1-x)^2}.
\]
The Taylor coefficients of the residual majorant \(F_{\rm maj}'''(x)-24(33/20)x\) are nonnegative. Exact rational evaluation gives its value at \(x=1/20\) below \(13/20\). A lower bound \(\zeta(2)>41/25\) then yields
\[
f'''(x)\le -24\frac{41}{25}x+13x<0.
\]
The script `certify_phi_concavity_tails.py` checks these rational inequalities.

### 3.2. Compact interval: \(1/20\le x\le10\)

An adaptive rational interval subdivision encloses \(W(x)\) strictly below zero on every accepted interval. The saved cover contains 17,207 leaves, maximum depth 21, and the largest certified upper bound is approximately \(-3.1689\times10^{-12}\). The verifier checks each box and the full contiguous cover.

### 3.3. Infinity: \(x\ge10\)

Set \(z=1/x\). Write
\[
S_2=zA,\quad S_3=z^2B,\quad S_4=z^3C,\quad S_5=z^4D.
\]
Euler–Maclaurin gives rational upper/lower polynomial enclosures for \(A,B,C,D\) on \(0<z\le1/10\). Substitution yields an explicit rational polynomial upper bound for \(W/z^2\). All Bernstein coefficients on \([0,1/10]\) are strictly negative, so \(W<0\) for all \(x\ge10\).

Thus \(\phi''=f'''<0\) on \((0,\infty)\). This supplies the monotonicity of \(\phi'\) used in the remaining interval bounds.

## 4. Compact regions: exact rational box certificates

For any box \([a_0,a_1]\times[b_0,b_1]\), \(\Delta\) is coordinatewise increasing because
\[
\partial_a\Delta=\phi(a+b)-\phi(a)>0,
\qquad
\partial_b\Delta=\phi(a+b)-\phi(b)>0.
\]
Also \(f\) and \(\phi\) are increasing. Given rational enclosures of endpoint values, define
\[
D_{\rm lo}=f_{\rm lo}(a_0+b_0)-f_{\rm hi}(a_0)-f_{\rm hi}(b_0),
\]
\[
G_{\rm hi}=\phi_{\rm hi}(a_1)f_{\rm hi}(b_1)
\bigl(\phi_{\rm hi}(a_1+b_1)-\phi_{\rm lo}(b_0)\bigr).
\]
If \(D_{\rm lo}>0\), then throughout the box
\[
I(a,b)\ge D_{\rm lo}^2-G_{\rm hi}.
\tag{2}
\]
The exact-rational subdivision checker accepts a box only when the lower bound in (2) is strictly positive; otherwise it bisects. Thus this is a proof over boxes, not point sampling.

### 4.1. Region \([1/10,100]^2\)

The certificate has 32,576 accepted leaves, maximum depth 35, with minimum certified lower bound approximately \(3.8517\times10^{-9}\). The saved endpoints cover the full square with no gaps.

### 4.2. Region \([1/20,1/10]\times[1/10,100]\)

The direct box lower bound (2) yields 8,653 accepted leaves. The generator writes the cover only after every terminal box satisfies a strictly positive exact-rational lower bound.

## 5. Small first parameter: a better-scaled bound

For \(0<a\le1/20\), direct evaluation of \(I\) suffers avoidable cancellation, so use \(I/a^2\). Since \(\phi'\) is decreasing and \(f(a)<a^2\),
\[
\frac{\Delta(a,b)}a
\ge \phi(b)+\frac a2\bigl(\phi'(a+b)-2\bigr).
\tag{3}
\]
Moreover, because \(\phi''<0\) and \(\phi(0)=0\),
\[
V(a):=\frac{\phi(a)}a\quad\text{is decreasing},
\]
and
\[
W(a,b):=\frac{\phi(a+b)-\phi(b)}a
=\int_0^1\phi'(b+at)\,dt
\]
is decreasing in both variables. Therefore interval lower bounds for the right side of (3), together with upper bounds for \(V(a),f(b),W(a,b)\), certify
\[
\frac{I(a,b)}{a^2}>0.
\]
The saved certificates cover \((0,1/20]\times[1/10,1]\), \((0,1/20]\times[1,10]\), and \((0,1/20]\times[10,100]\), with 10,533, 33, and 1 leaves respectively. Every lower bound is positive; the smallest diagnostic bound is approximately \(1.1313\times10^{-7}\).

## 6. The small-small corner

On \(0<a,b\le1/10\), the two leading terms of \(I\) cancel, so the checker works with
\[
I(a,b)=a^2b^4 H(a,b),
\]
where \(H\) extends holomorphically to a neighborhood of the origin. The coefficient of \(a^2b^4\) in \(I\) is \(12\zeta(2)>0\).

On the complex polydisk \(|a|,|b|\le3/20\), the series for \(Q\) gives \(|Q-1|\le297/980<1\), hence \(|f|<13/100\) and \(|\phi|<7/5\). It follows that \(|I|<1\) on the polydisk. Cauchy's estimate therefore bounds the total-degree Taylor tail of \(H\) after degree 50 by
\[
(3/20)^{-6}\sum_{k=51}^\infty(k+1)(2/3)^k<1/10.
\]
The exact-rational Taylor/Bernstein checker encloses the degree-50 polynomial and certifies that its minimum Bernstein coefficient is greater than 8 on \([0,1/10]^2\). The Bernstein basis functions are nonnegative and sum to one, so
\[
H(a,b)>8-1/10=7.9>0.
\]
Thus \(I>0\) on the entire small-small square.

## 7. Small second parameter: a cancellation-free expression

For \(0<b\le1/10\) and \(1/10\le a\le100\), define
\[
F=\frac{f(b)}{b^2}=\frac1{1+b^2q_2},\qquad
q_2=\psi_1(1+b),\qquad q_3=2q_2+bq_2',
\]
\[
\kappa=\frac{F-1}{b^2}=-q_2F,
\qquad
\omega=\frac{\phi(b)-2b}{b^3}=-2q_2F-q_3F^2.
\]
Let
\[
p=\phi(a),\quad
K=\int_0^1(1-t)\phi'(a+bt)\,dt,\quad
L=\int_0^1\phi'(a+bt)\,dt,
\]
\[
V=-\int_0^1t(1-t)\phi''(a+bt)\,dt\ge0.
\]
Taylor's formula and integration by parts give the exact cancellation-free identity
\[
\boxed{\frac{I(a,b)}{b^4}
=p^2(-\kappa)+pV+pb(-\kappa)L+(K-F)^2+pFb\omega.}
\tag{4}
\]

All terms except the first and last are nonnegative. On the compact region for \(a,b\), (4) is enclosed by exact rational interval arithmetic. The two saved covers are \([1/10,100]\times[0,1/20]\) (11 accepted boxes) and \([1/10,100]\times[1/20,1/10]\) (18 boxes). Their minimum certified lower bounds are approximately \(7.1848\times10^{-3}\) and \(1.2436\times10^{-3}\). Each box lower bound uses the proved fact \(\phi''<0\), interval enclosures of the integrals, and the alternating series for \(q_2,q_3\).

## 8. Large second parameter: analytic proof for all \(a>0\)

A rational Euler–Maclaurin/Bernstein certificate on \(z=1/b\in[0,1/100]\) proves, for every \(b\ge100\),
\[
\phi(b)>0.99,\qquad 1-\phi(b)\le\frac1{10b^2},
\qquad 0<\phi'(b)\le\frac1{5b^3}.
\tag{5}
\]
Now
\[
\Delta(a,b)=\int_0^a\phi(b+t)\,dt-f(a)
\ge a\phi(b)-f(a),
\]
and, using decreasing \(\phi'\),
\[
\phi(a+b)-\phi(b)\le a\phi'(b).
\]
For \(0<a\le1/4\), (1) and (5) give
\[
\Delta(a,b)>a(0.99-a)\ge0.74a,
\]
whereas
\[
\phi(a)f(b)(\phi(a+b)-\phi(b))
\le\frac25\frac{a^2}{b^2}.
\]
Thus \(I>0\). If \(a\ge1/4\), monotonicity of \(\Delta\) in \(a\) gives
\[
\Delta(a,b)\ge\Delta(1/4,b)>\frac14(0.99)-\frac1{16}=0.185,
\]
while the subtracted term is at most
\[
f(b)(1-\phi(b))\le\frac1{10b}\le0.001.
\]
Again \(I>0\). This handles every \(a>0\) whenever \(b\ge100\).

## 9. Large first parameter and moderate second parameter

Let
\[
h(b)=b-f(b),\qquad \epsilon=1-\phi(100),
\]
\[
J(b)=h(b)^2-f(b)(1-\phi(b)).
\]
The exact-rational one-dimensional checker certifies
\[
J(b)-3b\epsilon>0\qquad(1/10\le b\le100)
\tag{6}
\]
using 77 intervals, maximum depth 17, and minimum lower bound approximately \(1.7995\times10^{-6}\).

For \(a\ge100\), monotonicity of \(\phi\) and (5) imply
\[
\Delta(a,b)=h(b)-\int_a^{a+b}(1-\phi(x))\,dx
\ge h(b)-b\epsilon.
\]
The certified inequality (6) implies \(h(b)>b\epsilon\); also \(h(b)<1/2\). Therefore
\[
\Delta(a,b)^2\ge(h(b)-b\epsilon)^2\ge h(b)^2-b\epsilon.
\]
Finally,
\[
\phi(a)f(b)(\phi(a+b)-\phi(b))
\le f(b)(1-\phi(b)).
\]
Consequently
\[
I(a,b)\ge J(b)-b\epsilon>0.
\]
This covers \(a\ge100\) and \(1/10\le b\le100\).

## 10. Large first parameter and small second parameter

It remains to handle \(a\ge100\), \(0<b\le1/10\). Use the cancellation-free identity (4). Let
\[
q_2=\psi_1(1+b)=\sum_{k=1}^\infty(k+b)^{-2},
\qquad q_3=2q_2+bq_2'.
\]
Since \(q_2'=-2\sum_{k=1}^\infty(k+b)^{-3}<0\), and
\[
q_3=2\sum_{k=1}^\infty\frac{k}{(k+b)^3}>0,
\]
we have \(0<q_3<2q_2\). Integral comparison and monotonicity give
\[
\frac{10}{11}\le\frac1{1+b}\le q_2\le\zeta(2)<\frac{33}{20}.
\]
Also \(F\in(0,1)\), \(p=\phi(a)>0.99\) by (5), and
\[
|\omega|=2q_2F+q_3F^2<4q_2.
\]
It follows that
\[
pq_2+b\omega\ge pq_2-b|\omega|
>0.99\cdot\frac{10}{11}-\frac1{10}\cdot4\cdot\frac{33}{20}
=0.24>0.
\]
In (4), the first and last terms combine as
\[
p^2(-\kappa)+pFb\omega=pF(pq_2+b\omega)>0.
\]
The other terms are nonnegative, with \(pV\ge0\) because \(\phi''<0\), and \(pb(-\kappa)L>0\) because \(\phi'>0\). Hence \(I(a,b)>0\) for this final regime.

## 11. Exhaustion of the positive quadrant

Every \((a,b)\in(0,\infty)^2\) lies in one of the following regions:

1. \(a,b\le1/10\): the Taylor/Bernstein certificate in Section 6.
2. \(a\le1/20\), \(1/10\le b\le100\): the \(I/a^2\) certificates in Section 5.
3. \(1/20\le a\le1/10\), \(1/10\le b\le100\): the direct box certificate in Section 4.2.
4. \(1/10\le a,b\le100\): the direct box certificate in Section 4.1.
5. \(1/10\le a\le100\), \(b\le1/10\): the \(I/b^4\) certificates in Section 7.
6. \(b\ge100\): the analytic proof in Section 8.
7. \(a\ge100\), \(1/10\le b\le100\): Section 9.
8. \(a\ge100\), \(b\le1/10\): Section 10.

Boundary overlaps are harmless. The regions cover the whole positive quadrant. In every interval-certified region all decisions are exact-rational and acceptance requires a strictly positive lower bound. The analytic regions have explicit positive margins.

Therefore the theorem follows:
\[
\boxed{I(a,b)>0\quad\forall a,b>0.}
\]

## References

- A. Le Brigant, S. C. Preston, and S. Puechmorel, “Fisher–Rao geometry of Dirichlet distributions,” *Differential Geometry and its Applications* 74 (2021), 101702. DOI: 10.1016/j.difgeo.2020.101702. The paper records the required convexity property of reciprocal trigamma and the geometric setting.
- H. Alzer and J. Wells, “Inequalities for the Polygamma Functions,” *SIAM Journal on Mathematical Analysis* 29 (1998), 1459–1466. DOI: 10.1137/S0036141097325071.
- DLMF, §25.11, Hurwitz zeta function, for Euler–Maclaurin expansions and remainder control.

## Scope and verification status

This proof establishes the auxiliary scalar inequality \(I>0\) by analytic estimates plus exact-rational computer-assisted certificates. It is not formalized end-to-end in Lean. The previously flagged narrow compact strip has subsequently been independently recomputed by the verifier scripts in `../audit_scripts/`; the independent audit report and logs are supplied at the supplement root. The first auxiliary inequality is therefore audited as a mixed analytic/exact-rational proof (not as a proof-assistant formalization). The separate second tail-transfer inequality is proved in `proofs/proof_second_tail_transfer.md`. Combined with the conditional Beta-boundary hypothesis stated in the main preprint, these scalar results close the tail-transfer portion of the conditional all-dimensional argument.
