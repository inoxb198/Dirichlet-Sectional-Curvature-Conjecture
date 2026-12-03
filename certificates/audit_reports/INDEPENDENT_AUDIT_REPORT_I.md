# Independent audit report: global positivity of the reciprocal-trigamma auxiliary inequality

**Audit date:** 13 October 2026  
**Target statement:** for every `a,b > 0`,

\[
I(a,b)=\Delta(a,b)^2-\phi(a)f(b)\bigl(\phi(a+b)-\phi(b)\bigr)>0,
\]
where \(f(x)=1/\psi_1(x)\), \(\phi=f'\), and \(\Delta(a,b)=f(a+b)-f(a)-f(b)\).

## Verdict

**PASS, as a mixed analytic/computer-assisted proof**, conditional on the standard reciprocal-trigamma strict-convexity result \(f''>0\) and the standard signed Euler--Maclaurin remainder bound for the Hurwitz-zeta tails. All compact-region interval covers used by the proof have been checked for exact positivity and coverage. The previously flagged strip has now been independently recomputed; its leaf endpoints are identical to those in the supplied proof bundle.

This is not an end-to-end proof-assistant formalization. Exact fractions decide the interval inequalities; decimals below are diagnostics only.

## Independently recomputed interval certificates

### 1. Direct lower bound for \(I\)

For a box \([a_0,a_1]\times[b_0,b_1]\), monotonicity of \(f\) and \(\phi\) gives

\[
D_{\rm lo}=f(a_0+b_0)_{\rm lo}-f(a_0)_{\rm hi}-f(b_0)_{\rm hi},
\]
\[
G_{\rm hi}=\phi(a_1)_{\rm hi} f(b_1)_{\rm hi}
\bigl(\phi(a_1+b_1)_{\rm hi}-\phi(b_0)_{\rm lo}\bigr).
\]
Every accepted box has \(D_{\rm lo}>0\) and \(D_{\rm lo}^2-G_{\rm hi}>0\) as an **exact rational** inequality.

| Region | Accepted boxes | Maximum depth | Minimum exact lower bound (decimal diagnostic) |
|---|---:|---:|---:|
| \([1/20,1/10]\times[1/10,100]\) | 8,653 | 26 | \(9.330221338\times10^{-10}\) |
| \([1/10,100]^2\) | 32,576 | 35 | \(3.851739685\times10^{-9}\) |

The flagged strip was regenerated from the recursive certificate builder. Its endpoint/depth file matches the archived leaf file exactly. I then recomputed the lower bounds with a separate verifier using the general Euler--Maclaurin formula and fresh interval functions (not the producer's `I_lower` function). The alternate enclosure is conservative: it still certifies every box.

The cover check sweeps every open first-coordinate slab and confirms that the second-coordinate intervals tile the full root interval exactly. Since the boxes are closed, the adjacent slabs include their shared boundary lines as well.

### 2. Small first coordinate: \(I/a^2\)

The independent verifier recomputes the lower bound based on

\[
\frac{\Delta(a,b)}a\ge \phi(b)+\frac a2\bigl(\phi'(a+b)-2\bigr),
\]
with upper bounds for \(\phi(a)/a\), \(f(b)\), and \((\phi(a+b)-\phi(b))/a\). Every leaf has a positive exact-rational lower bound, and the three covers have no gaps.

| Region | Boxes | Maximum depth | Minimum lower-bound diagnostic |
|---|---:|---:|---:|
| \((0,1/20]\times[1/10,1]\) | 10,533 | 24 | \(1.131325649\times10^{-7}\) |
| \((0,1/20]\times[1,10]\) | 33 | 11 | \(6.4860181\times10^{-2}\) |
| \((0,1/20]\times[10,100]\) | 1 | 0 | \(8.6274773\times10^{-1}\) |

### 3. Small second coordinate: \(I/b^4\)

The identity used is

\[
\frac{I(a,b)}{b^4}=p^2q+pV+pbqL+(K-F)^2+pFb\omega,
\]
where \(p=\phi(a)\), \(F=f(b)/b^2\), \(q=(1-F)/b^2>0\),
\[
K=\int_0^1(1-t)\phi'(a+bt)\,dt,\quad
L=\int_0^1\phi'(a+bt)\,dt,\quad
V=-\int_0^1t(1-t)\phi''(a+bt)\,dt\ge0,
\]
and \(\omega=(\phi(b)-2b)/b^3\). The functions \(F,q,\omega\) are enclosed through their convergent zeta series, with an explicit geometric bound on the omitted tail.

I independently recomputed every lower bound, including the paired right-Riemann-sum bound for \(V\) on the second region.

| Region | Boxes | Maximum depth | Minimum lower-bound diagnostic |
|---|---:|---:|---:|
| \([1/10,100]\times[0,1/20]\) | 11 | 4 | \(7.184836848\times10^{-3}\) |
| \([1/10,100]\times[1/20,1/10]\) | 18 | 4 | \(1.243586933\times10^{-3}\) |

The axes in these boxes are used only to enclose the continuous rescaled expression; the target theorem itself is for \(a,b>0\).

### 4. Concavity certificate \(\phi''<0\)

Since

\[
\phi''(x)=\frac{24}{S_2(x)^4}
\underbrace{\bigl(S_5S_2^2-3S_3S_4S_2+2S_3^3\bigr)}_{W(x)},
\qquad S_m(x)=\sum_{k\ge0}(x+k)^{-m},
\]
with a positive denominator, it suffices to show \(W<0\).

An independently coded interval verifier re-evaluated all **17,207** intervals covering \([1/20,10]\), maximum depth 21. Every exact upper bound for \(W\) is negative; the maximum upper bound is approximately \(-3.1689854133\times10^{-12}\). The cover is contiguous from \(1/20\) to 10.

The two analytic tails were also rerun and source-audited:

- Near zero, the coefficientwise majorant gives \(f'''(x)\le -24(41/25)x+13x<0\) for \(0<x\le1/20\). The rational checks establish the stated zeta bounds and the majorant remainder bound. More explicitly, expand \(f=x^2/Q\); the absolute coefficients after the \(-\zeta(2)x^4\) term are bounded coefficientwise by the positive-coefficient series \(F_{\rm maj}-x^2\), and removing its \(Zx^4\) term gives \(F_{\rm maj}'''-24Zx\), whose coefficients are nonnegative and which is bounded by \(13x\).
- For \(x\ge10\), Euler--Maclaurin interval polynomials bound \(W\) by \(x^{-2}Q(1/x)\); all degree-34 Bernstein coefficients of \(Q\) are negative, with maximum exactly \(-1/48\).

### 5. Large first coordinate: the one-dimensional \(J\) certificate

For \(h(b)=b-f(b)\), define \(J(b)=h(b)^2-f(b)(1-\phi(b))\). On \([1/10,100]\), I independently recomputed the lower bound for

\[
J(b)-3b\bigl(1-\phi(100)\bigr)>0.
\]
All 77 intervals pass, with maximum subdivision depth 17 and minimum lower-bound diagnostic \(1.799526254\times10^{-6}\). The leaf intervals cover all of \([1/10,100]\). Combined with \(1-\phi(x)\le 1/(10x^2)\) for \(x\ge100\), this proves the regime \(a\ge100\), \(1/10\le b\le100\).

### 6. Small-square Taylor/Bernstein certificate

The exact outward-rounded fixed-point calculation for \(H=I/(a^2b^4)\) on \([0,1/10]^2\) was rerun. It uses a total-degree-50 Taylor polynomial and a Cauchy bound on the remainder. The minimum lower Bernstein coefficient is approximately 10.9081965851, and the Cauchy tail is less than 0.014870079. In particular, the conservative exact conclusions \(\min\beta>8\) and \(\text{tail}<1/10\) hold, hence \(H>7.9>0\) on the whole square.

The outward-rounding operations, coefficient recurrence for the local reciprocal-trigamma series, Bernstein transform, and Cauchy-tail formula were inspected. The computation uses integer arithmetic with scale \(10^{80}\), and comparisons are exact.

### 7. Large-second-coordinate estimates

The exact rational Bernstein check was rerun for \(z=1/b\in[0,1/100]\). It proves

\[
\phi(b)\ge0.99,\qquad 1-\phi(b)\le\frac1{10b^2},\qquad
0<\phi'(b)\le\frac1{5b^3}.
\]
All Bernstein coefficients in each of the four polynomial checks are strictly positive. The tail remainders use the sign and magnitude of the first omitted Bernoulli term.

These estimates give the remaining analytic regions:

- **\(b\ge100\), \(a\le1/4\):** \(\Delta(a,b)>0.74a\), while the subtracted term is at most \((2/5)a^2/b^2\), so \(I>0\).
- **\(b\ge100\), \(a\ge1/4\):** \(\Delta(a,b)>0.185\), while the subtracted term is at most \(1/(10b)\le0.001\), so \(I>0\).
- **\(a\ge100\), \(0<b\le1/10\):** with \(q_2=\psi_1(1+b)\), \(q_3=2q_2+bq_2'\), one has \(10/11\le q_2\le\zeta(2)<33/20\), \(0<q_3<2q_2\), and \(|\omega|<4q_2\). Thus \(p q_2+b\omega>0.24\) for \(p=\phi(a)>0.99\); the first and last terms in the displayed identity combine to a positive quantity, and all remaining terms are nonnegative.

## Exhaustion of the positive quadrant

The following regions cover every \((a,b)\in(0,\infty)^2\), with harmless overlaps on boundaries:

1. \((0,1/10]^2\): the Taylor/Bernstein certificate.
2. \((0,1/20]\times[1/10,100]\): the \(I/a^2\) certificates.
3. \([1/20,1/10]\times[1/10,100]\): the independently rechecked direct-box certificate.
4. \([1/10,100]^2\): the independently rechecked direct-box certificate.
5. \([1/10,100]\times(0,1/10]\): the independently rechecked \(I/b^4\) certificates.
6. \((0,\infty)\times[100,\infty)\): the analytic large-\(b\) estimates.
7. \([100,\infty)\times[1/10,100]\): the \(J\)-certificate and large-\(a\) argument.
8. \([100,\infty)\times(0,1/10]\): the analytic paired-identity argument.

No region is missing. Therefore the audited mixed proof establishes

\[
\boxed{I(a,b)>0\quad\text{for all }a,b>0.}
\]

## Dependencies and scope

The proof uses the classical fact that reciprocal trigamma \(f=1/\psi_1\) is strictly convex (so \(\phi'>0\) and \(\phi\) is increasing), plus the standard Euler--Maclaurin/Hurwitz-zeta remainder theorem. These inputs are explicit in the underlying proof note. This audit verifies the interval arithmetic, the leaf covers, the rescaled identities, and the analytic regime joins; it does not replace those classical inputs with a first-principles derivation, and it does not turn the argument into a proof-assistant formalization.

Per the update in the conversation, the separate Beta curvature conjecture is being treated as proved; I have not re-audited that separate proof in this report. This report is specifically the completed audit of the first auxiliary inequality \(I(a,b)>0\).
