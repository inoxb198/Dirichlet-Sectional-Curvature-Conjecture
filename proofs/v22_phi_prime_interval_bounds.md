# v22: exact interval bounds for the derivative and a rigorous secant bridge

## 1. Purpose

The small-coordinate scalar certificates require control of a divided difference
of the form

\[
  \frac{\phi(b+a)-\phi(b)}{a},\qquad a>0.
\]
A pointwise sample is not a proof of a uniform bound on this quantity.  This
supplement adds a source-level Lean theorem deriving uniform enclosures for
\(\phi'\) from the signed Euler--Maclaurin (EM) enclosures for the reciprocal
power series, and a second theorem applying the mean value theorem to turn an
upper enclosure for \(\phi'\) into a bound on the divided difference.

The new source is
`lean4/CurvatureFormalization/PhiPrimeIntervalEnclosureV22.lean`.

## 2. Series identity

For \(k\geq 2\), let
\[
 S_k(x)=\sum_{n=0}^\infty (x+n)^{-k},\qquad x>0.
\]
The model definitions give
\[
 \phi(x)=\frac{2S_3(x)}{S_2(x)^2},\qquad
 \phi'(x)=\frac{8S_3(x)^2}{S_2(x)^3}
              -\frac{6S_4(x)}{S_2(x)^2}.
\]
The derivative identity is already a theorem in `BetaCurvature.SeriesModel`;
this package does not treat it as an external special-function assumption.

## 3. Interval endpoints

Fix \(0<x_0\leq x\leq x_1\), with positive truncation indices.  The proved
EM/monotonicity theorems provide positive rational-expressible endpoint values
\(L_k(x_1)\) and \(U_k(x_0)\) such that
\[
 L_2(x_1)\leq S_2(x)\leq U_2(x_0),\quad
 L_3(x_1)\leq S_3(x)\leq U_3(x_0),\quad
 L_4(x_1)\leq S_4(x)\leq U_4(x_0).
\]
Here \(L_k\) and \(U_k\) are the same signed-tail endpoints used by the
existing exact archive and `SeriesModel.lean`.

Since the series and lower/upper endpoints are positive, squaring preserves
the order and the denominators can be compared without reversing an inequality
accidentally.  In particular,
\[
 \frac{L_3(x_1)^2}{U_2(x_0)^3}
 \leq \frac{S_3(x)^2}{S_2(x)^3}
 \leq \frac{U_3(x_0)^2}{L_2(x_1)^3},
\]
and
\[
 \frac{L_4(x_1)}{U_2(x_0)^2}
 \leq \frac{S_4(x)}{S_2(x)^2}
 \leq \frac{U_4(x_0)}{L_2(x_1)^2}.
\]
Combining these with the signs of the coefficients \(+8\) and \(-6\) yields
\[
\begin{aligned}
L_{\phi'}(x_0,x_1)
&=\frac{8L_3(x_1)^2}{U_2(x_0)^3}
  -\frac{6U_4(x_0)}{L_2(x_1)^2}
  \leq \phi'(x),\\
\phi'(x)&\leq
U_{\phi'}(x_0,x_1)
=\frac{8U_3(x_0)^2}{L_2(x_1)^3}
  -\frac{6L_4(x_1)}{U_2(x_0)^2}.
\end{aligned}
\]
These are exactly `phiPrimeSeriesIntervalLower` and
`phiPrimeSeriesIntervalUpper` in the Lean file.  The proof constructs all
positive denominators explicitly and uses cross-multiplication lemmas with
positive hypotheses; no decimal rounding occurs in the source theorem.

## 4. From the derivative enclosure to a divided-difference bound

Assume \(0<b<b+a\), and suppose \(\phi'(x)\leq M\) for every
\(x\in(b,b+a)\).  The mean value theorem applies because the existing
`phiSeriesModel_hasDerivAt` theorem provides differentiability at each positive
point and hence continuity on the closed interval.  It gives some
\(c\in(b,b+a)\) satisfying
\[
 \phi'(c)=\frac{\phi(b+a)-\phi(b)}{(b+a)-b}.
\]
Thus
\[
 \frac{\phi(b+a)-\phi(b)}{a}\leq M.
\]
The Lean theorem `phiSeriesModel_secant_slope_le_of_deriv_le` establishes this
mean-value step.  The theorem `phiSeriesModel_gap_ratio_le_interval_upper`
instantiates its bound with
\(M=U_{\phi'}(x_0,x_1)\), when \(x_0\leq b\) and \(b+a\leq x_1\).
Consequently the finite-difference enclosure follows from the analytic EM
interval theorem and Mathlib's mean value theorem, rather than from a heuristic
Taylor expansion.

## 5. Certificate-facing positivity theorem

`phiPrimeSeriesModel_pos_of_interval_margin` states that if the exact lower
endpoint expression \(L_{\phi'}(x_0,x_1)\) is strictly positive, then
\(\phi'(x)>0\) at every point of that interval.  This is the correct reusable
interface for an adaptive interval cover: a leaf proves its rational lower
margin by exact arithmetic; the theorem transports that margin to every real
point in the leaf.

## 6. Exact regression audit and its scope

`certificates/audit_scripts/audit_phi_prime_interval_bounds_v22.py` evaluates
all endpoint expressions using Python `Fraction` arithmetic and checks sample
values against 80-digit Hurwitz-zeta evaluations.  The audited run contains 48
intervals and 238 probe points, and passes.

This script is a regression test, not a proof term.  It checks the arithmetic
implementation and helps detect sign or endpoint-direction errors.  It does
not replace the Lean theorem, and does not establish that the Lean file
elaborates.  In particular, a broad interval can make the lower bound
\(L_{\phi'}\) negative even when \(\phi'\) is positive; adaptive subdivision
or a sharper analytic bound is still necessary for such regions.

## 7. Remaining integration tasks

This addition supplies a sound interval/mean-value bridge but does not by
itself populate the residual `SmallAScaledScalarLeaf` and `SmallB4ScalarLeaf`
fields.  The exact row-wise endpoint inequalities must still be instantiated
with proof terms (usually `norm_num` over the signed-EM rational endpoint
expressions), and the global region cover must consume those concrete leaves.
The smooth graph side also remains incomplete: the generic Gauss--Weingarten
path theorem is present, but the pathwise derivatives of the concrete graph's
tangent coefficients, normal coefficients, and normal have not yet all been
constructed and passed into it.  Finally, no Lean/Lake executable is installed
in this runtime, so source additions are not represented as kernel-checked
claims here.
