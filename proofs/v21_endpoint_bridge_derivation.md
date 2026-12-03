# v21: derivation of the direct-series endpoint bridge

## Scope

This note records the source-level correction made to `SeriesCertifiedLeaves.lean` and the matching rational endpoint layer in `DirectIScalarEndpointAudit.lean`. The claims below explain the mathematical argument; they are not a substitute for elaborating the Lean files with the declared Lean/Mathlib toolchain.

## 1. Signed Euler--Maclaurin enclosures

For a positive interval \(x_0\le x\le x_1\), the Lean model provides

\[
 L_2(x_1;N_2)\le S_2(x)\le U_2(x_0;N_2),\qquad
 L_3(x_1;N_3)\le S_3(x)\le U_3(x_0;N_3),
\]

where \(L_j,U_j\) are the signed-tail Euler--Maclaurin endpoint expressions in `BetaCurvature.SeriesModel`. All endpoints are positive. With \(f=1/S_2\) and \(\phi=2S_3/S_2^2\), this gives

\[
\frac1{U_2(x_0;N_2)}\le f(x)\le\frac1{L_2(x_1;N_2)},
\]

and

\[
\frac{2L_3(x_1;N_3)}{U_2(x_0;N_2)^2}
\le \phi(x)\le
\frac{2U_3(x_0;N_3)}{L_2(x_1;N_2)^2}.
\]

These are exactly the meanings of `seriesFLower`, `seriesFUpper`, `seriesPhiLower`, and `seriesPhiUpper`. The small rational evaluator in `DirectIScalarEndpointAudit.lean` uses the same formulas after casting `ℚ` expressions to `ℝ`; its pointwise cast lemmas name the corresponding identities.

## 2. Correct lower-left bound for the additive increment

Write

\[
\Delta(a,b)=f(a+b)-f(a)-f(b).
\]

For a rational box \([a_-,a_+]\times[b_-,b_+]\), define

\[
D_-:=f_-(a_-+b_-)-f_+(a_-)-f_+(b_-),
\]

where \(f_-\) and \(f_+\) are the endpoint lower and upper expressions above. The pointwise Euler--Maclaurin inequalities imply

\[
D_-\le \Delta(a_-,b_-).
\]

The source also imports the separately proved facts that \(\Delta\) is nondecreasing in each positive argument. Thus \(a_-\le a\), \(b_-\le b\) imply

\[
D_-\le \Delta(a_-,b_-)
\le \Delta(a,b).
\]

This is the reason `seriesBoxDeltaLower` must use the **lower-left** corner for all three endpoint evaluations. Bounding the three values independently across the full box would mix incompatible endpoint directions and is not the archive's argument.

## 3. The remaining three corner bounds

The same pointwise endpoint lemma and the proven monotonicity of \(\phi\) yield

\[
\phi(a)\le \phi(a_+)
\le \phi_+(a_+),
\]

and

\[
\phi(a+b)-\phi(b)
\le \phi_+(a_++b_+)-\phi_-(b_-).
\]

Because \(f'=\phi>0\), \(f\) is increasing, and the interval endpoint bound at \(b_+\) gives

\[
f(b)\le f_+(b_+).
\]

These are the endpoint directions used by `seriesBoxPhiUpper`, `seriesBoxFUpper`, and `seriesBoxGapUpper`. The v21 source has been made consistent with these formulas and with the rational definitions `qSeriesBox*` for \(N_2=N_3=20\).

## 4. From the four bounds to positivity

Let the rational leaf fields be \(d,p,F,g\), with

\[
0<d\le\Delta(a,b),\quad 0\le\phi(a)\le p,
\quad 0\le f(b)\le F,
\quad \phi(a+b)-\phi(b)\le g.
\]

Then positivity of the actual factors gives

\[
\phi(a)f(b)\bigl(\phi(a+b)-\phi(b)\bigr)
\le pF\max(g,0).
\]

Therefore the strict rational margin

\[
d^2-pF\max(g,0)>0
\]

implies \(I(a,b)>0\). The `SeriesScalarPositivityLeaf.positive` source theorem implements this algebraic step after deriving the four real bounds from the signed-tail model theorem.

## 5. What the rational audits establish

The audits recompute rational arithmetic exactly and check the margins recorded in the tables. They do **not** instantiate universal analytic statements merely because the margin is positive. In particular, the small-\(a\) table's margin does not prove its four pointwise bounds, and the small-\(b\) margin does not prove the component bounds in the `I/b^4` identity. Those still require Lean proof terms for every terminal leaf (or a smaller theorem that proves their interval enclosures uniformly).
