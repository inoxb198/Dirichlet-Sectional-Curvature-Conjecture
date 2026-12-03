# v22: concrete tangent, normal, and third-variation path derivatives

## 1. The scalar graph defect

For a positive coordinate vector `alpha`, the graph defect along the `i`th
coordinate path is

\[
 A_i(t)=f\!\left(t+\sum_j\alpha_j\right)
       -\sum_j f(t e_{ij}+\alpha_j),
 \qquad e_{ij}=\mathbf 1_{i=j}.
\]

The equality

\[
 \sum_j(t e_{ij}+\alpha_j)=t+\sum_j\alpha_j
\]

is proved by `coordinatePath_sum_eq_aggregate`; it is not introduced as a
separate modelling assumption. Applying the chain rule term by term and using
`sum_j phi(alpha_j) * e_ij = phi(alpha_i)` gives

\[
 A_i'(0)=\phi\!\left(\sum_j\alpha_j\right)-\phi(\alpha_i).
\]

The series-model specialization uses the already-proved identity
`fSeriesModel' = phiSeriesModel` on the positive half-line.

## 2. The timelike unit normal along the actual path

The code defines the path as

\[
 N_i(t)=\left(\left(\frac{\sqrt{f(\alpha_j+t e_{ij})}}
 {\sqrt{A_i(t)}}\right)_j,
 \frac{\sqrt{f(t+\sum_j\alpha_j)}}{\sqrt{A_i(t)}}\right).
\]

The denominator is the *same* graph defect `A_i(t)` from section 1. At
`t=0`, the proof rewrites it to
\[
 A=f(\sum_j\alpha_j)-\sum_jf(\alpha_j)>0.
\]
The square-root chain rule and quotient rule therefore derive every spatial
component and the time component of `N_i'(0)`. In particular, the common
normalization derivative is

\[
 \left.\frac{d}{dt}\sqrt{A_i(t)}\right|_{t=0}
 =\frac{\phi(\sum_j\alpha_j)-\phi(\alpha_i)}{2\sqrt A}.
\]

## 3. The tangent-frame path

The new `dirichletGraphTangentPath` is the actual coordinate tangent vector
along `alpha+t e_i`, not a freely assigned vector-valued path. Its spatial
components have the form

\[
 \frac{e_{kj}}{\sqrt{f(\alpha_j+t e_{ij})}},
\]

and its time component is

\[
 \frac{\sum_j e_{kj}}
 {\sqrt{f(t+\sum_j\alpha_j)}}.
\]

The reciprocal-square-root chain rule gives

\[
 \frac{d}{dt}\frac1{\sqrt{f(x+t v)}}\bigg|_{t=0}
 =-\frac{\phi(x)v}{2(\sqrt{f(x)})^3}.
\]

Consequently the derivatives of the spatial/time tangent components are the
components of `dirichletLorentzianSecondVariation` with
\[
 \chi''(x)=-\frac{\phi(x)}{2(\sqrt{f(x)})^3}.
\]
The `...seriesModel...` specialization supplies positivity and `f'=phi`
from the reciprocal-trigamma series library.

## 4. Derivative of the first-frame derivative

The new `dirichletGraphFirstFrameDerivativePath` specializes the existing
second-variation path to the actual coordinate vectors. The proved spatial
and time path derivatives are the components of
`dirichletLorentzianThirdVariation`; mixed-variation symmetry remains derived
from multiplication commutativity.

## 5. What this does not yet prove

These additions close the scalar-defect path, the actual tangent-frame path,
the actual normal path, and the generic third-variation path witnesses at the
source level. They do **not** yet build a complete value of
`GaussWeingartenPathData` for the concrete graph: the derivatives of the
connection coefficients and second-form coefficient along each path still
need explicit formulas and proof witnesses, and the generic third-variation
path needs its `chiDD' = chiDDD` hypothesis instantiated on the entire set of
arguments it uses. That last point requires domain-restricted derivative
lemmas at positive coordinates, rather than pretending the series model is
smooth at every real number.

No claim of Lean kernel verification is made: Lean/Lake are unavailable in the
current runtime. The symbolic Python regression is independent supporting
coverage, not a replacement for elaboration.
