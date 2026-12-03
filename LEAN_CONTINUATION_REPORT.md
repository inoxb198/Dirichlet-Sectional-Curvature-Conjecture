# Lean formalization continuation report — 22 October 2026

## Work added in this iteration

### 1. `CurvatureFormalization/SchurScalar.lean`

The theorem `schur_scalar_lower_bound` proves

\[
\frac{d u^2}{A+dq}\leq m+\frac dA(u+p)^2
\]

from `A > 0`, `d > 0`, `q > 0`, and `p^2 ≤ q*m`. The proof expresses the difference between the right- and left-hand sides as

\[
\left(m-\frac{p^2}{q}\right)+
\frac{A+dq}{Aq}\left(p+\frac{dqu}{A+dq}\right)^2,
\]

which is nonnegative under the hypotheses. `schur_scalar_lower_bound_attained` proves an explicit equality case. The module also proves `weighted_sum_cauchy_schwarz` for finite sums with positive weights and packages it as `finite_sum_schur_lower_bound`. This closes the generic finite-sum Cauchy–Schwarz bridge; the theorem still must be instantiated with the concrete coefficients and denominators in the exterior-square geometric reduction.

### 2. `BetaCurvature/IncrementLemmas.lean`

`three_coordinate_increment_split` proves the additive increment identity exactly. `three_coordinate_increment_lower_bound` derives the three-coordinate lower bound from monotonicity and strict monotonicity of the increment together with the two-coordinate estimate. The reciprocal-trigamma proofs establishing these monotonicity hypotheses remain outside Lean.

### 3. `CurvatureFormalization/SplitCover.lean`

A `SplitCover` is a recursively checked tree of rational boxes split along either coordinate. Lean lemmas prove every point of a parent box belongs to at least one child and that certified leaves transfer pointwise positivity to the root box. This is reusable coverage infrastructure, not yet a formal proof of the archived certificate data: the actual interval leaves have not been translated into `SplitCover` terms, and the interval enclosures are not yet checked in Lean.

### 4. Scalar tail comparison

`TailTransfer.lean` proves `simplify_schur_tail_term`, an exact cancellation identity for the common Schur denominator, and `transfer_term_lower_bound_of_monotone_numerator`, which derives the normalized tail-term lower bound from simplified term formulas, a nonnegative coefficient, and `du ≤ ds`. `Boundary.lean` composes this in `beta_assumption_transfers_actual_boundary_to_interior_of_monotone_tails`. This removes the normalized tail-term comparison inequalities from that theorem's premises. The theorem still assumes the simplified geometric formulas and the separate scalar estimates `T10,T20 ≤ A0` and `A0*Yi ≤ E^2`.

## Checks performed in the authoring environment

- The source-hygiene scan passed over 15 Lean files and found no `sorry`, `admit`, or custom `axiom` tokens in the live Lean source. This is a text scan, not Lean parsing.
- The independent SymPy diagnostic reduced the four boundary rational identities and the five new scalar/increment identities to zero.
- The Bash scripts passed `bash -n` syntax checks.
- The 4-page formalization addendum and 28-page combined preprint compiled twice with `pdflatex`, were rendered to PNGs, and were visually inspected at representative pages.

## What was not checked

No `lake build` was run. The authoring runtime has no Lean/Lake executable, and outbound DNS to GitHub/Lean release hosts is unavailable. On the user's Windows machine, Lean 4.19.0 was installed but fetching Mathlib failed with `fatal: invalid hash`; that issue is not resolved by this package update. Consequently, the new Lean files have not been elaborated by Lean's compiler or verified by its kernel. The symbolic and hygiene checks do not substitute for that verification.

## Remaining formalization milestones

1. Compile the project against the pinned Lean 4.19.0 and Mathlib v4.19.0 and fix every elaboration error.
2. Instantiate the finite-sum Schur bound with the concrete terms in the manuscript's exterior-square reduction and derive all simplified `T_i` equations from the original geometric definitions.
3. Translate the archive's actual rational leaf data into Lean terms, prove the endpoint enclosures and leaf margins, and prove the cover trees cover the stated regions.
4. Define the reciprocal-trigamma quantities in Lean and prove the required analytic inequalities, including the Hurwitz-zeta/Euler–Maclaurin remainder bounds.
5. Formalize the Lorentzian embedding, second fundamental form, Gauss equation, exterior-square reduction, and eigenvalue-to-curvature implication.
6. Connect these layers into a single end-to-end theorem whose only remaining mathematical hypothesis is the explicitly stated Beta curvature bound.

The current project is a source-level formalization of key algebraic components, not a fully kernel-verified proof of the all-dimensional curvature theorem.
