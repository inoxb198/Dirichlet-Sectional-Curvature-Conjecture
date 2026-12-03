# Lean continuation report v6 — 22 October 2026

## New work in this increment

The working tree now includes `BetaCurvature/SeriesDifferentiation.lean`, imported by the project umbrella module. The development proceeds from the explicit reciprocal-power series model

\[
S_m(x)=\sum_{k\geq 0}(x+k)^{-m},\qquad x>0.
\]

Using Mathlib's termwise-series differentiation theorem on the preconnected open interval `(x/2,∞)`, it supplies a summable derivative majorant evaluated at `x/2` for each series exponent. The source-level derivation covers `S₂`, `S₃`, and `S₄` and states

\[
S_2'=-2S_3,\qquad S_3'=-3S_4,\qquad S_4'=-4S_5.
\]

Using the reciprocal and product rules, the source further states the derivative formulas for `fS = 1/S₂`:

\[
f_S'=\frac{2S_3}{S_2^2},\qquad
f_S''=-\frac{6S_4}{S_2^2}+\frac{8S_3^2}{S_2^3},
\]

\[
f_S'''=\frac{24S_5}{S_2^2}-\frac{72S_3S_4}{S_2^3}+\frac{48S_3^3}{S_2^4}.
\]

These formulas are significant because they derive the first and second derivatives of the function called `phi` and `phi-prime` in the preprint from the explicit series model, rather than leaving the differentiation chain as a premise. However, the Lean toolchain is unavailable in this authoring runtime, so these declarations have not been compiled and must be considered *source-level formalization awaiting elaboration*.

## Additional independent checks

The following scripts were executed in this increment:

- `python lean4/scripts/check_lean_hygiene.py`: passed the text scan for 20 Lean source files, finding no `sorry`, `admit`, or custom `axiom` tokens. This is not a parser or kernel check.
- `python audit/verify_new_lean_identities.py`: five symbolic Schur/algebra identities passed.
- `python audit/verify_boundary_identities.py`: four exact boundary algebra identities normalized to zero.
- `python audit/verify_new_series_identities.py`: four reciprocal-power telescoping identities normalized to zero.
- `python audit/verify_series_derivative_formulas.py`: the symbolic identities for the first three derivatives of `1/S₂` normalized to zero after substituting `S₂'=-2S₃`, `S₃'=-3S₄`, and `S₄'=-4S₅`.
- `bash -n lean4/scripts/build.sh lean4/scripts/install_lean_or_source.sh`: passed shell syntax checks.

None of the Python/SymPy checks substitutes for Lean elaboration or verifies the analytic assumptions behind the series identities.

## Remaining mathematical obligations (not completed)

### 1. Connect the exterior-square quadratic form to the Schur proof

The source proves the rank-one compound-matrix entry formula and the finite-sum Schur lower bounds. The equality between the complete pair-indexed quadratic form for `2 A I^{∧2} - ∧² C` and the sum-of-squares expression in equation (4.1) of the preprint is not yet proved as a single finite-sum identity. That link must be completed before the Schur argument establishes positivity of the actual exterior-square matrix.

### 2. Special functions and certificates

The source now has derivative and elementary tail results for its own reciprocal-power series model. Still missing are (i) an explicit formal choice/identification of the paper's trigamma function by this series definition, (ii) the global scalar inequality `I(a,b)>0`, (iii) the derivation of `Tᵢ₀ ≤ A₀` and `A₀Yᵢ ≤ E²` from the reciprocal-trigamma estimates, (iv) formal Hurwitz-zeta/Euler–Maclaurin remainder estimates, and (v) an actual Lean data term for all archived interval leaves and proofs of their endpoint enclosure fields. The generic `ScalarBoxCertificate` and recursive cover structures do not, on their own, certify any of the archived leaves.

### 3. Concrete geometry

Existing algebra proves pointwise pullback-metric identities, Gram inverse identities, entrywise shape-matrix similarities, and an abstract Gauss quotient bound assuming an ordered spectrum. Still absent are the concrete smooth embedding and its derivative calculation, the actual second-fundamental-form identification, a formal Gauss-equation proof for the Dirichlet family, and the spectral facts linking the shape operator's eigenvalues to the abstract ordered list.

## Build status

No `lake build` has been run successfully. `lean`/`lake` are not installed in the authoring environment, and outbound DNS for GitHub/release hosts fails, so I cannot claim that the latest sources elaborate. The pinned version remains Lean 4.19.0 / Mathlib v4.19.0. A GitHub Actions workflow is in the package to run the compiler check on a network-enabled runner.

## Bottom line

This increment adds the derivative chain through the third derivative of the reciprocal-square series model, backed by termwise summable derivative majorants and exact symbolic algebra audits. It does **not** complete the end-to-end Lean proof of the conditional all-dimensional Dirichlet curvature theorem. The outstanding items above are substantive proof obligations, not merely packaging work.
