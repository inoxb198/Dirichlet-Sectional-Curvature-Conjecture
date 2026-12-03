# Lean 4 continuation report — v10 (22 October 2026)

## What changed

This increment adds a more concrete proof-producing path from reciprocal-series enclosures to the two-variable scalar inequality.

### 1. Named series and model derivative chain

`lean4/BetaCurvature/SeriesModel.lean` names

- `fSeriesModel = 1 / S₂`,
- `phiSeriesModel = 2 S₃ / S₂²`,
- its first derivative expression in `S₂,S₃,S₄`, and
- its next derivative expression in `S₂,S₃,S₄,S₅`.

It composes the source-level termwise differentiation results into `fSeriesModel_derivative_chain`, and obtains a uniform positive-interval enclosure for `S₂`, `S₃`, `fSeriesModel`, and `phiSeriesModel` from finite reciprocal-power sums and exact telescoping tails. These functions are defined by the explicit series in this project; this is not an independent theorem identifying them with a separately imported Mathlib trigamma symbol.

### 2. Derived interval bounds for a rational box

`lean4/CurvatureFormalization/SeriesCertifiedLeaves.lean` defines interval endpoints for `f` and `φ`, and derives box-wise safe bounds for

- `Δ(a,b) = f(a+b)-f(a)-f(b)` from an interval enclosure for `a+b` and upper bounds for `f(a)` and `f(b)`;
- `φ(a)` and `f(b)`;
- `φ(a+b)-φ(b)` from an upper bound at `a+b` and a lower bound at `b`.

These bounds are justified by `series_model_enclosure_on_interval`; no numerical samples or floating-point comparisons are involved.

### 3. Proof-carrying scalar leaf theorem

`SeriesScalarPositivityLeaf` stores natural-number truncation lengths and rational corner constants `D,P,F,G`. Each leaf must carry Lean proofs that its constants bound the derived endpoint expressions, as well as positivity of `D` and the exact corner margin

`D^2 - P * F * max G 0 > 0`.

`SeriesScalarPositivityLeaf.positive` then proves the actual series-model auxiliary inequality is positive at every real point of that rational box. The `max G 0` formulation means the proof does not quietly assume monotonicity of `φ` to know the sign of the gap `φ(a+b)-φ(b)`.

`series_model_positive_on_series_cover` composes the leaf theorem with recursive cover completeness. `SplitCover.AllLeavesSatisfy_mono` supports this composition while preserving the original cover tree.

This closes a formal interface gap: an accepted leaf now obtains every infinite-series endpoint enclosure from the proved series bounds, with only explicit rational corner comparisons as leaf data.

## What this does not yet close

- The new leaf structure has **not** been instantiated for the archived leaves. Their compact-box margins rely on sharper signed Euler–Maclaurin/Hurwitz-zeta remainder estimates; the elementary telescoping tails here are too wide on many boxes. Either those sharper remainder bounds must be formalized, or a new sufficiently fine certificate cover must be generated and replayed.
- The global inequality `I(a,b)>0` therefore remains unproved in Lean.
- The full exterior-square quadratic form identity still needs to be shown from the entrywise compound identity, including all off-diagonal couplings.
- The smooth Lorentzian embedding and its derivative, identification of the second fundamental form, manifold Gauss equation, and the connection to the concrete top eigenvalues remain unformalized.
- The scalar transfer inequalities and final conditional all-dimensional Dirichlet theorem are not yet connected end-to-end.
- The actual Lean source is not build-verified. `lean`/`lake` are unavailable in the authoring container and outbound GitHub DNS fails here. The new `.lean` files have not been run through `lake build` or Lean's kernel.

## Checks run for this increment

- `python lean4/scripts/check_lean_hygiene.py`: passed for 24 Lean source files; this is a text scan only, not a Lean parser or kernel check.
- `bash -n lean4/scripts/build.sh lean4/scripts/install_lean_or_source.sh`: passed.
- Independent symbolic scripts passed the existing boundary identities, scalar Schur identities, series tail identities, and derivative-formula algebra. Those scripts establish the checked algebraic identities only.
- The updated addendum and combined preprint compiled to 7 and 31 pages respectively with `pdflatex`; the new final pages were rendered and inspected.

## Build on a network-enabled machine

From `lean4/`, use the pinned Lean 4.19.0 toolchain and Mathlib v4.19.0, then run `lake update`, `lake exe cache get`, and `lake build`. Treat all declarations in this increment as source candidates until that succeeds. If elaboration errors occur, fix them before using the declarations as formal proof results.
