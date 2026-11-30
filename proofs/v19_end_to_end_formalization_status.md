# v19 formalization status

The current source contains an all-ordered-index exterior-square contraction identity, third-order graph path derivatives, vector-level coordinate Gauss derivation, a concrete pointwise first-frame decomposition, and sound proof-carrying schemas for the small-coordinate scalar covers.

The v19 addition imports `DirichletGraphFrameDecompositionV18.lean` into the end-to-end root. The new theorem solves for explicit tangent and timelike-normal coefficients for any ambient vector, applies the decomposition to the graph's mixed second variation, and proves that the normal coefficient is the negative of the explicit second-form entry under the assumed `chi''` identity.

Exact-rational regression scripts listed in `LEAN_CONTINUATION_REPORT_v19.md` pass. They check algebraic identities and certificate tables independently of Lean.

**Not yet complete:** the full derivative-level Gauss–Weingarten constructor for the explicit graph is not instantiated; the small-a and small-b leaf analytic enclosures and four residual scalar region results are not populated; the series model has not been connected to Mathlib's named trigamma; and the Lean files have not been kernel-checked because `lean`, `lake`, and `elan` are unavailable in this runtime. Thus the package is a source-level continuation with explicit remaining obligations, not a fully verified end-to-end proof.

Additional v19 note: `FiniteExteriorSquare.lean` now has both a global
nonnegativity corollary and a strict positivity criterion for the complete
ordered-index contraction, derived from the proved-in-source contraction
identity. They are source-level additions until Lean 4.19.0 can elaborate them.
