# Lean curvature proof continuation — v21

## Summary

v21 corrects the direct-series endpoint bridge that was inconsistent in the previous source. It also adds a regression audit that checks the endpoint direction in the Lean source against the rational endpoint evaluator, recomputes every small-coordinate schema margin using exact `Fraction` arithmetic, and records the current proof boundary in one place.

**This is a source-level continuation, not a declaration that the entire project is formally verified.** Lean 4.19.0 and Lake were not available in this runtime, so no compiler/kernel-check claim is made for the changed or previously added Lean sources.

## Concrete changes

1. `lean4/CurvatureFormalization/SeriesCertifiedLeaves.lean` explicitly uses `series_model_EM_enclosure_on_interval`, matching the signed Euler--Maclaurin expressions in `SeriesModel.lean` and the rational `qSeries*` endpoint calculations.
2. The lower bound for `Delta(a,b) = f(a+b)-f(a)-f(b)` uses the lower-left point `(xLo,yLo)`, then invokes the proven monotonicity of `additiveIncrement` in both coordinates. The previous whole-box subtraction direction is no longer used.
3. The upper bound for `phi(a)` is evaluated at `xHi`, the `f(b)` upper bound at `yHi`, and the gap upper bound uses `phi(xHi+yHi)` above and `phi(yLo)` below. The proof invokes the existing `phiSeriesModel_le_of_le_positive` lemma explicitly.
4. The new `certificates/audit_scripts/audit_v21_endpoint_alignment.py` checks those source links and recomputes the 10,567 small-a and 29 small-b schema margins exactly.
5. `proofs/v21_endpoint_bridge_derivation.md` records the inequalities and explains the certificate-to-function bridge step by step.

## Checks rerun for v21

| Audit | Result |
|---|---:|
| Direct-I rational boxes | 8,653 + 32,576 = 41,229 boxes passed |
| Small-a EM audit | 10,533 + 33 + 1 = 10,567 boxes passed |
| Small-b `I/b^4` EM audit | 11 + 18 = 29 boxes passed |
| Large-a tail cover audit | 77 intervals passed |
| Compact `phi''` negativity certificate | 17,207 intervals passed; every exact upper bound negative |
| Small-square Taylor/Bernstein audit | degree-50 certificate passed, `H > 7.9` on the tested square |
| Small-/large-tail `phi''` audit | rational/symbolic assertions passed |
| Exterior-square/contraction audit | 1,000 compound entries; 120 full exterior-square cases; 40 ordered-index contraction cases; 250 sharp-Schur cases passed |
| Graph-frame/normal algebra audit | 250 reconstruction and 250 normal-sign/unit checks passed |
| Cancellation-free `b^-4` identity audit | 500 exact-rational parameter cases passed |
| v20/v21 rational schema audit | all 10,567 small-a and 29 small-b stored margins recomputed exactly and positive |
| Source hygiene text scan | 50 Lean source files; no `sorry`, `admit`, or custom `axiom` tokens found |

The hygiene scan is textual. The Python tests are exact or interval-algebra audits of the data/scripts they exercise. Neither checks Lean syntax or kernel proof terms.

## Actual remaining formalization gaps

### A. Concrete smooth graph-to-Gauss constructor

The pointwise graph-frame/normal decomposition is present, and `GaussWeingartenPathData.toVectorData` derives the second-frame formula and normal-derivative pairing from pathwise data. The actual graph has **not** yet been assembled into a value of `GaussWeingartenPathData`: the source still needs chain-rule proof terms for the pathwise tangent/normal coefficient functions, their derivatives, and the identifications at the base point. The generic structure's derivative fields cannot be presented as a concrete graph proof.

### B. Small-a certificate instances

`small_a_scaled_leaves.tsv` has 10,567 exact rational rows and positive algebraic margins. The global assembly still needs, for each leaf, pointwise proofs of the lower bound on `Delta/a`, upper bounds on `phi(a)/a` and `f(b)`, and upper bound on the divided phi-gap. The current data audit does not establish these analytic endpoint bounds.

### C. Small-b certificate instances

`small_b4_component_leaves.tsv` has 29 rows with positive exact schema margins. It does not yet give Lean proofs of the seven pointwise component bounds needed by `SmallB4ScalarLeaf` over each rectangle.

### D. Remaining scalar regions

The small-square and analytic tail assertions have passing standalone Python/rational certificates, but their complete analytic derivations have not been connected to corresponding Lean theorems. The root global-positivity theorem still takes these unresolved regional statements as inputs.

### E. Kernel verification

Run the project build with Lean 4.19.0 and its pinned Mathlib dependency and resolve all elaboration errors before calling any part of the updated Lean project machine-verified. A source hygiene scan is not a substitute for this step.

## Recommended next formalization order

1. Install/use the pinned Lean toolchain and compile the current root import graph first; repair compile errors before adding more source.
2. Turn the endpoint formulas in v21 into fully compiled theorem lemmas (the mathematical proof path is now aligned).
3. Formalize interval bounds for `phi'` and complete the small-a pointwise enclosure construction from the archived rational endpoints.
4. Formalize the seven `I/b^4` component enclosures and instantiate all 29 leaves.
5. Complete the concrete graph path-derivative constructor.
6. Replace the small-square and three scalar-tail residual fields with proven Lean theorems, then prove the unconditional global theorem.
