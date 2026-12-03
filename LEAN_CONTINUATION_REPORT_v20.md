# v20 continuation report: finite contraction, Gauss chain, and scalar leaves

## Executive status

v20 improves the source-level proof architecture and the data audit for the two cancellation-sensitive scalar regions. It is **not a completely kernel-checked end-to-end proof**. The source changes are Lean theorem candidates and the test suite is not a substitute for running Lean 4.19.0/Lake. This report explicitly separates (a) algebraic theorems expressed in Lean source, (b) exact-rational Python audits, and (c) unresolved analytic instantiations.

## 1. Ordered finite-index exterior-square contraction

The root `lean4/CurvatureFormalizationEndToEnd.lean` imports `CurvatureFormalization.FiniteExteriorSquare`. The source gives the complete ordered finite-index contraction identity and positivity corollaries, rather than relying solely on sampled matrix entries. Independent exact-rational checks previously passed:

- 1,000 rank-one compound-entry cases;
- 120 finite-dimensional exterior-square quadratic-form cases;
- 40 full ordered-index contraction cases;
- 250 sharp Schur-minimizer equality cases.

These are regression tests for the algebra. They do not parse or kernel-check the Lean theorem. No new hypothesis should be inferred from the random/exact-rational test counts.

## 2. Smooth graph/Gauss–Weingarten chain

`lean4/CurvatureFormalization/GaussWeingartenDifferentiateV20.lean` adds a finite-sum product-rule theorem `differentiate_first_frame_decomposition`. It derives the second-frame decomposition by differentiating a first-frame decomposition valid in a neighborhood; it does not take the second-frame identity as an input field.

The path-data adapter also derives:

- the normal derivative/tangent pairing from differentiated pathwise normal–tangent orthogonality and the timelike unit-normal sign;
- the second-frame decomposition from the first-frame identity and the derivative witnesses;
- the coordinate Gauss equation from the vector-level Gauss–Weingarten data.

`DirichletGraphFrameDecompositionV18.lean` explicitly solves the pointwise tangent/normal frame coefficients for the Dirichlet graph. `SmoothDirichletThirdVariationV18.lean` contains path derivatives of the actual first and second variation components and the symmetry of third mixed variations. The graph reconstruction audit passed 250 exact-rational vector cases, including timelike normal norm/sign checks.

### Remaining geometric obligation

There is not yet a single concrete constructor of `GaussWeingartenPathData` that proves every derivative field from the explicit graph coefficient functions. In particular, the coefficient paths `connectionPath` and `secondFormPath`, their derivative values, and the normal path derivatives still appear as derivative witnesses in the path-data record. The pointwise frame coefficients are explicit, but their derivatives have not been assembled into that record in a fully checked Lean development. Thus the generic theorem chain is stronger than v19, but the concrete smooth-hypersurface/Gauss chain is not yet closed end-to-end.

## 3. Small-a and small-b scalar certificates

The generated data tables are:

- `certificates/v20_leaf_constants/small_a_scaled_leaves.tsv`: 10,567 leaves, split as 10,533 + 33 + 1;
- `certificates/v20_leaf_constants/small_b4_component_leaves.tsv`: 29 leaves, split as 11 + 18.

The new P=2 auditors (`audit_I_small_a_boxes_lean_em.py` and `audit_I_b4_boxes_lean_em.py`) use the two-correction Euler–Maclaurin tails aligned with the current Lean endpoint definitions. The earlier, higher-order auditors remain in place as independent, tighter checks. The P=2 leaf audits reported positive margins throughout. `audit_v20_contract.py` recomputes each emitted rational margin using Python `Fraction` exactly and validates counts and schema formulas. `audit_v20_summary.py` provides minimum exact rational margins by region.

The data tables contain constants, interval coordinates, and positive rational schema margins. These are **not yet proofs** of the analytic pointwise-bound fields required by `SmallAScaledScalarLeaf` and `SmallB4ScalarLeaf`. The table rows have not yet been imported/generated as proof-carrying Lean terms, and the global assembly structure still takes the corresponding `AllLeavesHave...` propositions as explicit inputs.

## 4. Scalar regions not yet closed

The global scalar assembly remains conditional on these components:

1. the small-square theorem for `0 < a,b <= 1/10`;
2. conversion of the 10,567 small-a rows into analytic Lean leaf records, including the pointwise endpoint inequalities;
3. conversion of the 29 small-b rows into analytic Lean leaf records;
4. the three large/tail region proofs (`largeAModerateB`, `largeASmallB`, `largeB`);
5. an analytic Lean proof for the near-zero and large-argument tails associated with the global `phi''` concavity strategy. The compact `[1/20,10]` interval audit is separately covered by the source-level interval theorem, but the external Python cover audit alone is not a Lean proof for the tails.

The direct-I endpoint regions do have archived endpoint-replay source and were independently audited over 8,653 and 32,576 boxes. Those checks validate the audit implementation/data but, unless the corresponding Lean root is built, do not certify the entire global theorem by kernel reduction.

## 5. Audit summary

Previously successful standalone audits in the working session reported:

- direct-I endpoint audit: 8,653 and 32,576 boxes passed; smallest reported exact lower bounds approximately `9.3302e-10` and `3.8517e-9`;
- high-order small-a audit: 10,533, 33 and 1 leaves passed;
- Lean-aligned P=2 small-a audit: 10,533, 33 and 1 leaves passed;
- high-order small-b audit: 11 and 18 leaves passed;
- Lean-aligned P=2 small-b audit: 11 and 18 leaves passed;
- large-a tail audit: 77 intervals passed; minimum reported lower bound approximately `1.7995e-6`;
- compact phi-concavity audit: 17,207 intervals passed; all computed rational upper bounds were negative;
- v20 data contract: 10,567 small-a and 29 small-b row counts correct, with all exact rational schema margins positive;
- coordinate Gauss algebra, explicit graph-frame reconstruction and `I/b^4` algebra regression tests passed;
- source-hygiene scan found no textual `sorry`, `admit` or custom `axiom` tokens in the scanned Lean files; Python syntax compilation passed.

A later all-in-one audit rerun exceeded the outer runtime limit during the slow P=2 small-a endpoint script. It emitted no counterexample; the earlier standalone result remains recorded above. `audit/v20_check_log.txt` records this limitation instead of treating a timeout as a pass.

## 6. Reproducibility and verification limit

Run from `curvature_proof_package/`:

```bash
python certificates/audit_scripts/export_v20_small_a_lean_em.py
python certificates/audit_scripts/export_v20_small_b4_lean_em.py
python certificates/audit_scripts/audit_v20_contract.py
python certificates/audit_scripts/audit_v20_summary.py
python audit/verify_exterior_square_identity.py
python audit/verify_v18_gauss_algebra.py
python audit/verify_v19_graph_decomposition.py
python audit/verify_v18_b4_identity.py
python lean4/scripts/check_lean_hygiene.py
```

The intended Lean toolchain is `leanprover/lean4:v4.19.0` in `lean4/lean-toolchain`. This runtime has no `lean` or `lake` executable, and DNS/network access is unavailable for installation. Consequently the new theorem files and root import have **not** been elaborated by Lean in this environment. The Python audits establish exact arithmetic/data consistency for their stated domains, not Lean kernel verification or proof of the unresolved analytic fields.
