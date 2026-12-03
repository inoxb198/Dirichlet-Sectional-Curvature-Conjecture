# Lean continuation report — v14

Date: 22 October 2026

## Main increment: compact strict concavity from all 17,207 archived leaves

This version connects the compact `phi'' < 0` interval archive to proof-producing Lean interfaces. The new theorem candidate is:

```lean
CurvatureFormalization.phiSecondSeriesModel_neg_on_compact
```

Its intended statement is that the reciprocal-square series model's third derivative (the quantity called `phiSecondSeriesModel` in the sources) is strictly negative on `[1/20, 10]`. The proof composes:

1. an exact telescoping Euler–Maclaurin enclosure for the reciprocal-fifth series `S₅`;
2. the signed-tail interval enclosures for `S₂`, `S₃`, and `S₄`;
3. the exact numerator identity
   `phi'' = 24 * (S₅*S₂^2 - 3*S₃*S₄*S₂ + 2*S₃^3) / S₂^4`;
4. 17,207 rational corner-margin records, checked in chunks with `native_decide` in the generated Lean source;
5. an exact correspondence between the record intervals and leaves of `ArchiveCertificateData.phiConcavityCompactCover`;
6. the inductive coverage theorem for that recursive bisection tree.

The row checker is based on a stored ceiling of `10^18 * W_upper`, where

`W_upper = S5Upper(lo)*S2Upper(lo)^2 - 3*S3Lower(hi)*S4Lower(hi)*S2Lower(hi) + 2*S3Upper(lo)^3`.

Each stored tick is negative. Its rational expression is recomputed exactly in Lean; the separate Python audit independently recomputes the Fraction expressions and verifies the exact ceiling direction. This does not use floating point as an acceptance condition.

## New source and scripts

- `lean4/BetaCurvature/FifthPowerTailEnclosure.lean`
  - proves exact rational identities for the one-step residual and the positive telescoping remainder gap for `S₅`;
  - proves the remainder bounds and derives a two-sided `S₅` signed-tail enclosure using finite telescoping and convergence of the remainder expression to zero.
- `lean4/BetaCurvature/ConcavityScalarBound.lean`
  - propagates `S₂`–`S₅` endpoint enclosures to an upper bound on the numerator `W`;
  - proves strict negativity of `phiSecondSeriesModel` from an exact negative endpoint margin.
- `lean4/CurvatureFormalization/PhiSecondConcavityAudit.lean`
  - provides rational endpoint functions and cast bridges to the real-valued series bounds;
  - defines the row record, exact validity condition, and recursive interval-leaf enumeration.
- `lean4/CurvatureFormalization/PhiSecondConcavityData.lean`
  - generated list of 17,207 rational records in 34 chunks.
- `lean4/CurvatureFormalization/PhiSecondConcavityReplay.lean`
  - generated chunked `native_decide` row checks;
  - composes row validity, row-to-cover correspondence, and interval coverage into `phiSecondSeriesModel_neg_on_compact`.
- `audit/generate_phi_second_concavity_data.py`
  - regenerates the high-precision rational `W_upper_ticks` table using `fractions.Fraction`.
- `audit/verify_phi_second_corner_data.py`
  - independently recomputes and checks all 17,207 corner values, exact ceilings, source digest, and cover partition.
- `audit/generate_lean_phi_second_concavity_data.py` and `audit/generate_lean_phi_second_concavity_replay.py`
  - regenerate the Lean data and proof candidates.
- `audit/verify_fifth_em_identities.py`
  - independently checks the two fifth-power residual identities by symbolic rational algebra.

The main `CurvatureFormalization.lean` umbrella imports the new replay module, so a full library build will exercise it.

## Checks performed in this environment

- `audit/generate_phi_second_corner_data.py`: passed, producing 17,207 intervals with all exact `W_upper` values negative; closest diagnostic upper was approximately `-3.16776666103352e-12`.
- `audit/verify_phi_second_corner_data.py`: passed; recomputed every `S₂`/`S₃`/`S₄`/`S₅` endpoint, all ceiling directions, exact source SHA-256, and contiguous partition of `[1/20,10]` using rational arithmetic only.
- `audit/verify_fifth_em_identities.py`: passed both residual identities and positive-numerator-coefficient checks.
- `audit/generate_lean_phi_second_concavity_data.py`: emitted 17,207 rows in 34 source chunks.
- `audit/generate_lean_phi_second_concavity_replay.py`: emitted 268 64-row `native_decide` checks plus recursive aggregation and the compact root theorem candidate.
- `lean4/scripts/check_lean_hygiene.py`: passed 37 Lean source files; it found no `sorry`, `admit`, or custom `axiom` tokens.

These checks are source-generation, rational-algebra, data, and hygiene checks. They do **not** run Lean's parser, elaborator, compiler, or kernel.

## Compiler status

No `lake build` result is claimed. The authoring environment has no `lean`, `lake`, or `elan` executable and cannot resolve `github.com`, so Mathlib cannot be fetched here. The user previously installed Lean 4.19.0 on Windows, but Lake's Mathlib clone failed with `fatal: invalid hash`; using WSL/Linux or fixing the Windows Git process-interference issue remains the path to compiler checking.

To check the new theorem in a network-enabled Lean 4.19.0 / Mathlib v4.19.0 environment:

```bash
cd lean4
lake update
lake exe cache get
lake build CurvatureFormalization.PhiSecondConcavityReplay
lake build CurvatureFormalization
lake build
```

First-generation `native_decide` proofs over exact rational records can be computationally substantial. If a build reports elaboration errors, fix them and rerun; source-hygiene is not a substitute for this step.

## Still outstanding

This closes a substantial source-level proof path for the compact `phi'' < 0` region, but does not finish the all-dimensional curvature result. Remaining major obligations include:

1. compiler-checking every new module and replay theorem;
2. proving the remaining global auxiliary-scalar regions: very small `a` via `I/a²`, small `b` via `I/b⁴`, and unbounded tail regions;
3. completing the exterior-square quadratic-form regrouping and concrete instantiation of the finite Schur estimate;
4. constructing the actual smooth Lorentzian embedding, proving the induced metric and second fundamental form, formalizing the Gauss equation, and connecting those identities to the concrete Dirichlet curvature operator;
5. retaining the Beta curvature lower bound as an explicit conditional hypothesis unless a separate proof of that bound is supplied.

Consequently, the source now contains a coherent proof candidate for the compact concavity theorem, but the project as a whole remains not yet kernel-verified and the final Dirichlet theorem remains conditional.
