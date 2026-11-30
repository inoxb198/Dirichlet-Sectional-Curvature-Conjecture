# Fisher–Rao Dirichlet curvature: proof and Lean 4 package

This bundle collects the two mathematical proof modules, their exact-rational certificate material, and a Lean 4 development of key algebraic layers.


## Continuation v16 — exterior-square and Lorentzian chain

`proofs/v16_exterior_square_and_lorentzian_chain.md` gives a complete mathematical derivation of the full exterior-square sum-of-squares identity, the exact Schur-block minimization (including its equality point), the aggregate substitution yielding the scalar corner expression, and the Lorentzian embedding / second-fundamental-form / Gauss-equation chain. It explicitly proves the case where the distinguished `(1,2)` coordinate is zero, which is needed to pass from the scalar Schur coefficient to positive definiteness.

`lean4/CurvatureFormalization/ExteriorSquareSchur.lean` now adds `exterior_pair_schur_form_positive_of_support` and its aggregate-corner/superadditivity compositions `exterior_pair_schur_form_positive_of_aggregate_corner_gap_support` and `exterior_pair_schur_form_positive_of_superadditive_corner_gap_support`. These source-level Lean theorem candidates handle the zero-distinguished-coordinate cases as well as the scalar Schur-gap case. Because Lean/Lake is unavailable here, they are **not compiler-verified**. The full finite-index contraction identity and smooth differential-geometric chain are still not formalized end-to-end in Lean.

`audit/verify_exterior_square_identity.py` runs exact-rational regression checks for the entry identity, the full finite-dimensional quadratic identity, and the sharp Schur minimizer; its finite tests supplement but do not replace the universal hand proof. The v16 continuation report is `LEAN_CONTINUATION_REPORT_v16.md`.

## Main deliverables

## Historical continuation (v15) — 23 October 2026 (superseded by v16)

The latest continuation report is `LEAN_CONTINUATION_REPORT_v15.md`. Version 15 refines `lean4/CurvatureFormalization/SeriesCertifiedLeaves.lean`: it uses conservative interval enclosures for the series-defined functions throughout each box and treats the increment factor with `max gapUpper 0`, avoiding a hidden assumption on the sign of the increment gap. Exact-rational certificate data and the existing generated regional proof candidates are retained. The source-hygiene result is recorded in `audit/lean_source_audit_v15.log`.

**Historical note:** this was the status at v15. See the v16 section above for the additional manuscript-level exterior-square and Lorentzian/Gauss derivations and updated certificate audits. The Lean project still has not been compiled in this authoring environment, and the entire development is not claimed as end-to-end kernel-verified; the headline extension remains conditional on the stated Beta curvature bound until all analytic hypotheses and interfaces are connected in a compiler-checked formal proof.


- `preprint/complete_chain_preprint.pdf` — combined volume: Part I (Dirichlet extension), Part II (Beta boundary curvature bound), and a 7-page Lean formalization addendum.
- `preprint/complete_chain_preprint.tex` — LaTeX wrapper that assembles the two component PDFs. Recompile after building the component PDFs.
- `preprint/dirichlet_extension.tex` and `preprint/preprint_dirichlet.pdf` — revised source and separately compiled Part I. The revision accurately distinguishes the conditional Dirichlet implication from the separate Beta-bound proof, and documents the Lean boundary.
- `preprint/beta_curvature_companion.tex` and `.pdf` — the companion exact-rational computer-assisted Beta curvature proof.
- `preprint/lean_formalization_addendum.tex` and `.pdf` — exact Beta-boundary identities added to the Lean source and the current verification boundary.
- `lean4/` — Lean 4 source, Lake project, pinned toolchain, and per-module proof scope.
- `certificates/` — extracted original Dirichlet certificate supplement, including scripts, rational leaf data, audit reports, and source preprint.
- `source/` — original uploaded ZIP/PDF provenance.
- `audit/` — rerun status, LaTeX logs, and PDF renders.

## Mathematical claim and status

The conventional analytic/computer-assisted proof chain is split into two parts. Part I proves the all-dimensional Dirichlet theorem from the Beta boundary gap and the scalar transfer results. Part II gives a separate computer-assisted proof of the Beta bound. The supplied certificate scripts accept or reject boxes using exact rational arithmetic or outward-rounded integer intervals; floating-point values are used for diagnostics only.

**This package is not an end-to-end Lean verification of the curvature theorem.** The Lean files formalize the reduced curvature-gap equivalence, monotone-corner interval logic, rational polynomial identities, broad region-assembly logic, the core tail-transfer inequality, the exact Beta-boundary identity `L₀ = G/Δ` plus its composition with scalar transfer, and the `A ≥ 1/2` scalar spectral case under an explicit spectral-domination premise, the scalar Schur minimization inequality, the increment-splitting deduction, and a generic rational-box cover-tree theorem. The analytic bridge from the actual trigamma series to all scalar enclosures, every leaf certificate, and the Lorentzian differential-geometric computation have not yet been connected into a single kernel-checked theorem.

The new `SchurScalar.lean`, `SplitCover.lean`, and `BetaCurvature/IncrementLemmas.lean` modules extend the algebraic core. The Schur module now also proves the weighted finite-sum Cauchy–Schwarz lemma and a finite-sum version of the Schur bound. The split-cover theorem remains generic and is not yet instantiated by the archive’s actual leaf data; the increment lemma is not yet connected to the analytic special-function definitions. The Schur theorem likewise still needs instantiation in the concrete exterior-square geometric formulas.

The Lean/Lake executables were not installed in the authoring environment. I tried the elan installer and a shallow clone of `leanprover/lean4` at `v4.19.0`; both failed because `raw.githubusercontent.com` / `github.com` could not be resolved by the environment. Therefore, the Lean project was not compiled here. No `sorry`, `admit`, or custom `axiom` declarations appear in the included Lean sources, but compilation against the pinned toolchain is still required before treating the source files as build-verified.

## Build the Lean project

From `lean4/`, first use the install-or-source fallback (needs GitHub access), then build:

```bash
scripts/install_lean_or_source.sh
scripts/build.sh
```

The `build.sh` script runs `lake update`, attempts the Mathlib cache, and then executes `lake build`. A root-level GitHub Actions workflow is provided for running the actual compiler check in a network-enabled runner.

The build imports `Mathlib` and uses the `leanprover/lean4:v4.19.0` toolchain. See `lean4/README.md` for the formalization map and precise non-goals.

## Reproduce the certificate checks

From `certificates/dirichlet_curvature_proof_supplement/`:

```bash
python verify_all.py
```

Python 3 and SymPy are required by the suite. The wrapper can take several minutes. For an audit report of the individual script reruns executed while preparing this bundle, see `audit/dirichlet_certificate_audit_report.md`.

From `audit/`:

```bash
python beta_certificate.py
```

This reruns the companion Beta checker; it uses only the Python standard library.

## Rebuild the PDFs

From `preprint/`:

```bash
pdflatex dirichlet_extension.tex
pdflatex dirichlet_extension.tex
cp dirichlet_extension.pdf preprint_dirichlet.pdf
pdflatex beta_curvature_companion.tex
pdflatex beta_curvature_companion.tex
pdflatex lean_formalization_addendum.tex
pdflatex lean_formalization_addendum.tex
pdflatex complete_chain_preprint.tex
pdflatex complete_chain_preprint.tex
```

The combined source uses `pdfpages` to assemble the two component papers and the formalization addendum. The updated 28-page result was rendered to images, and representative pages of both the combined PDF and the formalization addendum were inspected for layout and clipping.


## v4 continuation (22 October 2026)

The v4 source increment adds three further formal layers: (i) entrywise expansion of the rank-one second compound and an explicit separated-coordinate Schur bound with its aggregate-corner identity, (ii) infinite telescoping remainder bounds and a positive-interval enclosure for the reciprocal-square-series model, and (iii) Lorentzian Gram quadratic-form positivity and the existing exact left/right inverse, shape-operator, and compound-entry identities. The reciprocal-square series is not yet connected to Mathlib's named trigamma function, and no actual archive leaf has yet been imported as a kernel-checked enclosure. The full exterior-square quadratic regrouping and the actual smooth embedding/Gauss/spectral reconstruction also remain incomplete. These limitations are recorded in `LEAN_CONTINUATION_REPORT_v4.md`; no Lean build was available in the authoring environment.


## v5 continuation (22 October 2026)

`BetaCurvature/TrigammaTailBounds.lean` now includes a rigorous exact-telescoping lower bound `S₂(x)>1/x`, the consequent strict bound for the inverse series model `1/S₂(x)<x`, simple upper bounds `S₂(x)≤x⁻²+x⁻¹` and `S₃(x)≤x⁻³+x⁻²`, a reciprocal lower bound `1/S₂(x)≥x²/(x+1)`, and an arbitrary-error finite-head enclosure. The latter gives `P_N≤S₂≤P_N+ε` for some positive `N` and hence `1/(P_N+ε)≤1/S₂≤1/P_N`.

These results improve the rigor of the infinite-series truncation interface. They remain results about the explicitly defined series model, not an end-to-end proof of the reciprocal-trigamma inequalities. The full exterior-square quadratic regrouping, actual scalar-certificate leaf instantiation, the derivative/special-function chain, and the concrete Lorentzian/Gauss equation are still unresolved; no `lake build` / kernel-verification result is claimed. See `LEAN_CONTINUATION_REPORT_v5.md`.


## v7 archive coverage addition

The optional Lean library `ArchiveCertificateData` embeds exact midpoint subdivision trees reconstructed from `phi_concavity_leaves.txt` (17,207 leaves) and `ineq1_mid100_leaves.txt` (32,576 leaves). Its inductive theorems prove root coverage. It does not formalize the analytic per-leaf enclosures or scalar positivity yet. Regenerate with `python audit/generate_archive_cover_trees.py` from the package root.


## v8: embedded certificate-cover data (22 October 2026)

The optional `lean4/ArchiveCertificateData.lean` library now contains nine concrete rational trees reconstructed from archived certificate leaf files. The generated coverage theorems prove root coverage for all nine represented regions; the 11-leaf corrected small-`b` cover additionally carries its stored exact rational margins and proofs that they are positive. Regenerate with `python audit/generate_archive_cover_trees.py` from the package root. This proves cover geometry and positivity of stored rational values only; it does not yet formally establish the special-function enclosure soundness or prove the global auxiliary inequality. No Lean compiler result is claimed.

## Latest formalization increment (v10)

The core Lean source now includes `CurvatureFormalization/SeriesCertifiedLeaves.lean`, which proves scalar auxiliary positivity on a rational box from finite-sum/telescoping endpoint enclosures and rational corner margins. It exposes `series_model_positive_on_series_cover` to compose proof-carrying leaf certificates with recursive cover completeness. The existing archived leaves are not yet converted to these certificates, because the archive uses sharper Euler–Maclaurin interval bounds. No `lake build` has yet succeeded, so this remains uncompiled source pending kernel verification.

## v11 continuation: monotonicity and exact direct-I corner data

The v11 increment adds `CurvatureFormalization/PhiMonotonicity.lean`. It joins the small, compact, and large proofs of positivity of the derivative of the series model, derives strict monotonicity of `phiSeriesModel`, and proves monotonicity of the two-coordinate increment. `SeriesCertifiedLeaves.lean` uses these facts to derive sharper corner bounds for the increment and the two hi terms, instead of assuming those corner reductions.

`CurvatureFormalization/RegionalSeriesLeafExamples.lean` supplies one concrete exact-rational proof candidate for the first leaf of the `[1/10,100]^2` direct-I cover. `CurvatureFormalization/ArchivedSeriesCertificateBridge.lean` composes the recursive cover theorem with these scalar leaf certificates, conditionally on each leaf being instantiated.

The scripts `audit/generate_series_scalar_corner_data.py` and `audit/verify_series_scalar_corner_data.py` produced and independently checked `certificates/global_inequality_I_proof/series_scalar_corner_data.tsv`, a 41,229-row exact-rational table for the `mid100` (32,576 leaves) and `a005` (8,653 leaves) direct-I regions. Each row stores exact rational box endpoints, the four outward-rounded corner constants on a `10^-18` grid, and the scaled integer numerator of a strictly positive rational margin. `audit/generate_lean_series_leaf_defs.py` emits small chunks of concrete `SeriesScalarPositivityLeaf` proof candidates from this table; generated declarations have not yet been compiled, and the full cover proof still needs those certificates paired with the archived tree.

The exact-data generator and independent verifier pass for all 41,229 rows, the two direct-I archive audits pass, symbolic algebra checks pass, and the source-hygiene scan covers 29 Lean files with no `sorry`/`admit`/custom `axiom` tokens. These are not Lean elaboration checks. The full direct-I leaf table has not yet been replayed in the Lean kernel, the rescaled `I/b^4` regions remain disconnected, and the full exterior-square and Lorentzian/Gauss geometric bridges are still outstanding. No `lake build` success is claimed.


## v12 continuation — exact direct-I corner-margin replay

`lean4/CurvatureFormalization/DirectIScalarMarginAudit.lean` is generated from
`certificates/global_inequality_I_proof/series_scalar_corner_data.tsv`. It contains
81 `native_decide` chunk checks for all 41,229 direct-I rows, verifies each
integer-scaled corner-margin identity, and states exact list equalities pairing
the row boxes with the leaf boxes of `auxiliaryIMid100Cover` and
`auxiliaryIA005Cover`. The generator is `audit/generate_lean_direct_i_margin_audit.py`.

This closes exact arithmetic on the serialized margins and proves the ordered
row-to-leaf mapping, if the Lean module compiles. It is not an end-to-end scalar
certificate: the per-leaf comparisons against the actual reciprocal-series
enclosures still need to be replayed in Lean, and the geometric embedding/Gauss
bridge remains separate. Lean compilation could not be run in the authoring
environment; therefore these are generated Lean proof terms awaiting a real
`lake build`, not reported as kernel-verified results.

## v13 continuation — direct-I endpoint replay (22 October 2026)

`lean4/CurvatureFormalization/DirectIScalarEndpointAudit.lean` now defines the exact rational Euler–Maclaurin endpoint expressions used to construct the scalar leaves and proves cast bridges into the real-valued series-enclosure API. `DirectIScalarEndpointReplay.lean` checks the stored rational endpoint comparisons with chunked `native_decide` declarations, converts each row with a positive rational margin into a `SeriesScalarPositivityLeaf`, and composes this with the archived bisection coverage.

The resulting source-level region theorems are `directIScalar_positive_on_mid100` for `[1/10,100]²` and `directIScalar_positive_on_a005` for `[1/20,1/10] × [1/10,100]`. The generation command is `python audit/generate_lean_direct_i_endpoint_replay.py` from the package root. The underlying exact-rational data verifier passes all 41,229 stored rows and checks that the outward-rounded D/P/F/G constants and positive margins match the certificate formulas.

**Verification limitation:** these Lean source files have not been compiled in the authoring environment because `lean` and `lake` are unavailable there. The environment's Python verifier establishes the rational data checks, not Lean elaboration. Therefore the two new region theorems are candidate formal proofs pending `lake build`, not claimed kernel-verified results. The other scalar regions (`a` small near zero, `b` small, and large-tail regions), the full exterior-square quadratic regrouping, and the concrete Lorentzian embedding/Gauss bridge remain open. The Beta-curvature bound remains the explicit conjectural hypothesis of the main theorem.

## v18 continuation (23 October 2026)

The v18 increment adds the all-ordered-index exterior-square contraction, graph coordinate-frame paths and third mixed variations, a vector-level Gauss--Weingarten-to-coordinate-Gauss derivation, a sign-corrected concrete graph second-form bridge, and a cancellation-free `I/b^4` identity with per-leaf small-`b` soundness rules. `proofs/v18_end_to_end_formalization_status.md` and `LEAN_CONTINUATION_REPORT_v18.md` distinguish the algebraic identities and independent audits from the per-leaf analytic bounds and graph coefficient construction that remain open. Exact-rational regressions pass; the Lean sources have not been kernel-checked because no Lean/Lake executable is available in this runtime.


## v19 continuation — concrete first-frame Gauss–Weingarten coefficients

The current continuation imports `DirichletGraphFrameDecompositionV18.lean` into the end-to-end Lean root. It reconstructs any Lorentzian ambient vector in the explicit Dirichlet graph tangent frame plus timelike normal using solved coordinate coefficients. Applying that identity to the mixed second variation gives the concrete first-frame Gauss–Weingarten decomposition, and the normal coefficient is proved to be the negative of the explicit second-form entry under the `chi''` identity. The full ordered-index exterior-square contraction and coordinate/vector-level Gauss chain remain source-level Lean candidates. The graph coefficient/normal derivatives, uninstantiated analytic scalar leaf bounds, residual tail-region theorems, and actual Lean kernel build are still outstanding; exact-rational Python regressions are not a substitute for `lake build`.
