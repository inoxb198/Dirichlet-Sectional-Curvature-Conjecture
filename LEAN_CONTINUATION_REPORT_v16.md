# Lean and proof-chain continuation report — v16 (23 October 2026)

## Work completed in this continuation

### 1. Full exterior-square identity, proved at manuscript level

`proofs/v16_exterior_square_and_lorentzian_chain.md` expands the second compound of
\(C=D-pp^T/A\), exhibits exact cancellation of the rank-one-square terms, and
proves

\[
 x^T(2A I_{\wedge^2}-\wedge^2 C)x
 =\sum_{i<j}(2A-d_id_j)x_{ij}^2
 +\frac1A\sum_i d_i\left(\sum_{j\ne i}p_jx_{ij}\right)^2.
\]

The derivation accounts for all four Kronecker-delta cross terms; the mixed
terms are exactly what turn the upper/lower coordinate sums into a single
square. It then proves the separated-coordinate Schur reduction, including the
zero-\(x_{12}\) support case required to conclude positive definiteness, and
instantiates the tail-sum upper bounds to the manuscript's aggregate corner
expression.

### 2. Abstract Schur support theorem added to Lean source

`CurvatureFormalization.ExteriorSquareSchur.exterior_pair_schur_form_positive_of_support`
handles all support cases for the separated Schur form:

- nonzero distinguished coordinate: use the strictly positive Schur gap;
- zero distinguished coordinate but nonzero coordinate in either nuisance block:
  a strictly positive diagonal mass gives positivity;
- no support in those coordinates but positive remainder: the remainder gives
  strict positivity.

This closes a real logical case split left implicit by the earlier theorem
`exterior_pair_schur_form_positive_of_aggregate_corner_gap`, whose conclusion
was restricted to `x ≠ 0`. Two composition theorems were also added:
`exterior_pair_schur_form_positive_of_aggregate_corner_gap_support` carries the
corner certificate through to all support cases, and
`exterior_pair_schur_form_positive_of_superadditive_corner_gap_support` also
composes the finite-superadditivity and tail-sum bounds. These are **source-level
Lean proof candidates** only: no Lean elaborator/kernel run was possible here.

### 3. Lorentzian embedding, second fundamental form, and Gauss chain

The supplemental proof defines a primitive \(\chi'(x)=1/\sqrt{f(x)}\), derives
the Fisher metric as the induced Minkowski metric, computes the graph normal and
Hessian, identifies the second fundamental form, proves the rank-one Gram
inverse and the diagonal similarity to \(C=D-pp^T/A\), and obtains the Gauss
criterion \(\inf_\Pi K(\Pi)=-\mu_1\mu_2/(4A)\). This is now given as a
line-by-line mathematical derivation. It is **not** yet represented as a smooth
hypersurface/Gauss proof in Lean; the existing Lean files continue to verify
entrywise algebraic interfaces.

### 4. New independent exact-rational regression checks

`audit/verify_exterior_square_identity.py` passed:

- 1,000 exact-rational four-index rank-one compound-entry cases;
- 120 exact-rational finite-dimensional checks of the full quadratic identity
  for dimensions 2 through 7;
- 250 exact-rational equality checks at the sharp Schur minimizer.

These are regression diagnostics, not universal proofs and not Lean kernel
checks. The universal mathematical derivation is in the supplemental proof.

### 5. Certificate audits rerun

The following independent checks passed during this continuation:

- direct-I interval boxes (8,653- and 32,576-leaf regions);
- small-first-parameter scalar regions (10,533, 33, and 1 leaves);
- small-second-parameter \(I/b^4\) regions (11 and 18 leaves);
- compact \(\phi''<0\) enclosure (17,207 leaves);
- large-first-parameter \(J\)-tail (77 intervals);
- increment and \(\phi<h\) scalar certificates;
- small-square degree-50 Taylor/Bernstein certificate;
- near-zero and large-argument \(\phi''\) tail checks;
- large-\(b\) analytic Bernstein bounds;
- the Beta curvature certificate (`ALL CERTIFICATES PASSED`);
- algebraic identity audits, derivative-formula identities, and the Lean source
  hygiene scan (no textual `sorry`, `admit`, or custom `axiom` declarations).

All arithmetic acceptance decisions in these certificate scripts are exact
rational or outward-rounded integer comparisons, as documented in the source
archive. The decimal margins are only diagnostic displays.

## Verification boundary — unchanged and explicit

- Neither `lean` nor `lake` is installed in the current runtime. **No `lake
  build` result is claimed.**
- The newly added Lean theorem must be elaborated by Lean 4.19.0 + Mathlib
  v4.19.0 before it is described as compiler/kernel-verified.
- The full finite-index exterior-square contraction identity has not yet been
  implemented as a kernel-checked Lean theorem.
- The smooth embedding, its second fundamental form, and the Gauss equation
  remain a mathematical proof layer, not an end-to-end Lean development.
- The global scalar proof exists as an analytic/exact-rational certificate
  argument, but all archived leaf enclosures and the special-function
  identification have not been connected to every scalar theorem in Lean.

Accordingly, the combined mathematical proof package supports the
all-dimensional result through its analytic arguments and exact-rational
certificates, including the companion Beta certificate. The stronger statement
that the entire theorem has been verified by Lean's kernel is **not** made. In
particular, the additional v16 composition theorem statements remain uncompiled
and must be checked against Lean 4.19.0 + Mathlib v4.19.0 in a Lean-enabled
environment.

## Reproducibility commands

From the package root:

```bash
python audit/verify_exterior_square_identity.py
python audit/verify_new_lean_identities.py
python audit/verify_boundary_identities.py
python audit/verify_series_derivative_formulas.py
python audit/verify_new_series_identities.py
python audit/verify_fifth_em_identities.py
python audit/verify_phi_second_corner_data.py
python lean4/scripts/check_lean_hygiene.py
python audit/beta_certificate.py
```

The scalar box verifiers and Bernstein checks are under
`certificates/audit_scripts/` and `certificates/scalar_certificates/`; their
current status is recorded in `audit/v16_check_log.txt`.
