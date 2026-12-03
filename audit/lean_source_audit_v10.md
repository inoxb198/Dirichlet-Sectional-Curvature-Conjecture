# Source audit — v10

Date: 22 October 2026

## Static checks

- `python lean4/scripts/check_lean_hygiene.py`: passed over 24 `.lean` source files. No text tokens `sorry`, `admit`, or custom `axiom` found by the script.
- `bash -n lean4/scripts/build.sh lean4/scripts/install_lean_or_source.sh`: passed.
- The existing SymPy scripts for boundary algebra, Schur algebra, series telescoping identities, and derivative-formula algebra passed.
- `pdflatex` completed the formalization addendum (7 pages) and combined preprint (31 pages); final pages were rendered and visually inspected.
- ZIP integrity is checked separately after packaging.

## Explicit verification limit

The static hygiene scan is not a Lean parser. SymPy identity checks are not Lean proof checking. The current environment has neither `lean` nor `lake`, and `github.com` cannot be resolved from this runtime. Therefore no `lake build` or kernel-verification result is available for v10. The latest files `BetaCurvature/SeriesModel.lean`, `CurvatureFormalization/SeriesCertificateBridge.lean`, and `CurvatureFormalization/SeriesCertifiedLeaves.lean` are uncompiled proof-source candidates and must be elaborated in the pinned Lean 4.19.0 / Mathlib v4.19.0 project before being treated as accepted formalizations.

## Mathematical limit

The new series-derived leaf theorem proves positivity when a rational leaf certificate supplies exact comparisons to the finite-sum/telescoping endpoint bounds. No archived large leaf family is yet populated with this structure. The sharper Euler–Maclaurin remainder proof, complete full exterior-square quadratic identity, concrete smooth embedding/Gauss connection, and end-to-end curvature theorem remain outstanding.
