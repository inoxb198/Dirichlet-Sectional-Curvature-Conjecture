# Lean source audit — continuation, 22 October 2026

## Added formal source

- `lean4/CurvatureFormalization/SchurScalar.lean`: proves the scalar weighted Schur lower bound
  `d*u^2/(A+d*q) ≤ m + d/A*(u+p)^2` from `A,d,q > 0` and `p^2 ≤ q*m`, by an exact nonnegative sum-of-squares identity. Also proves an explicit equality case, documenting sharpness. The weighted finite-sum Cauchy–Schwarz bridge is now formalized by `weighted_sum_cauchy_schwarz` and used in `finite_sum_schur_lower_bound`; instantiating this generic theorem in the actual exterior-square geometric formulas remains open.
- `lean4/BetaCurvature/IncrementLemmas.lean`: proves the additive-increment splitting identity and derives the three-coordinate lower bound from explicit right-monotonicity, strict left-monotonicity, and two-coordinate lower-bound assumptions. These analytic hypotheses are not yet proved for reciprocal-trigamma functions.
- `lean4/CurvatureFormalization/SplitCover.lean`: defines a recursively split rational-box tree, proves parent-to-child coverage at x/y splits, and proves that valid pointwise leaf predicates transfer to the root. The package's actual certificate leaves have not yet been converted into a Lean tree and their interval enclosures are not checked by this generic module.
- Added exact Schur denominator simplification and monotonicity-based normalized term comparison in `lean4/CurvatureFormalization/TailTransfer.lean`; added `beta_assumption_transfers_actual_boundary_to_interior_of_monotone_tails` in `Boundary.lean`, which derives the two normalized term-comparison inequalities from simplified term formula equalities, nonnegative coefficients, and `du ≤ ds`.
- Updated `lean4/CurvatureFormalization.lean` to import the new modules so `lake build` will include them.
- Updated the formalization map and combined preprint addendum accordingly.

## Checks run in this environment

- `python lean4/scripts/check_lean_hygiene.py`: passed over 15 Lean source files; no live-source `sorry`, `admit`, or `axiom` tokens found. This is only a source scan, not a parser/elaborator proof.
- `python audit/verify_new_lean_identities.py`: SymPy confirms the Schur sum-of-squares identity, the equality/sharpness identity, and the increment-split identity simplify exactly to zero. This is independent symbolic algebra, not Lean kernel checking.
- `python audit/verify_boundary_identities.py`: retained from the prior iteration for the Beta-boundary rational identities.
- `pdflatex` compiled the updated addendum twice and the combined preprint twice. The updated addendum rendered to four pages and was visually inspected; the combined PDF rendered to 28 pages.

## Lean compilation status — unresolved

The authoring container has no `lean`, `lake`, or `elan` executable and cannot resolve `releases.lean-lang.org` / `github.com` from this runtime. Therefore no Lean parser, elaborator, or kernel build has been run on the new files. **Do not describe this iteration as compilation-verified.** The user's separate Windows environment has Lean 4.19.0 installed, but their Windows Git clone of Mathlib failed with `fatal: invalid hash`; that separate environment has not been used to compile these additions.

## Remaining gaps

1. Compile the whole project under Lean 4.19.0 / Mathlib v4.19.0 and repair any elaboration errors.
2. Derive the simplified `T_i` formulas from the manuscript definitions using denominator positivity and instantiate the finite-sum Schur bound with the actual exterior-square coefficients.
3. Translate archived rational certificate leaves into `SplitCover` trees and have Lean check each leaf's enclosure and positive margin.
4. Define reciprocal-trigamma-derived functions in Lean and prove the requisite derivative, monotonicity, and global inequalities.
5. Formalize the Lorentzian embedding, second fundamental form, Gauss equation, and exterior-square spectral reduction for the concrete Dirichlet Fisher–Rao metric.
6. Compose the resulting results into the conditional all-dimensional theorem with no unproved mathematical inputs beyond the stated Beta curvature hypothesis.
