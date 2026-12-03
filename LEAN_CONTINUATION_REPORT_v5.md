# Lean continuation report v5 — 22 October 2026

## Work completed in this increment

`BetaCurvature/TrigammaTailBounds.lean` adds a rigorously stated series-model precision layer built from exact telescoping rather than sampled numerics.

For `S₂(x)=Σ_{k≥0}(x+k)⁻²`, the source now contains the exact term identity

`z⁻² = z⁻¹ - (z+1)⁻¹ + (z²(z+1))⁻¹`,

and proves `S₂(x)>1/x` by summing a finite initial segment, retaining the positive remainder at zero, and choosing a cutoff so the telescoping endpoint is smaller than that remainder. It derives `1/S₂(x)<x`. The first-term plus tail estimates give `S₂(x)≤1/x²+1/x` and `S₃(x)≤1/x³+1/x²`, whence `x²/(x+1)≤1/S₂(x)`. Finally, for all positive `x,ε`, the existence of a finite cutoff with tail below `ε` yields

`P_N(x)≤S₂(x)≤P_N(x)+ε`, and `1/(P_N(x)+ε)≤1/S₂(x)≤1/P_N(x)`.

This is useful for a certificate-producing evaluator: it establishes that an explicit finite head can approximate the defined reciprocal-square series to any chosen absolute error. It does not prove the sharper Euler–Maclaurin enclosures or any two-variable positivity result.

## Status of the three requested layers

### 1. Schur/exterior-square layer

The source has a weighted finite-sum Schur inequality, concrete two-block minimization, bounds for the aggregate denominator sums, and the exact identity to the manuscript's scalar corner expression. The compound-matrix entries of `2AI - ∧²C` are expanded exactly.

Still not closed: the equality of the full matrix quadratic form (summed over all pair coordinates) with the separated-coordinate sum-of-squares expression in the manuscript. Without that identity, the Schur argument is not yet proved to apply to the full concrete matrix.

### 2. Reciprocal-trigamma / interval certificate layer

The source proves convergence of the reciprocal-square and reciprocal-cube series, finite/infinite tail bounds, interval enclosure, and now arbitrary-error partial-sum bounds for the series model. The exact Beta boundary rational identities and generic proof-carrying leaf/cover structures are also present.

Still not closed: define and prove derivative identities for the series, connect `φ` and `r` to derivatives of the reciprocal series, prove the global auxiliary inequality `I(a,b)>0`, prove the scalar conditions `Tᵢ₀≤A₀` and `A₀Yᵢ≤E²` from the special-function estimates, and instantiate the archive's actual boxes with endpoint enclosures derived in Lean. The generic certificate structures contain soundness propositions; they are not themselves proof of the archived leaves.

### 3. Lorentzian/Gauss/spectral layer

The source proves algebraic Gram positivity, exact Gram inverse identities, shape-operator entry formulas and a similarity identity, compound-matrix entry identities, and an abstract principal-frame Gauss quotient estimate from a sorted nonnegative spectrum.

Still not closed: define a concrete smooth embedding and prove its derivative, verify the induced metric and second fundamental form from the differential, formalize the Gauss equation for the actual Dirichlet family, and identify the concrete matrix eigenvalues with the abstract ordered-spectrum data. These are core geometry theorems, not mere missing wrapper code.

## Checks actually run

- `python lean4/scripts/check_lean_hygiene.py`: passed a text scan of 19 Lean files with no `sorry`, `admit`, or custom `axiom` tokens.
- `python audit/verify_new_lean_identities.py`: five scalar symbolic identities passed.
- `python audit/verify_boundary_identities.py`: four boundary identities normalized to zero.
- Documentation and source tree packaging checks are rerun for this v5 archive.

These checks are not Lean parser/elaboration or kernel checks. There is no Lean executable in the authoring runtime and outbound DNS to GitHub/release hosts has failed, so no `lake build` result can be reported. The new lemmas have not been compiler-verified here.

## Honest bottom line

This increment closes useful elementary series bounds and arbitrary precision enclosures for the specified series model. It does not finish the entire formalization requested: the full exterior-square contraction, actual scalar certificate replay, differentiated special-function chain, and concrete differential geometry are substantive missing results. No end-to-end Lean theorem for all-dimensional Dirichlet curvature is claimed.
