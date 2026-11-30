# Direct-I endpoint replay module status

This increment contains a generated replay of 41,229 exact-rational corner records. The Lean source defines rational endpoint formulas, proves casts into the real series-model enclosure interface, checks each row's geometry and four outward-rounding inequalities, turns accepted rows into `SeriesScalarPositivityLeaf` certificates, and composes these with two archived subdivision trees.

Source-level theorem declarations are `directIScalar_positive_on_mid100` on `[1/10,100]^2` and `directIScalar_positive_on_a005` on `[1/20,1/10] × [1/10,100]`.

The independent Python data verifier passed for all rows. **The Lean sources have not been compiled.** Run `lake build CurvatureFormalization.DirectIScalarEndpointReplay` with Lean 4.19.0 and Mathlib v4.19.0, and fix any elaboration/runtime errors before treating those declarations as kernel-checked.

Even if these two declarations compile, the global scalar proof still needs the very-small-`a`, small-`b`, and unbounded-tail regions, as well as the full geometric bridge. The main theorem remains conditional on the Beta curvature bound.
