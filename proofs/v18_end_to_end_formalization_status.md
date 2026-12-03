# v18 formalization continuation: contraction, smooth graph derivatives, Gauss, and scalar certificates

**Verification boundary.** The Lean executable and Lake are not installed in the authoring runtime, and there is no usable network route to fetch the pinned Lean 4.19.0 toolchain. All new `.lean` proofs below are source-level proof candidates and have **not** been elaborated by Lean's kernel here. The Python checks cited below independently test exact rational/algebraic identities, not the Lean source. This status note distinguishes closed algebraic reductions from still-uninstantiated analytic/geometric hypotheses.

## 1. Full finite-index exterior-square contraction

For `Cᵢⱼ = dᵢ δᵢⱼ - pᵢpⱼ/A`, the second compound entry is

\[
(\wedge^2C)_{ij,kl}=C_{ik}C_{jl}-C_{il}C_{jk}.
\]

The `p_i p_j p_k p_l/A^2` terms cancel in each 2-by-2 minor. `RankOneGeometry.lean` proves the resulting exact entry formula for the gap `H=2A I_{\wedge^2}-\wedge^2 C`. `FiniteExteriorSquare.lean` now writes the contraction over **all ordered indices** using `sᵢⱼ=xᵢⱼ-xⱼᵢ` and states

\[
\sum_{i,j,k,l}s_{ij}H_{ij,kl}s_{kl}
=2\sum_{i,j}(2A-d_id_j)s_{ij}^{2}
 +\frac4A\sum_i d_i\Bigl(\sum_j p_js_{ij}\Bigr)^2.
\]

The factor 4 versus the customary `i<j` convention is accounted for explicitly: the left side uses both orientations of each pair in both the input and output indices. The rank-one correction is separately isolated in `exterior_gap_full_rank_one_contraction_identity`; its four Kronecker-delta terms contract to the row-square term, including all cross terms.

Independent exact-rational audits passed: 1,000 compound-entry cases, 120 finite exterior-square quadratic-form cases, 40 full ordered-index contraction cases, and 250 sharp Schur equality cases. These are valuable regressions, but the Lean theorem source itself is still awaiting `lake build`.

## 2. Concrete graph derivatives through third order

`LorentzianEmbeddingDerivatives.lean` contains the graph map

\[
X(\alpha)=(\chi(\alpha_i))_{i\in\iota}\oplus\chi(S),\qquad S=\sum_i\alpha_i,
\]

and derives the first variation along straight coordinate paths, the mixed second variation, the pullback Lorentzian metric identity, the timelike normal, and the second-form normal-pairing identity under explicit derivative assumptions on `chi`.

The added `SmoothDirichletThirdVariationV18.lean` continues this calculus chain: it defines the actual coordinate frame path, proves its path derivative is the mixed second variation, defines the third mixed variation, proves path-derivative formulas for its spatial and aggregate components, and proves symmetry under swaps of variation directions. The derivative hypotheses are explicit `HasDerivAt` assumptions, not axioms.

### Important sign convention correction

For a timelike unit normal `N`, `⟨N,N⟩=-1`. Hence, if

\[
\partial_i E_j=\sum_k\Gamma_{ij}^k E_k+B_{ij}N,
\]

then `Bᵢⱼ = -⟨∂ᵢEⱼ,N⟩`, not `+⟨∂ᵢEⱼ,N⟩`. The already-formalized `dirichletGraphSecondForm` is the Minkowski normal pairing itself. Accordingly, the graph bridge now requires the coefficient stored in `GaussWeingartenVectorData.secondForm` to equal `-dirichletGraphSecondForm`. Since the Gauss equation contains products of two second-form coefficients, replacing both factors by their negatives preserves the final curvature identity. This avoids an otherwise inconsistent sign identification.

`GaussWeingartenVectorDerivationV18.lean` derives the scalar second-derivative pairing from **vector-valued** Gauss--Weingarten decompositions by bilinearity; it then derives the coordinate Gauss equation from equality of actual ambient mixed derivatives. The vector equation is no longer hidden solely as an equality of four-index scalar arrays.

### Still required to make the graph-to-Gauss chain unconditional

The package does not yet construct a value of `GaussWeingartenVectorData` directly from `X`. In particular it still needs a checked proof of (a) the tangent coefficient formula using the inverse Gram matrix, (b) the normal coefficient with the timelike sign above, (c) derivatives of these coefficients and of the normal, and (d) the resulting second-frame-derivative decomposition from the explicit third-variation identities. The new bridge consumes these data once constructed; it does not pretend those construction fields are already discharged.

## 3. Scalar certificates and their Lean connections

### Already connected in source

- `DirectIScalarEndpointReplay.lean` reconstructs the compact direct-`I` endpoint proof for both central regions and composes it with the archived cover trees: `[1/10,100]^2` (32,576 leaves) and `[1/20,1/10] × [1/10,100]` (8,653 leaves), 41,229 rows in total.
- `ScaledRegionalScalarCertificatesV17.lean` proves the exact cancellation-free identity

\[
\frac{I(a,b)}{a^2}=\left(\frac{f(a+b)-f(a)-f(b)}a\right)^2-
\frac{\phi(a)}a f(b)\frac{\phi(a+b)-\phi(b)}a,
\]

and gives a sound leaf theorem plus recursive coverage composition for the three archived small-`a` trees.
- `SmallB4ScalarCertificatesV18.lean` proves an exact cancellation-free identity for `I(a,b)/b⁴` and gives a per-leaf soundness theorem. If the lower bounds for the positive factors and the lower bound on the signed correction are all valid on a leaf, the stated positive rational margin implies the analytic `I/b⁴` expression is positive.
- `ScalarRegionAssemblyV18.lean` combines the two direct regions, the per-leaf small-`a`/small-`b` schemas, the small square and the analytic tails into a single positive-quadrant assembly theorem.

Independent exact-rational tests passed for the `I/b⁴` identity (500 cases) and coordinate Gauss algebra (250 cases), in addition to the exterior-square regressions and the earlier symbolic boundary/series identity tests.

### Remaining analytic endpoints, not silently assumed proved

The recursive coverage tree is **not** the same as analytic enclosure soundness. The small-`a` family still needs all 10,533 + 33 + 1 leaf interval fields instantiated. The two small-`b` families still need their 11 + 18 leaves' component bounds proved. The margin-only archive tree establishes positivity of stored rational margins, not that those margins bound `I/b⁴`. The global assembly also still takes as explicit theorem inputs the small-square region and the large-`a` moderate-`b`, large-`a` small-`b`, and large-`b` analytic tails. No values for those fields are fabricated by this continuation.

The `verify_series_scalar_corner_data.py` audit exceeded the 180-second limit in a combined command, but its standalone run completed and passed all 41,229 direct-I rows, including both source hashes, row counts, directed `10^-18` endpoint rounding, and strict integer-scaled margins. The separate `verify_phi_second_corner_data.py` audit also passed all 17,207 rows and its source SHA-256 check. The combined-command timeout is not treated as a mathematical failure.

## Final status

This increment closes more of the *algebraic and proof-composition layer* and corrects the timelike-normal sign convention. It does **not** yet yield an unconditional kernel-checked theorem connecting every archived scalar leaf to the concrete graph's sectional-curvature bound. Those last links depend on uninstantiated analytic endpoint fields and the explicit graph's coefficient/normal-derivative decomposition. No Lean compilation or kernel-verification claim is made.
