# Compact `phi'' < 0` replay module status (v14)

The candidate theorem is `CurvatureFormalization.phiSecondSeriesModel_neg_on_compact`, in `PhiSecondConcavityReplay.lean`. It claims strict negativity of the reciprocal-power model's `phi''` on `[1/20,10]` from the exact archived 17,207-leaf interval cover.

The proof components are:

- signed-tail lower/upper enclosures for `S₂`, `S₃`, `S₄`, and `S₅`;
- a pointwise theorem bounding the `phi''` numerator by its endpoint corner expression;
- 17,207 rational rows with ceiling-rounded negative W margins, rechecked by a separate exact-Fraction verifier;
- chunked `native_decide` checks of row validity;
- an exact row-list to `phiConcavityCompactCover` leaf-list equality;
- induction over the archived interval tree and the per-leaf scalar theorem.

Independent audit commands (from package root):

```bash
python audit/verify_fifth_em_identities.py
python audit/verify_phi_second_corner_data.py
python lean4/scripts/check_lean_hygiene.py
```

**Important:** this file records intended proof composition. The authoring runtime has no Lean executable, so none of the declarations has yet been compiler-checked. A successful `lake build CurvatureFormalization.PhiSecondConcavityReplay` is required before treating the result as kernel-verified.
