# Fisher-Rao Sectional Curvature of Dirichlet and Beta Manifolds

Unconditional proof and Lean 4 formalization of the sharp all-dimensional lower bound

    -1/2 < K_{D_n}(alpha; v, w) < 0

for every dimension n >= 2, concentration vector alpha in (0, infinity)^n, and two-dimensional tangent plane span(v, w).

## Repository Layout

- paper/dirichlet_fisher_rao_curvature_journal.pdf - Final compiled journal manuscript (27 pages).
- paper/dirichlet_fisher_rao_curvature_journal.tex - Self-contained LaTeX source (LuaLaTeX / TeX Live).
- lean4/ - Verified Lean 4.19.0 / Mathlib v4.19.0 formalization (unchanged from the Dec 4 passing CI build).
- .github/workflows/ - Automated GitHub Actions verification workflow.
- SHA256SUMS.txt - SHA-256 integrity manifest for all repository files.

## Reproducibility

### Verify File Integrity (SHA-256)
On Linux / macOS:
```bash
sha256sum -c SHA256SUMS.txt
```

### Build and Audit the Lean 4 Proof
```bash
cd lean4
lake update
lake exe cache get
lake build BetaCurvature CurvatureFormalization CurvatureFormalizationEndToEnd ArchiveCertificateData
python3 scripts/check_lean_hygiene.py
```

### Inspect Axiom Footprint
```bash
cd lean4
lake env lean --stdin << 'EOF'
import CurvatureFormalization.DirichletCurvatureUnconditionalV29
#print axioms CurvatureFormalization.beta_sectional_curvature_gt_neg_half
#print axioms CurvatureFormalization.dirichlet_sectional_curvature_gt_neg_half
EOF
```
