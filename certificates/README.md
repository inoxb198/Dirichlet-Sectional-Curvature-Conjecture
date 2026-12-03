# Conditional Dirichlet curvature preprint — reproducible supplement

This archive accompanies `preprint/dirichlet_beta_conditional_preprint.pdf` and its editable LaTeX source. The theorem proved in the manuscript is conditional: **assuming** the two-parameter Beta Fisher–Rao curvature bound `K_Beta(a,b) > -1/2` for all positive parameters, every sectional curvature of every-dimensional Dirichlet Fisher–Rao manifold is greater than `-1/2`. The Beta proof is deliberately not included; it will be supplied independently.

## Contents

- `preprint/`: compiled PDF and editable LaTeX source.
- `global_inequality_I_proof/`: full regime-by-regime proof note, original certificate generators, saved leaves, and generation logs for the auxiliary inequality `I(a,b)>0`.
- `audit_scripts/`: independently implemented exact-rational verifiers for the direct-I, small-a, small-b, compact `phi''`, and large-a `J` certificates. These portable verifiers use paths relative to this archive's root.
- `audit_reports/`: independent audit report and machine-readable diagnostic log.
- `scalar_certificates/`: exact-rational generators and terminal-box files for `Delta(x,y) > (2/5) phi(x) phi(y)` and `phi(x) < (12/5) h(x)`, an independent checker for those files, and analytic-tail certificate scripts.
- `proofs/proof_second_tail_transfer.md`: complete derivation of the second Schur-complement tail-transfer inequality, updated to reflect the completed independent audit of `I>0`.

## Reproduce the independent checks

Run these from this directory (Python 3 and SymPy required):

```bash
python audit_scripts/audit_I_direct_boxes.py
python audit_scripts/audit_I_small_a_boxes.py
python audit_scripts/audit_I_b4_boxes.py
python audit_scripts/audit_phi_concavity.py
python audit_scripts/audit_J_large_a.py
python scalar_certificates/audit_new_scalar_certificates.py
python scalar_certificates/certify_ineq1_small_square_01_fixed.py
python scalar_certificates/certify_phi_concavity_tails.py
python scalar_certificates/certify_ineq1_large_b_analytic.py
```

For convenience, `python verify_all.py` runs the listed checks sequentially. Several exact-rational verifiers can take multiple minutes on a CPU. The independent leaf verifiers recompute exact-rational positivity bounds and check coverage; `audit_new_scalar_certificates.py` independently checks the two newer scalar-certificate leaf files. Most displayed decimal margins are diagnostics only; acceptance/rejection uses exact comparisons or outward-rounded integer fixed-point arithmetic as stated in the preprint. Generator scripts for the older `I` proof are preserved with their original paths for provenance; the portable independent verifiers above are the recommended audit entry points.

## Mathematical status and scope

The proof chain is unconditional for the two scalar transfer inequalities, using the stated classical reciprocal-trigamma facts and Euler–Maclaurin remainder theorem, but the all-dimensional curvature theorem in the manuscript is conditional on the Beta curvature hypothesis. The archive is a reproducible mixed analytic/computer-assisted proof, not a Lean/Coq/kernel-checked formalization. The separate Beta curvature conjecture is neither proved nor audited here.
