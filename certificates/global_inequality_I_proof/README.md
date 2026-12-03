# Reproducibility bundle: global positivity of I(a,b)

This folder contains the proof note and all scripts/data used for the mixed analytic and exact-rational interval proof of

`I(a,b) = (f(a+b)-f(a)-f(b))^2 - phi(a)*f(b)*(phi(a+b)-phi(b)) > 0`,

where `f=1/trigamma` and `phi=f'`.

## Main document

- `proof.md`: complete regime-by-regime proof, including analytic tail estimates and certificate descriptions.

## Reproduction

The scripts use Python 3, SymPy, and exact `fractions.Fraction` arithmetic. The archived producer scripts preserve the paths and file layout used during the original generation run. For portable reproducibility, use the independent verifiers in the supplement root (`audit_scripts/`), which resolve the included leaf files relative to the extracted supplement directory.

The main certificate components are:

- Small-small Taylor/Bernstein/Cauchy certificate: `scripts/certify_ineq1_small_square_01_fixed.py`.
- Compact square: `scripts/certify_ineq1_mid100.py` and the saved `leaves/ineq1_mid100_leaves.txt`.
- Small-first-coordinate strips: `scripts/certify_ineq1_small_a_strip.py` and its three saved leaf files.
- The narrow strip `a in [0.05,0.1], b in [0.1,100]`: `scripts/certify_ineq1_mid_strips_done.py` and `leaves/ineq1_a005_01_b01_100_leaves.txt`. The recursive generator only writes accepted leaves after the exact rational lower-bound test is positive on every terminal box.
- Small-second-coordinate strips: `scripts/certify_I_over_b4_corrected.py`, `scripts/certify_I_over_b4_corrected_pairing_unlimited.py` and saved leaves.
- Global concavity `phi''<0`: `scripts/certify_phi_concavity.py`, `scripts/verify_phi_concavity_certificate.py`, `scripts/certify_phi_concavity_tails.py`, plus the saved leaf cover.
- Large-first-coordinate/moderate-second-coordinate strip: `scripts/certify_J_large_a.py`, `scripts/verify_J_large_a_leaves.py`, plus its saved cover.
- Large-second-coordinate analytic estimates: `scripts/certify_ineq1_large_b_analytic.py`.

The checker runs can take several minutes on exact rational arithmetic, especially the narrow middle strip. Acceptance uses rational comparisons; floating-point decimals are diagnostics only.

## Scope

This package proves the auxiliary inequality `I(a,b)>0` under the stated classical reciprocal-trigamma convexity fact and Euler–Maclaurin remainder theorem. See the main conditional preprint and `proofs/proof_second_tail_transfer.md` for how it enters the all-dimensional theorem. No complete proof-assistant formalization is claimed.
