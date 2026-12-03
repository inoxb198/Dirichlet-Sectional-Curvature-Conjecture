# Certificate audit report

Date: 2026-10-21. These are results of individual reruns in the package-preparation environment (Python 3.13.5). Displayed decimal margins are diagnostics; the scripts' acceptance decisions use exact rational arithmetic / stated outward-rounded fixed-point arithmetic.

| Script | Result | Reported extent / margin |
|---|---|---|
| `audit_scripts/audit_I_direct_boxes.py` | PASS | 8,653 leaves (depth 26), minimum diagnostic `9.33022133807653e-10`; 32,576 leaves (depth 35), minimum diagnostic `3.85173968472637e-9` |
| `audit_scripts/audit_I_small_a_boxes.py` | PASS | 10,533 + 33 + 1 boxes; minimum diagnostic `1.13132564904e-7` |
| `audit_scripts/audit_I_b4_boxes.py` | PASS | 11 + 18 boxes; minimum diagnostics `7.184836848e-3` and `1.24358693315e-3` |
| `audit_scripts/audit_phi_concavity.py` | PASS | 17,207 intervals, depth 21; all exact upper bounds negative; closest-to-zero diagnostic `-3.1689854132766e-12` |
| `audit_scripts/audit_J_large_a.py` | PASS | 77 intervals, depth 17; minimum lower-bound diagnostic `1.79952625445e-6` |
| `scalar_certificates/audit_new_scalar_certificates.py` | PASS | Increment bound: 3,832 boxes; `φ < (12/5)h`: 70 intervals |
| `scalar_certificates/certify_ineq1_small_square_01_fixed.py` | PASS | Degree-50 Taylor/Bernstein certificate; certified lower bound for `H` is `10.8933265070`, above required `7.9` |
| `scalar_certificates/certify_phi_concavity_tails.py` | PASS | Small-tail and large-tail concavity bounds; degree-34 Bernstein maximum `-1/48` |
| `scalar_certificates/certify_ineq1_large_b_analytic.py` | PASS | All stated rational Bernstein coefficients strictly positive |

The monolithic `python verify_all.py` invocation exceeded the execution time limit after its first script passed and its second script began. All nine scripts listed by that wrapper were subsequently run individually and passed. The individual reports above, not that timed-out wrapper invocation, are the basis for this status summary.

The companion Beta-bound checker was independently rerun and printed `ALL CERTIFICATES PASSED in 3.877s`. It reported the exact-rational compact/mixed/limit margins and the large-large margin `32147/2304000 / m^2` for `m ≥ 10`; its full output is in `beta_certificate_rerun.log`.

PDF check: the assembled volume rendered successfully to 24 PNG pages at 110 DPI. The cover, last Dirichlet page / transition, and final Beta page were visually inspected; no clipping or broken glyphs were observed in those samples.

Lean check: not run. Neither `lean` nor `lake` is installed in the execution environment. The Lean source must be compiled with the pinned toolchain before it is described as build-verified.
