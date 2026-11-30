#!/usr/bin/env python3
"""Run every portable verifier/certificate script in this supplement."""
from pathlib import Path
import subprocess, sys
ROOT=Path(__file__).resolve().parent
commands=[
 ['audit_scripts/audit_I_direct_boxes.py'],
 ['audit_scripts/audit_I_small_a_boxes.py'],
 ['audit_scripts/audit_I_b4_boxes.py'],
 ['audit_scripts/audit_phi_concavity.py'],
 ['audit_scripts/audit_J_large_a.py'],
 ['scalar_certificates/audit_new_scalar_certificates.py'],
 ['scalar_certificates/certify_ineq1_small_square_01_fixed.py'],
 ['scalar_certificates/certify_phi_concavity_tails.py'],
 ['scalar_certificates/certify_ineq1_large_b_analytic.py'],
]
for cmd in commands:
    print('\n==>', ' '.join(cmd), flush=True)
    subprocess.run([sys.executable, str(ROOT/cmd[0])], cwd=ROOT, check=True)
print('\nALL PORTABLE CHECKS PASSED')
