"""Run the split Lean-EM-aligned exporters and exact-rational contract audit.

The tables are audit artifacts, not standalone Lean proofs: every row is
rational and every margin is checked exactly. Pointwise enclosure proof terms
still need to be replayed in Lean before these tables instantiate the leaf
structures. Split workers keep endpoint caches and memory use bounded.
"""
from pathlib import Path
import subprocess, sys
ROOT = Path(__file__).resolve().parents[1]
for script in ("export_v20_small_a_lean_em.py", "export_v20_small_b4_lean_em.py", "audit_v20_contract.py"):
    print(f"RUN {script}", flush=True)
    subprocess.run([sys.executable, str(ROOT / "audit_scripts" / script)], check=True)
print("Both exact-rational tables regenerated and contract-audited.")
