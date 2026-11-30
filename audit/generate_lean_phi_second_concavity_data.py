#!/usr/bin/env python3
"""Generate Lean exact-rational records from phi_second_concavity_corner_data.tsv."""
from pathlib import Path
import csv
ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'certificates/global_inequality_I_proof/phi_second_concavity_corner_data.tsv'
OUT=ROOT/'lean4/CurvatureFormalization/PhiSecondConcavityData.lean'
CHUNK=512
rows=[]
raw=[ln for ln in DATA.read_text().splitlines() if ln.strip() and not ln.startswith('#')]
reader=csv.DictReader(raw, delimiter='\t')
for row in reader:
    rows.append((row['lo'],row['hi'],int(row['depth']),int(row['W_upper_ticks'])))
assert len(rows)==17207

def qlit(text):
    if '/' in text:
        n,d=text.split('/')
        return f'({n} / {d} : ℚ)'
    return f'({text} : ℚ)'
lines=['import CurvatureFormalization.PhiSecondConcavityAudit\n\n',
       '/-! Generated exact-rational data for the archived compact `phi\'\' < 0` certificate.\n',
       'Regenerate with `python audit/generate_lean_phi_second_concavity_data.py`. -/\n\n',
       'namespace CurvatureFormalization\n\n']
nchunks=(len(rows)+CHUNK-1)//CHUNK
for ci in range(nchunks):
    lines.append(f'def phiSecondCornerRowsChunk{ci:03d} : List PhiSecondCornerRecord := [\n')
    for lo,hi,depth,ticks in rows[ci*CHUNK:(ci+1)*CHUNK]:
        lines.append(f'  ⟨{qlit(lo)}, {qlit(hi)}, {depth}, ({ticks} : Int)⟩,\n')
    lines.append(']\n\n')
lines.append('def phiSecondCornerRows : List PhiSecondCornerRecord :=\n')
for i in range(nchunks):
    lines.append(('  ' if i==0 else '    ++ ')+f'phiSecondCornerRowsChunk{i:03d}\n')
lines.append('\nend CurvatureFormalization\n')
OUT.write_text(''.join(lines),encoding='utf-8')
print(f'generated {OUT.relative_to(ROOT)}: {len(rows)} rows, {nchunks} chunks, {OUT.stat().st_size} bytes')
