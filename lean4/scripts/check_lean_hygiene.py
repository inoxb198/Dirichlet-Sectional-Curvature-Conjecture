#!/usr/bin/env python3
"""Lightweight source hygiene scan; not a substitute for `lake build`."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
explicit_v23 = [
    root / "CurvatureFormalization" / "DirichletGraphGaussWeingartenPathV23.lean",
    root / "CurvatureFormalization" / "PhiSecondConcavityGlobalV23.lean",
    root / "CurvatureFormalization" / "SmallAScaledEndpointAuditV23.lean",
    root / "CurvatureFormalization" / "SmallAScaledDataV23.lean",
    root / "CurvatureFormalization" / "SmallAScaledEndpointReplayV23.lean",
    root / "CurvatureFormalization" / "SmallB4EndpointAuditV23.lean",
    root / "CurvatureFormalization" / "SmallB4EndpointReplayV23.lean",
    root / "CurvatureFormalization" / "AnalyticTailAndSmallSquareRegionsV23.lean",
]
file_set = set(f for f in root.rglob("*.lean") if ".lake" not in f.relative_to(root).parts)
for p in explicit_v23:
    if p.exists():
        file_set.add(p)
files = sorted(file_set)
if not files:
    print("No Lean source files found.", file=sys.stderr)
    sys.exit(2)

# Remove nested block comments and line comments sufficiently for this scan.
def strip_comments(text: str) -> str:
    out = []
    i = 0
    depth = 0
    while i < len(text):
        if depth == 0 and text.startswith("/-", i):
            depth = 1
            i += 2
        elif depth > 0 and text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth == 0 and text.startswith("--", i):
            end = text.find("\n", i)
            if end < 0:
                break
            out.append("\n")
            i = end + 1
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            i += 1
    return "".join(out)

forbidden = re.compile(r"\b(?:sorry|admit|axiom)\b")
issues = []
for path in files:
    clean = strip_comments(path.read_text(encoding="utf-8"))
    for match in forbidden.finditer(clean):
        line = clean.count("\n", 0, match.start()) + 1
        issues.append(f"{path.relative_to(root)}:{line}: forbidden token {match.group(0)!r}")

if issues:
    print("Lean hygiene scan FAILED:")
    print("\n".join(issues))
    sys.exit(1)
print(f"Lean hygiene scan passed: {len(files)} source files; no sorry/admit/axiom tokens.")
print("This scan does not parse Lean syntax and does not certify elaboration.")
