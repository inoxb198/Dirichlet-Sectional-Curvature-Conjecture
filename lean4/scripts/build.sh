#!/usr/bin/env bash
set -euo pipefail

HERE="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$HERE"
if [ -d "$HOME/.elan/bin" ]; then export PATH="$HOME/.elan/bin:$PATH"; fi
if [ -f "$HERE/../.tooling/lean-env.sh" ]; then source "$HERE/../.tooling/lean-env.sh"; fi

if ! command -v lake >/dev/null 2>&1; then
  echo "ERROR: lake is not on PATH. Run scripts/install_lean_or_source.sh first." >&2
  exit 127
fi

printf '%s\n' '== Lean toolchain =='
lean --version
lake --version
printf '%s\n' '== Resolve pinned dependencies =='
lake update
printf '%s\n' '== Retrieve Mathlib build cache (if supported) =='
if ! lake exe cache get; then
  echo "WARNING: Mathlib cache retrieval failed; proceeding with a source build." >&2
fi
printf '%s\n' '== Build all declared Lean libraries =='
lake build
# The generated archive tree is a separate library to keep the main build modular.
lake build ArchiveCertificateData
printf '%s\n' 'BUILD PASSED (core libraries and archive coverage library)'
