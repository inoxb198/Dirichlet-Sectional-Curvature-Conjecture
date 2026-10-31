#!/usr/bin/env bash
set -euo pipefail

# Preferred path: install elan. It obtains the exact compiler selected by
# lean-toolchain. If this fails, try building the pinned Lean source checkout.
# Both approaches need external GitHub access; no binary is vendored here.

PINNED='v4.19.0'
ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)"
DEST="${LEAN_SOURCE_DEST:-$ROOT/.tooling/lean4-source}"
cd "$ROOT/lean4"

if command -v elan >/dev/null 2>&1; then
  echo "elan is already available; trying the pinned toolchain..."
  if elan toolchain install "leanprover/lean4:$PINNED"; then
    export PATH="$HOME/.elan/bin:$PATH"
    if lean --version && lake --version; then
      exit 0
    fi
  fi
fi

if command -v curl >/dev/null 2>&1; then
  echo "Trying the official elan installer..."
  if curl -fsSL --max-time 30 https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/lean-elan-init.sh; then
    if sh /tmp/lean-elan-init.sh -y --default-toolchain none; then
      export PATH="$HOME/.elan/bin:$PATH"
      if command -v elan >/dev/null 2>&1 && elan toolchain install "leanprover/lean4:$PINNED"; then
        if lean --version && lake --version; then
          exit 0
        fi
      fi
    fi
  else
    echo "Elan installer download unavailable; trying a source clone." >&2
  fi
fi

for dep in git cmake make; do
  if ! command -v "$dep" >/dev/null 2>&1; then
    echo "ERROR: source fallback needs '$dep' installed." >&2
    exit 127
  fi
done

mkdir -p "$(dirname -- "$DEST")"
if [ ! -d "$DEST/.git" ]; then
  echo "Cloning Lean 4 $PINNED into $DEST ..."
  git clone --depth 1 --branch "$PINNED" https://github.com/leanprover/lean4.git "$DEST" || {
    echo "ERROR: GitHub is unreachable, so the Lean source fallback cannot proceed." >&2
    exit 2
  }
else
  echo "Using existing Lean source checkout at $DEST"
fi

cd "$DEST"
cmake --preset release
make -C build/release -j"$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)"
export PATH="$DEST/build/release/stage1/bin:$PATH"
mkdir -p "$ROOT/.tooling"
printf 'export PATH="%s:$PATH"\n' "$DEST/build/release/stage1/bin" > "$ROOT/.tooling/lean-env.sh"
echo "Built Lean from source. Binaries are in $DEST/build/release/stage1/bin."
echo "Saved PATH setup to $ROOT/.tooling/lean-env.sh; build.sh sources it automatically."
lean --version
lake --version
cat <<MSG
NOTE: For the project build, ensure this stage1/bin directory stays at the
front of PATH. Mathlib still has to be fetched and built by lean4/scripts/build.sh.
MSG
