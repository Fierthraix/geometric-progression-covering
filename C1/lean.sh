#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=2 LC_ALL=C.UTF-8
: "${LEAN_BIN:?Set LEAN_BIN to the absolute path of Lean 4.36.0}"
: "${MATHLIB_LEAN_PATH:?Set MATHLIB_LEAN_PATH to the compiled Mathlib and dependency directories}"
export LEAN_PATH="$PWD/${LOCAL_BUILD:-build}:$MATHLIB_LEAN_PATH"
exec timeout 120s "$LEAN_BIN" -j2 -DwarningAsError=true "$@"
