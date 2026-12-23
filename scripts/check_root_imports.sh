#!/usr/bin/env bash
# Verify that every .lean file of the library is imported by its root file:
# `scripts/check_root_imports.sh [LIB...]` (default: GeneralizedAlbanese).
# Runs `lake exe mk_all --check` (Mathlib's tool), which compares the root file with the
# generated import list.
set -euo pipefail
cd "$(dirname "$0")/.."

libs=("$@")
[ "${#libs[@]}" -gt 0 ] || libs=(GeneralizedAlbanese)
failed=0
for lib in "${libs[@]}"; do
  lake exe mk_all --lib "$lib" --git --check || failed=1
done
exit "$failed"
