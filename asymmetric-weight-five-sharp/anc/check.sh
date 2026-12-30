#!/bin/sh
set -eu
cd "$(dirname "$0")"
# LEAN_PATH may point to the pinned, compiled dependencies from another Lake workspace.
# Otherwise use the included manifest and the ordinary Lake workflow.
if [ -n "${LEAN_PATH:-}" ]; then
  cache=$(mktemp -d)
  trap 'rm -rf "$cache"' EXIT
  mkdir -p "$cache/AutoMath/Statements"
  export LEAN_PATH="$cache:$LEAN_PATH"
  lean --version
  for module in Statements/AsymmetricWeightFive AsymmetricWeightFiveLower AsymmetricWeightFive; do
    lean -j2 -o "$cache/AutoMath/$module.olean" "AutoMath/$module.lean"
  done
  lean -j2 Main.lean
else
  lake exe cache get
  lake build
  lake env lean Main.lean
fi
