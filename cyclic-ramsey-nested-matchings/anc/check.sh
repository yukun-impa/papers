#!/bin/sh
# Run from this folder using the version of Lean in lean-toolchain.
set -eu
cd "$(dirname "$0")"
cache=$(mktemp -d)
trap 'rm -rf "$cache"' EXIT
mkdir "$cache/AutoMath"
export LEAN_PATH="$cache"
lean --version
for module in \
    CyclicNestedSixCore \
    CyclicNestedOdd \
    CyclicNestedLinear \
    CyclicNestedOddAll \
    CyclicNestedEvenSharp \
    CyclicNestedEvenExact \
    CyclicNestedEvenSmall \
    CyclicNestedEvenWindow
do
    echo "Checking $module"
    lean -j2 -o "$cache/AutoMath/$module.olean" "AutoMath/$module.lean"
done
lean -j2 Main.lean
