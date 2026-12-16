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
    QuadrangleMPF \
    LatinSquareMPFCount \
    LatinSquareMPFNet \
    LatinSquareMPFFactor \
    LatinSquareMPFDefs \
    LatinSquareMPFParity \
    LatinSquareMPF \
    LatinSquareMPFFour \
    LatinSquareMPFSix \
    LatinSquareMPFFourCheck \
    LatinSquareMPFFourNorm \
    LatinCyclicMPF \
    LatinSquareMPFFive \
    LatinSquareMPFSeven \
    LatinAbelianMPF \
    LatinSquareMPFSmall
do
    echo "Checking $module"
    lean -j2 -o "$cache/AutoMath/$module.olean" "AutoMath/$module.lean"
done
lean -j2 Main.lean
