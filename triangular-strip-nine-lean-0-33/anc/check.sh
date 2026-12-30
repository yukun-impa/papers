#!/bin/sh
set -eu
cd "$(dirname "$0")"
cache=$(mktemp -d)
trap 'rm -rf "$cache"' EXIT
mkdir "$cache/AutoMath"
export LEAN_PATH="$cache"
lean --version
for module in \
    TriangularStripNineDefs \
    TriangularWeightedCompletion \
    TriangularCompletionFibre \
    TriangularStripChain \
    TriangularStripNineLocal \
    TriangularStripNineBits \
    TriangularStripNineData \
    TriangularStripNineCheck \
    TriangularStripTransfer \
    TriangularStripNineCount \
    TriangularStripShift \
    TriangularStripSymmetry \
    TriangularStripNineNorm \
    TriangularStripNineAssembly \
    TriangularStripNineValid \
    TriangularStripNineReduce \
    TriangularStripNineCharge \
    TriangularStripNineLeftCol \
    TriangularStripNineChargeProd \
    TriangularStripNineLeftE \
    TriangularStripNineLeftSpec \
    TriangularStripNineRight \
    TriangularStripBoundary \
    TriangularStripPatch \
    TriangularWidthTenDefs \
    TriangularWidthTenCount \
    TriangularWidthTenStrip \
    TriangularWidthTenPack \
    TriangularStripPlane \
    TriangularWidthTenData \
    TriangularWidthTenCheck \
    TriangularWidthTenMain \
    TriangularStripNineMain
do
    echo "Checking $module"
    lean -j2 -o "$cache/AutoMath/$module.olean" "AutoMath/$module.lean"
done
lean -j2 Main.lean
