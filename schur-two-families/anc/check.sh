#!/bin/sh
set -eu
cd "$(dirname "$0")"
cache=$(mktemp -d)
trap 'rm -rf "$cache"' EXIT
mkdir "$cache/AutoMath"
export LEAN_PATH="$cache"
lean --version
for module in \
    Schur46UTwoSites \
    Schur46UAffineTwoCheck \
    Schur44UTwoCheck \
    Schur46UFixedCapsBase \
    Schur46UFixedCapsCheck \
    Schur46UFixedCapsM5 \
    Schur46UFixedCapsM6 \
    Schur46UFixedCapsLower \
    Schur46UFixedCaps \
    Schur46UTwoFinite \
    Schur44UTwoFinite \
    Schur44UTwoFixed \
    Schur44UTwoAffine \
    Schur44UTwoLine \
    Schur46UAffineTwoData \
    Schur46UAffineTwoBlocks \
    Schur46UAffineTwo \
    Schur46UTwoLine \
    SchurTwoFamilies
do
    echo "Checking $module"
    lean -j2 -o "$cache/AutoMath/$module.olean" "AutoMath/$module.lean"
done
lean -j2 Main.lean
