#!/bin/sh
set -eu
cd "$(dirname "$0")"
cache=$(mktemp -d)
trap 'rm -rf "$cache"' EXIT
mkdir "$cache/AutoMath"
export LEAN_PATH="$cache"
lean --version
for module in SnakeReturnArm SnakeFirstLoad SnakeFirstCover SnakeSecondCover SnakeWindow SnakeAssembly SnakeFirstArray SnakeFirstGeometry SnakeGap608Core
do
  echo "Checking $module"
  lean -j2 -o "$cache/AutoMath/$module.olean" "AutoMath/$module.lean"
done
lean -j2 Main.lean
