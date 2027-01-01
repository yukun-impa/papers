#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ -z "${LEAN_PATH:-}" ]; then
  lake exe cache get
  lake build
  lake env lean Main.lean
else
  cache=$(mktemp -d)
  trap 'rm -rf "$cache"' EXIT
  export LEAN_PATH="$cache:$LEAN_PATH"
  while IFS= read -r path; do
    output="$cache/${path%.lean}.olean"
    mkdir -p "$(dirname "$output")"
    echo "Checking $path"
    lean -j1 --memory=6144 -o "$output" "$path"
  done < modules.txt
  lean -j1 --memory=6144 Main.lean
fi
