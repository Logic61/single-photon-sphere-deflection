#!/usr/bin/env bash
set -euo pipefail

sources=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
cache_dir=${XDG_CACHE_HOME:-$HOME/.cache}/relativity-lean
if [[ -x "$cache_dir/lean-4.19.0-linux/bin/lake" ]]; then
  export PATH="$cache_dir/lean-4.19.0-linux/bin:$PATH"
fi
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp -- "$sources"/*.lean "$sources"/lean-toolchain "$sources"/lakefile.toml "$sources"/lake-manifest.json "$work/"
cd "$work"
if [[ -d "$cache_dir/lib/mathlib/.lake/build/lib/lean/Mathlib" ]]; then
  mkdir -p .lake/packages
  ln -s "$cache_dir/lib/mathlib" .lake/packages/mathlib
  for dependency in "$cache_dir"/lib/mathlib/.lake/packages/*; do
    ln -s "$dependency" ".lake/packages/${dependency##*/}"
  done
else
  lake exe cache get
fi
lean --version
lake build Relativity
lake env lean --run KernelCheck.lean

