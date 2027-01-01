#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/check.sh in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: a block that took certificate settings from an environment variable of the original build machine cut.
# Not peer reviewed.
# Run from anywhere inside a checkout. The checked-in manifest pins all dependencies.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"

version=4.37.1
if [[ "$(cat lean-toolchain)" != "leanprover/lean4:v$version" ]]; then
  echo 'Update the fallback version and its digest to match lean-toolchain.' >&2
  exit 1
fi

# Prefer an existing toolchain (including elan). On a bare x86_64 Linux
# worker, fetch a pinned release into a private cache without changing PATH globally.
if ! command -v lake >/dev/null || ! command -v lean >/dev/null; then
  if [[ "$(uname -sm)" != 'Linux x86_64' ]]; then
    echo 'Install elan or the pinned Lean toolchain, then rerun this script.' >&2
    exit 1
  fi
  cache="${XDG_CACHE_HOME:-$HOME/.cache}/cardinals"
  release="lean-$version-linux"
  if [[ ! -x "$cache/$release/bin/lake" ]]; then
    mkdir -p "$cache"
    temp=$(mktemp -d "$cache/install.XXXXXXXX")
    trap 'rm -rf -- "$temp"' EXIT
    curl -fsSL --retry 3 -o "$temp/lean.tar.zst" \
      "https://github.com/leanprover/lean4/releases/download/v$version/$release.tar.zst"
    digest=dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1
    (cd "$temp" && echo "$digest  lean.tar.zst" | sha256sum -c - && tar --zstd -xf lean.tar.zst)
    mv -nT "$temp/$release" "$cache/$release"
  fi
  export PATH="$cache/$release/bin:$PATH"
fi

lean --version | grep -F "version $version,"
lake --version | grep -F "Lean version $version)"
# Restrict downloads to the Mathlib modules imported by this project and Foundation.
lake exe cache get Cardinals
bash reflection-lake.sh --wfail build Cardinals
bash reflection-lake.sh env lean -DwarningAsError=true Examples.lean
bash reflection-lake.sh env lean -DwarningAsError=true Audit.lean
if [[ "${1:-}" == --replay ]]; then
  term=Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v Cardinals "$term.Basic" "$term.Functions"
fi
