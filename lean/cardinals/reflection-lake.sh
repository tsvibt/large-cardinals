#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/reflection-lake.sh in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
# Build from the pinned Foundation source with two proof-only simp changes.
# Lake's --packages applies to this invocation only. Leave dependencies alone.
set -euo pipefail
cd "$(dirname "$0")"
pin=b06643305a1cda8dd449c35a9fc52301b16970ca
src=.lake/packages/Foundation
target=.lake/reflection-$pin-v1
if ! grep -Fq '"rev": "'"$pin"'"' lake-manifest.json; then
  echo 'Review the two Foundation proofs against the new manifest before using this override.' >&2
  exit 1
fi

prepare_reflection() (
  if [[ ! -d "$src" ]]; then lake env true; fi
  scratch=$(mktemp -d .lake/reflection-setup.XXXXXXXX)
  trap 'rm -rf -- "$scratch"' EXIT
  git -C "$src" archive "$pin" | tar xf - -C "$scratch"
  term="$scratch/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Term"
  for spec in Basic:687:func Functions:27:bvar; do
    IFS=: read -r module line field <<< "$spec"
    path="$term/$module.lean"
    # Expand the projection before simp can try to reduce a large closed formula.
    awk -v n="$line" -v field="$field" '
      NR == n {
        if ($0 != "  " field "_defined := .mk fun v ↦ by simp [blueprint]") exit 1
        print "  " field "_defined := .mk fun v ↦ by"
        print "    simp only [blueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]; simp"
        next
      }
      {print}
      END { if (NR < n) exit 1 }
    ' "$path" > "$path.next"
    mv "$path.next" "$path"
  done
  cat > "$scratch/override.json" <<JSON
{"version":"1.3.0","packages":[{"name":"Foundation","type":"path","dir":"$target",
"inherited":false,"configFile":"lakefile.toml","manifestFile":"lake-manifest.json"}]}
JSON
  if mkdir "$target" 2>/dev/null; then
    mv "$scratch"/Foundation "$scratch"/Foundation.lean "$scratch"/LICENSE \
      "$scratch"/lakefile.toml "$scratch"/lake-manifest.json "$target/"
    mv "$scratch/override.json" "$target/"
  elif [[ ! -f "$target/override.json" ]]; then
    echo "Another setup may be running in $target" >&2
    exit 1
  fi
)
if [[ ! -f "$target/override.json" ]]; then prepare_reflection; fi
exec lake --packages="$target/override.json" "$@"
