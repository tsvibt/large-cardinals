#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/check-higher.sh in the project's private working repository.
# Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
# Same toolchain and dependency setup as check.sh. Run after check.sh.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
cached="${XDG_CACHE_HOME:-$HOME/.cache}/cardinals/lean-4.37.1-linux/bin"
if ! command -v lake >/dev/null || ! command -v lean >/dev/null; then
  export PATH="$cached:$PATH"
fi
modules=(
  Cardinals.Triples.ExtensionTheory
  Cardinals.Triples.ExtensionCriterion
  Cardinals.Triples.ExtensionLower
  Cardinals.Triples.ExtensionRelativize
  Cardinals.Triples.ExtensionWitness
  Cardinals.Triples.ExtensionTower
  Cardinals.Triples.HeightCut
  Cardinals.Triples.HeightRanks
  Cardinals.Triples.HeightCardinal
  Cardinals.Triples.HeightRank
  Cardinals.Triples.HeightLevel
  Cardinals.Triples.HeightLower
  Cardinals.Triples.HeightReflection
  Cardinals.Triples.Twins
  Cardinals.Triples.TwinsOrder
  Cardinals.Triples.TwinsSubsets
  Cardinals.Triples.TwinsMahlo
  Cardinals.Triples.TwinsTower
  Cardinals.Triples.AmbientCode
  Cardinals.Triples.AmbientSlots
  Cardinals.Triples.AmbientTruth
  Cardinals.Triples.AmbientOrdinals
  Cardinals.Triples.AmbientPair
  Cardinals.Triples.HeightAmbient
  Cardinals.Triples.ExtensionAmbient
  Cardinals.Triples.TwinsRegions
  Cardinals.Triples.AmbientLift
  Cardinals.Triples.AmbientModel
  Cardinals.Triples.AmbientSize
  Cardinals.Triples.AmbientLower
  Cardinals.Triples.HigherCollect
  Cardinals.Triples.HigherPower
  Cardinals.Triples.HigherReturn
  Cardinals.Triples.HigherClub
  Cardinals.Triples.HigherInitial
  Cardinals.Triples.HigherLower
  Cardinals.Triples.HigherModel
  Cardinals.Triples.HigherScheme
)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true HigherAudit.lean
if [[ "${1:-}" == --replay ]]; then
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
