#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/check-clauses.sh in the project's private working repository.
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
  Cardinals.Triples.ClauseRecipes
  Cardinals.Triples.ClausePacked
  Cardinals.Triples.ClauseCons
  Cardinals.Triples.ClauseBits
  Cardinals.Triples.ClauseOrientation
  Cardinals.Triples.ClauseInstance
  Cardinals.Triples.ClauseExtract
  Cardinals.Triples.ClauseRequest
  Cardinals.Triples.ClauseWitness
  Cardinals.Triples.ClauseQuantifiers
  Cardinals.Triples.ClausePair
  Cardinals.Triples.ClauseBooleans
  Cardinals.Triples.ClauseLiterals
  Cardinals.Triples.ClauseAtoms
  Cardinals.Triples.ClauseNumerals
  Cardinals.Triples.ClauseTruth
  Cardinals.Triples.ClauseDelivery
  Cardinals.Triples.ClauseCuts
  Cardinals.Triples.ClauseStart
  Cardinals.Triples.ClauseAddresses
  Cardinals.Triples.ClauseDescent
  Cardinals.Triples.ClauseRecord
  Cardinals.Triples.ClauseTraces
  Cardinals.Triples.ClauseSeparation
  Cardinals.Triples.ClauseModel
  Cardinals.Triples.ClauseScript
  Cardinals.Triples.ClauseResult
  Cardinals.Triples.ClauseDual
  Cardinals.Triples.ClausePadding
  Cardinals.Triples.ClauseBiconditional
  Cardinals.Triples.ClauseExpress
  Cardinals.Triples.ClauseTemporary
  Cardinals.Triples.ClauseTransfer
  Cardinals.Triples.ClauseClosure
  Cardinals.Triples.ClauseUniform
  Cardinals.Triples.ClauseTransitivity
  Cardinals.Triples.ClauseEnclose
  Cardinals.Triples.ClauseUniversal
  Cardinals.Triples.ClauseBounds
  Cardinals.Triples.ClauseUnion
  Cardinals.Triples.ClauseLower
)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true ClauseAudit.lean
if [[ "${1:-}" == --replay ]]; then
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
