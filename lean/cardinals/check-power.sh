#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/check-power.sh in the project's private working repository.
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
  Cardinals.Triples.SavedPast
  Cardinals.Triples.SavedBegin
  Cardinals.Triples.SavedRequest
  Cardinals.Triples.PowerFace
  Cardinals.Triples.PowerHeader
  Cardinals.Triples.PowerInstall
  Cardinals.Triples.PowerEntry
  Cardinals.Triples.PowerLocation
  Cardinals.Triples.PowerKeep
  Cardinals.Triples.PowerTest
  Cardinals.Triples.PowerExtend
  Cardinals.Triples.PowerCodes
  Cardinals.Triples.PowerMeaning
  Cardinals.Triples.PowerTower
  Cardinals.Triples.PowerCopies
  Cardinals.Triples.PowerInner
  Cardinals.Triples.PowerOuter
  Cardinals.Triples.PowerRows
  Cardinals.Triples.PowerLower
  Cardinals.Triples.PowerSyntax
  Cardinals.Triples.PowerSyntaxBind
  Cardinals.Triples.PowerPatterns
  Cardinals.Triples.PowerFormulas
  Cardinals.Triples.PowerBasis
  Cardinals.Triples.PowerCoinduction
  Cardinals.Triples.PowerEquivalence
  Cardinals.Triples.PowerFoundation
  Cardinals.Triples.PowerSets
  Cardinals.Triples.PowerQuotient
  Cardinals.Triples.PowerModel
  Cardinals.Triples.PowerNumber
  Cardinals.Triples.PowerNext
  Cardinals.Triples.PowerSerial
  Cardinals.Triples.PowerOrdinal
  Cardinals.Triples.PowerInductive
  Cardinals.Triples.PowerInfinity
  Cardinals.Triples.PowerBST
  Cardinals.Triples.PowerArithmetic
  Cardinals.Triples.PowerSeparation
)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true PowerAudit.lean
if [[ "${1:-}" == --replay ]]; then
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
