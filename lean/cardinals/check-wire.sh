#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/check-wire.sh in the project's private working repository.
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
  Cardinals.Triples.NumPrevious
  Cardinals.Triples.NumCases
  Cardinals.Triples.NumSystem
  Cardinals.Triples.NumInduction
  Cardinals.Triples.NumLeast
  Cardinals.Triples.NumOmega
  Cardinals.Triples.NumModel
  Cardinals.Triples.NumPadding
  Cardinals.Triples.NumAddress
  Cardinals.Triples.NumDenotes
  Cardinals.Triples.NumApplication
  Cardinals.Triples.NumTarget
  Cardinals.Triples.NumUnbounded
  Cardinals.Triples.NumValues
  Cardinals.Triples.NumOrder
  Cardinals.Triples.NumIterate
  Cardinals.Triples.NumInitial
  Cardinals.Triples.NumOperations
  Cardinals.Triples.NumEmbedding
  Cardinals.Triples.NumAbsolute
  Cardinals.Triples.NumEscape
  Cardinals.Triples.NumProjection
  Cardinals.Triples.NumTraces
  Cardinals.Triples.NumTerms
  Cardinals.Triples.NumSearch
  Cardinals.Triples.NumTransfer
  Cardinals.Triples.NumReadback
  Cardinals.Triples.NumLower
  Cardinals.Triples.NumProbe
  Cardinals.Triples.NumDecode
  Cardinals.Triples.NumVector
  Cardinals.Triples.NumCriterion
  Cardinals.Triples.WireQuery
  Cardinals.Triples.WireCode
  Cardinals.Triples.WireGuard
  Cardinals.Triples.WireBits
  Cardinals.Triples.WireNext
  Cardinals.Triples.WireSerial
  Cardinals.Triples.WireOrdinal
  Cardinals.Triples.WireInductive
  Cardinals.Triples.WireBST
  Cardinals.Triples.WireCut
  Cardinals.Triples.WireKpair
  Cardinals.Triples.WireSpacing
  Cardinals.Triples.WireRelation
  Cardinals.Triples.WireTable
  Cardinals.Triples.WireWalk
  Cardinals.Triples.WireIndex
  Cardinals.Triples.WireInduction
  Cardinals.Triples.WireSection
  Cardinals.Triples.WireLower
)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true WireAudit.lean
if [[ "${1:-}" == --replay ]]; then
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
