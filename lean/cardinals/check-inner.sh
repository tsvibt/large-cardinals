#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/check-inner.sh in the project's private working repository.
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
  Cardinals.Triples.NumPadding
  Cardinals.Triples.ReplClosure
  Cardinals.Triples.ReplCodes
  Cardinals.Triples.ReplRange
  Cardinals.Triples.ReplUnique
  Cardinals.Triples.SepBody
  Cardinals.Triples.SepClosure
  Cardinals.Triples.SepDual
  Cardinals.Triples.SepEvaluation
  Cardinals.Triples.SepExchange
  Cardinals.Triples.SepForm
  Cardinals.Triples.SepInstance
  Cardinals.Triples.SepKit
  Cardinals.Triples.SepOpen
  Cardinals.Triples.SepSatisfaction
  Cardinals.Triples.SepShift
  Cardinals.Triples.SepStandard
  Cardinals.Triples.SepStandardAtoms
  Cardinals.Triples.SepStep
  Cardinals.Triples.SepSubstitution
  Cardinals.Triples.SepTable
  Cardinals.Triples.SepTruth
  Cardinals.Triples.SelectSchemeModel
  Cardinals.Triples.InnerSlots
  Cardinals.Triples.InnerGuard
  Cardinals.Triples.InnerTruth
  Cardinals.Triples.InnerCodes
  Cardinals.Triples.InnerRepresent
  Cardinals.Triples.InnerSchemes
  Cardinals.Triples.InnerProof
  Cardinals.Triples.InnerModel
  Cardinals.Triples.InnerConsistency
  Cardinals.Triples.InnerNumerals
  Cardinals.Triples.InnerOmega
  Cardinals.Triples.InnerOperations
  Cardinals.Triples.InnerEmbedding
  Cardinals.Triples.InnerApplication
  Cardinals.Triples.InnerLower
  Cardinals.Triples.InnerCompare
  Cardinals.Triples.InnerElementary
  Cardinals.Triples.InnerRow
  Cardinals.Triples.InnerRange
  Cardinals.Triples.InnerPair
)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true InnerAudit.lean
if [[ "${1:-}" == --replay ]]; then
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
