#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/check-sep.sh in the project's private working repository.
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
  Cardinals.Triples.SepSlots
  Cardinals.Triples.SepConnectives
  Cardinals.Triples.SepUniform
  Cardinals.Triples.SepTemplates
  Cardinals.Triples.SepKit
  Cardinals.Triples.SepStep
  Cardinals.Triples.SepTable
  Cardinals.Triples.SepForm
  Cardinals.Triples.SepTruth
  Cardinals.Triples.SepSatisfaction
  Cardinals.Triples.SepExchange
  Cardinals.Triples.SepLower
  Cardinals.Triples.SepVariables
  Cardinals.Triples.SepSubstitution
  Cardinals.Triples.SepDual
  Cardinals.Triples.SepBody
  Cardinals.Triples.SepInstance
  Cardinals.Triples.SepClosure
  Cardinals.Triples.SepAxioms
  Cardinals.Triples.SepStandardAtoms
  Cardinals.Triples.SepStandard
  Cardinals.Triples.SepZermelo
  Cardinals.Triples.SepCompact
  Cardinals.Triples.SepMove
  Cardinals.Triples.SepShift
  Cardinals.Triples.SepOpen
  Cardinals.Triples.SepEvaluation
  Cardinals.Triples.SepProof
)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true SepAudit.lean
if [[ "${1:-}" == --replay ]]; then
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
