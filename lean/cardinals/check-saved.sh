#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/check-saved.sh in the project's private working repository.
# Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version).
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
modules=(Cardinals.Triples.SavedCut Cardinals.Triples.SavedMotion Cardinals.Triples.SavedImage Cardinals.Triples.SavedFixed Cardinals.Triples.SavedEdges Cardinals.Triples.SavedJob Cardinals.Triples.SavedHeader Cardinals.Triples.SavedShift Cardinals.Triples.SavedLaws Cardinals.Triples.SavedCompose Cardinals.Triples.SavedPredicate Cardinals.Triples.SavedRead Cardinals.Triples.SavedEntry Cardinals.Triples.SavedObservations Cardinals.Triples.SavedSource Cardinals.Triples.SavedMeta Cardinals.Triples.SavedTransport Cardinals.Triples.SavedMove Cardinals.Triples.SavedIncrease Cardinals.Triples.SavedRollback Cardinals.Triples.SavedFields Cardinals.Triples.SavedWrites Cardinals.Triples.SavedCurrent Cardinals.Triples.SavedPast Cardinals.Triples.SavedRequest Cardinals.Triples.SavedSeed Cardinals.Triples.SavedBegin Cardinals.Triples.SavedResult Cardinals.Triples.SavedLabel Cardinals.Triples.SavedMatrix Cardinals.Triples.SavedBinder Cardinals.Triples.SavedProgram Cardinals.Triples.SavedNumerals Cardinals.Triples.SavedModel Cardinals.Triples.SavedWitness Cardinals.Triples.SavedAbsent Cardinals.Triples.SavedDecision Cardinals.Triples.SavedDelay Cardinals.Triples.SavedDelivery Cardinals.Triples.SavedBound Cardinals.Triples.SavedReadback Cardinals.Triples.SavedUniform Cardinals.Triples.SavedSeparate)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true SavedAudit.lean
if [[ "${1:-}" == --replay ]]; then
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
