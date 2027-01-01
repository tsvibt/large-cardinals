#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/check-records.sh in the project's private working repository.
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
modules=(Cardinals.Triples.RecordSource Cardinals.Triples.RecordFlags Cardinals.Triples.RecordViews Cardinals.Triples.RecordPresent Cardinals.Triples.RecordImages Cardinals.Triples.RecordMeaning Cardinals.Triples.RecordOrder Cardinals.Triples.RecordRollback Cardinals.Triples.RecordDenials Cardinals.Triples.RecordScreen Cardinals.Triples.RecordData Cardinals.Triples.RecordBoundary Cardinals.Triples.RecordBounds Cardinals.Triples.RecordFixed Cardinals.Triples.RecordGate Cardinals.Triples.RecordAdmission Cardinals.Triples.RecordInstall Cardinals.Triples.RecordExact Cardinals.Triples.RecordRange Cardinals.Triples.RecordTests Cardinals.Triples.RecordRead Cardinals.Triples.RecordCompute Cardinals.Triples.RecordCurrent Cardinals.Triples.RecordInputs Cardinals.Triples.RecordRequest Cardinals.Triples.RecordProgram Cardinals.Triples.RecordRule Cardinals.Triples.RecordResult Cardinals.Triples.RecordDenialImage Cardinals.Triples.RecordReject Cardinals.Triples.RecordDecode Cardinals.Triples.RecordEndpoint)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true RecordAudit.lean
if [[ "${1:-}" == --replay ]]; then
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
