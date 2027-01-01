#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/check-history.sh in the project's private working repository.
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
modules=(Cardinals.Triples.SavedSeed Cardinals.Triples.SavedBegin Cardinals.Triples.SavedLabel Cardinals.Triples.PriorInstall Cardinals.Triples.PriorFlag Cardinals.Triples.PriorArith Cardinals.Triples.PriorIndex Cardinals.Triples.PriorUniform Cardinals.Triples.PriorFour Cardinals.Triples.PriorLookup Cardinals.Triples.PriorAgain Cardinals.Triples.PriorReuse Cardinals.Triples.HistoryCode Cardinals.Triples.HistoryCatalog Cardinals.Triples.HistoryClock Cardinals.Triples.HistoryHeader Cardinals.Triples.HistoryImage Cardinals.Triples.HistoryTransfer Cardinals.Triples.HistoryTransferCode Cardinals.Triples.HistoryPath Cardinals.Triples.HistoryRange Cardinals.Triples.HistoryChoose Cardinals.Triples.HistoryTrial Cardinals.Triples.HistoryTransport Cardinals.Triples.HistoryRequest Cardinals.Triples.HistoryResolve Cardinals.Triples.HistoryPrefix Cardinals.Triples.HistoryFill Cardinals.Triples.HistoryExecute Cardinals.Triples.HistoryCommon Cardinals.Triples.HistoryModel Cardinals.Triples.HistoryLevels Cardinals.Triples.HistoryNames Cardinals.Triples.HistoryCoherence Cardinals.Triples.HistoryQuery Cardinals.Triples.HistoryLater Cardinals.Triples.HistoryRead Cardinals.Triples.HistoryDistinct Cardinals.Triples.HistoryFinal Cardinals.Triples.HistoryJoint Cardinals.Triples.HistoryCurrent Cardinals.Triples.HistoryFresh)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true HistoryAudit.lean
if [[ "${1:-}" == --replay ]]; then
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
