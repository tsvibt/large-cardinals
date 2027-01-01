#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/check-cut-truth.sh in the project's private working repository.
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
modules=(Cardinals.Triples.CutTruthRoom Cardinals.Triples.CutTruthTest Cardinals.Triples.CutTruthReject Cardinals.Triples.CutTruthBook Cardinals.Triples.CutTruthSchedule Cardinals.Triples.CutTruthCompress Cardinals.Triples.CutTruthSupport Cardinals.Triples.CutTruthWitness Cardinals.Triples.CutTruthFormula Cardinals.Triples.CutTruthCatalog Cardinals.Triples.CutTruthInterpret Cardinals.Triples.CutTruthResult Cardinals.Triples.CutTruthModel Cardinals.Triples.CutTruthLast Cardinals.Triples.CutTruthSuccessor Cardinals.Triples.CutTruthEquality Cardinals.Triples.CutTruthQuotient)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true CutTruthAudit.lean
if [[ "${1:-}" == --replay ]]; then
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
