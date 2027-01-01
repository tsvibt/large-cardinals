#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/check-prior.sh in the project's private working repository.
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
modules=(Cardinals.Triples.PriorList Cardinals.Triples.PriorBits Cardinals.Triples.PriorAtoms Cardinals.Triples.PriorInputs Cardinals.Triples.PriorBind Cardinals.Triples.PriorStep Cardinals.Triples.PriorInduction Cardinals.Triples.PriorPack Cardinals.Triples.PriorRelation Cardinals.Triples.PriorPredecessor Cardinals.Triples.PriorBank Cardinals.Triples.PriorAppend Cardinals.Triples.PriorGate Cardinals.Triples.PriorGuard Cardinals.Triples.PriorDirect Cardinals.Triples.PriorEffect Cardinals.Triples.PriorReads Cardinals.Triples.PriorInstall Cardinals.Triples.PriorSupport Cardinals.Triples.PriorModel Cardinals.Triples.PriorSize Cardinals.Triples.PriorFlag Cardinals.Triples.PriorArith Cardinals.Triples.PriorIndex Cardinals.Triples.PriorUniform Cardinals.Triples.PriorFour Cardinals.Triples.PriorLookup Cardinals.Triples.PriorAgain Cardinals.Triples.PriorReuse)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true PriorAudit.lean
if [[ "${1:-}" == --replay ]]; then
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
