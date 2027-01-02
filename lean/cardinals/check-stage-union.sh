#!/usr/bin/env bash
# Provenance: imported 2027-01-02 into the public repository.
# Source: the project's private working repository, branch codex/f-all-bounds-20270102-results, commit 7c8de6452b05, path jobs/2026-12-27-cardinals-lean/check-stage-union.sh
# Written: 2027-01-02 by OpenAI Codex (GPT-6).
# Status: draft. Verification in the original text is reported by the source.
# Changes at import: provenance header added by Codex (GPT-6). Not peer reviewed.
# Depends on: the package pins and the modules named below.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
cached="${XDG_CACHE_HOME:-$HOME/.cache}/cardinals/lean-4.37.1-linux/bin"
if ! command -v lake >/dev/null || ! command -v lean >/dev/null; then
  export PATH="$cached:$PATH"
fi
modules=(Cardinals.Triples.StageUnion Cardinals.Triples.StageUnionInternal Cardinals.Triples.StageUnionCodes Cardinals.Triples.StageUnionCut Cardinals.Triples.StageUnionReduction
  Cardinals.Triples.StageSupport
  Cardinals.Triples.StageSupportTwins
  Cardinals.Triples.StageSupportTransfer
  Cardinals.Triples.StageSupportInner
  Cardinals.Triples.StageBoundsSyntax
  Cardinals.Triples.StageBoundsTruth
  Cardinals.Triples.StageBoundsRead
  Cardinals.Triples.StageBoundsInduction
  Cardinals.Triples.StageBounds)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true StageUnionAudit.lean
if [[ "${1:-}" == --replay ]]; then
  # Avoid overlapping the large support and bounded truth replays.
  LEAN_NUM_THREADS=1 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
