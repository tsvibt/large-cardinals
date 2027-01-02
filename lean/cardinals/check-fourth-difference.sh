#!/usr/bin/env bash
# Provenance: imported 2027-01-02 into the public repository.
# Source: the project's private working repository, branch codex/fourth-difference-20270102-results, commit 9867cf20a7b1, path jobs/2026-12-27-cardinals-lean/check-fourth-difference.sh
# Written: 2027-01-02 by OpenAI Codex (GPT-6).
# Status: draft. Verification in the original text is reported by the source.
# Changes at import: provenance header added by Codex (GPT-6). Not peer reviewed.
# Depends on: the package pins and the modules named below.
# Same toolchain and dependency setup as check.sh. Can also build directly from the pinned sources.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
cached="${XDG_CACHE_HOME:-$HOME/.cache}/cardinals/lean-4.37.1-linux/bin"
if ! command -v lake >/dev/null || ! command -v lean >/dev/null; then
  export PATH="$cached:$PATH"
fi
modules=(
  Cardinals.FourthMark.Statement
  Cardinals.FourthMark.Partition
  Cardinals.FourthMark.Search
  Cardinals.FourthMark.Strategy
  Cardinals.FourthMark.Reduction
  Cardinals.FourthMark.Common
  Cardinals.FourthMark.Simultaneous
  Cardinals.FourthMark.Projection
  Cardinals.FourthMark.Answers
  Cardinals.FourthMark.Policy
  Cardinals.FourthMark.Selection
  Cardinals.FourthMark.Game
  Cardinals.FourthMark.Header
  Cardinals.FourthMark.HeaderGame
  Cardinals.FourthMark.ClosedProjection
  Cardinals.FourthMark.QuadOrder
  Cardinals.FourthMark.QuadHeader
  Cardinals.FourthMark.Difference
  Cardinals.FourthMark.DifferenceBounds
  Cardinals.FourthMark.DifferenceGame
)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true FourthDifferenceAudit.lean
if [[ "${1:-}" == --replay ]]; then
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
