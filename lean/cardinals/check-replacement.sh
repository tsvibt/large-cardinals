#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/check-replacement.sh in the project's private working repository.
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
  Cardinals.Triples.ReplCodes
  Cardinals.Triples.ReplUnique
  Cardinals.Triples.ReplRange
  Cardinals.Triples.ReplFilter
  Cardinals.Triples.ReplClosure
  Cardinals.Triples.ReplBudget
  Cardinals.Triples.ReplValidity
  Cardinals.Triples.ReplLower
  Cardinals.Triples.CapAtom
  Cardinals.Triples.CapProgram
  Cardinals.Triples.CapMarker
  Cardinals.Triples.CapPair
  Cardinals.Triples.CapSeed
  Cardinals.Triples.CapTuple
  Cardinals.Triples.CapConflict
  Cardinals.Triples.CapCompare
  Cardinals.Triples.CapRegion
  Cardinals.Triples.CapSupply
  Cardinals.Triples.CapMove
  Cardinals.Triples.CapImage
  Cardinals.Triples.CapRoute
  Cardinals.Triples.CapDecision
  Cardinals.Triples.CapAgreement
  Cardinals.Triples.CapLocal
  Cardinals.Triples.CapDefined
  Cardinals.Triples.CapSweepCode
  Cardinals.Triples.CapSweep
  Cardinals.Triples.CapJoint
  Cardinals.Triples.CapHop
)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true ReplAudit.lean
if [[ "${1:-}" == --replay ]]; then
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
