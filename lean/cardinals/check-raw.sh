#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/check-raw.sh in the project's private working repository.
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
  Cardinals.Triples.RawGeometry
  Cardinals.Triples.RawTests
  Cardinals.Triples.RawAgreement
  Cardinals.Triples.RawPolicy
  Cardinals.Triples.RawPool
  Cardinals.Triples.RawFrames
  Cardinals.Triples.RawAtoms
  Cardinals.Triples.RawFeed
  Cardinals.Triples.RawCert
  Cardinals.Triples.RawSupply
  Cardinals.Triples.RawRoom
  Cardinals.Triples.RawStart
  Cardinals.Triples.RawUniform
  Cardinals.Triples.RawRead
  Cardinals.Triples.RawTransport
  Cardinals.Triples.RawDurable
  Cardinals.Triples.RawLedger
  Cardinals.Triples.RawCondition
  Cardinals.Triples.RawHistory
  Cardinals.Triples.RawJoint
  Cardinals.Triples.RawClip
  Cardinals.Triples.RawComplete
  Cardinals.Triples.RawSeal
  Cardinals.Triples.RawSave
  Cardinals.Triples.RawReadAll
  Cardinals.Triples.RawTable
  Cardinals.Triples.RawExtend
  Cardinals.Triples.RawNames
  Cardinals.Triples.RawSeek
  Cardinals.Triples.RawForget
  Cardinals.Triples.RawStep
  Cardinals.Triples.RawVary
  Cardinals.Triples.RawLive
  Cardinals.Triples.RawGrow
  Cardinals.Triples.RawPick
  Cardinals.Triples.RawRun
  Cardinals.Triples.RawLimit
  Cardinals.Triples.RawFair
)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true RawAudit.lean
if [[ "${1:-}" == --replay ]]; then
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
