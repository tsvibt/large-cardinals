#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/check-selection.sh in the project's private working repository.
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
  Cardinals.Triples.SavedBegin
  Cardinals.Triples.SavedLabel
  Cardinals.Triples.PriorInstall
  Cardinals.Triples.CapAtom
  Cardinals.Triples.CapMarker
  Cardinals.Triples.PriorBank
  Cardinals.Triples.RawAtoms
  Cardinals.Triples.RawFeed
  Cardinals.Triples.RawCert
  Cardinals.Triples.ClauseLiterals
  Cardinals.Triples.ClausePacked
  Cardinals.Triples.ClauseNumerals
  Cardinals.Triples.PowerNumber
  Cardinals.Triples.PowerNext
  Cardinals.Triples.WireBits
  Cardinals.Triples.WireGuard
  Cardinals.Triples.WireBST
  Cardinals.Triples.NumSystem
  Cardinals.Triples.NumModel
  Cardinals.Triples.SelectLiteral
  Cardinals.Triples.SelectMarks
  Cardinals.Triples.SelectAnchors
  Cardinals.Triples.SelectStart
  Cardinals.Triples.SelectTruth
  Cardinals.Triples.SelectRegion
  Cardinals.Triples.SelectCompare
  Cardinals.Triples.SelectBound
  Cardinals.Triples.SelectReflect
  Cardinals.Triples.SelectCollect
  Cardinals.Triples.SelectModel
  Cardinals.Triples.SelectGap
  Cardinals.Triples.SelectBoundary
  Cardinals.Triples.SelectInstall
  Cardinals.Triples.SelectHold
  Cardinals.Triples.SelectExtend
  Cardinals.Triples.SelectReadRow
  Cardinals.Triples.SelectCover
  Cardinals.Triples.SelectCollection
  Cardinals.Triples.SelectImages
  Cardinals.Triples.SelectAbove
  Cardinals.Triples.SelectSteps
  Cardinals.Triples.SelectLowCopy
  Cardinals.Triples.SelectInsert
  Cardinals.Triples.SelectCopies
  Cardinals.Triples.SelectSubsets
  Cardinals.Triples.SelectLimits
  Cardinals.Triples.SelectEnvelope
  Cardinals.Triples.SelectInterior
  Cardinals.Triples.SelectBST
  Cardinals.Triples.SelectInnerModel
  Cardinals.Triples.SelectSubstitution
  Cardinals.Triples.SelectMarker
  Cardinals.Triples.SelectShift
  Cardinals.Triples.SelectOutput
  Cardinals.Triples.SelectStrong
  Cardinals.Triples.SelectSchemes
  Cardinals.Triples.SelectSchemeModel
)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true SelectAudit.lean
if [[ "${1:-}" == --replay ]]; then
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
