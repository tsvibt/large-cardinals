#!/usr/bin/env bash
# Provenance: imported 2027-01-02 into the public repository.
# Source: the project's private working repository, branch codex/f-all-bounds-20270102-results, commit 7c8de6452b05, path jobs/2026-12-27-cardinals-lean/check-mahlo.sh
# Written: 2027-01-02 by OpenAI Codex (GPT-6).
# Status: draft. Verification in the original text is reported by the source.
# Changes at import: provenance header added by Codex (GPT-6). Not peer reviewed.
# Depends on: the package pins and the modules named below.
# Same toolchain and dependency setup as check.sh. Run after check.sh.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
cached="${XDG_CACHE_HOME:-$HOME/.cache}/cardinals/lean-4.37.1-linux/bin"
if ! command -v lake >/dev/null || ! command -v lean >/dev/null; then
  export PATH="$cached:$PATH"
fi
modules=(
  Cardinals.Triples.OrdinalRun
  Cardinals.Triples.Catalogue
  Cardinals.Triples.RunAbsolutePairs
  Cardinals.Triples.RunAbsoluteFunctions
  Cardinals.Triples.RunAbsolute
  Cardinals.Triples.OrdinalRunCoherence
  Cardinals.Triples.OrdinalRunTotal
  Cardinals.Triples.CatalogueTransfer
  Cardinals.Triples.OrdinalBox
  Cardinals.Triples.SequenceOrder
  Cardinals.Triples.SequenceOrderClub
  Cardinals.Triples.SequenceOrderRun
  Cardinals.Triples.CatalogueClosure
  Cardinals.Triples.ConstructOp
  Cardinals.Triples.ConstructBasic
  Cardinals.Triples.ConstructOps
  Cardinals.Triples.ConstructProgram
  Cardinals.Triples.ConstructClosure
  Cardinals.Triples.ConstructHeredity
  Cardinals.Triples.ConstructHeredityBasic
  Cardinals.Triples.ConstructPermuteSets
  Cardinals.Triples.ConstructPermuteMaps
  Cardinals.Triples.ConstructPermute
  Cardinals.Triples.ConstructPermuteHeredity
  Cardinals.Triples.ConstructClass
  Cardinals.Triples.ConstructBound
  Cardinals.Triples.ConstructIdentity
  Cardinals.Triples.ConstructFilterSets
  Cardinals.Triples.ConstructFilterMaps
  Cardinals.Triples.ConstructFilter
  Cardinals.Triples.ConstructFilterHeredity
  Cardinals.Triples.ConstructGraph
  Cardinals.Triples.ConstructSemantics
  Cardinals.Triples.ConstructQuantifier
  Cardinals.Triples.ConstructSelection
  Cardinals.Triples.ConstructWorldSub
  Cardinals.Triples.ConstructWorldBST
  Cardinals.Triples.ConstructChoiceGraph
  Cardinals.Triples.ConstructChoice
  Cardinals.Triples.ConstructWorldChoice
  Cardinals.Triples.SequenceReflectionWorld
  Cardinals.Triples.SequenceReflectionGraph
  Cardinals.Triples.SequenceTransfer
  Cardinals.Triples.SequenceTransferSupport
  Cardinals.Triples.SequenceTransferClub
  Cardinals.Triples.SequenceTransferRun
  Cardinals.Triples.SequenceReflection
  Cardinals.Triples.SequenceReflectionMahlo
  Cardinals.Triples.SequenceReflectionInner
  Cardinals.Triples.SequenceReflectionCatalogue
  Cardinals.Triples.SequenceReflectionAmbient
  Cardinals.Triples.SequenceReflectionLower
  Cardinals.Triples.ConstructUniverse
  Cardinals.Triples.ConstructWorldSchemes
  Cardinals.Triples.ConstructZFC
  Cardinals.Triples.ConstructArithmeticRec
  Cardinals.Triples.ConstructArithmetic
  Cardinals.Triples.ConstructLower
  Cardinals.Triples.SequenceStrong
  Cardinals.Triples.SequenceStrongSat
  Cardinals.Triples.SequenceStrongTransfer
  Cardinals.Triples.SequenceStrongAssertion
  Cardinals.Triples.SequenceStrongInner
  Cardinals.Triples.SequenceStrongCatalogue
  Cardinals.Triples.ConstructStrong
  Cardinals.Triples.ConstructNumerals
  Cardinals.Triples.ConstructGuard
  Cardinals.Triples.ConstructReadback
  Cardinals.Triples.ConstructInstances
  Cardinals.Triples.ConstructClosureTest
  Cardinals.Triples.ConstructProof
  Cardinals.Triples.ConstructInternal
  Cardinals.Triples.ConstructFinite
  Cardinals.Triples.ConstructStacks
  Cardinals.Triples.ConstructProject
  Cardinals.Triples.ConstructInduction
  Cardinals.Triples.ConstructLeast
  Cardinals.Triples.ConstructCollect
  Cardinals.Triples.ConstructPack
  Cardinals.Triples.ConstructDecode
  Cardinals.Triples.ConstructPackedTruth
  Cardinals.Triples.ConstructEnumeration
  Cardinals.Triples.SecondTower
  Cardinals.Triples.SecondTransfer
  Cardinals.Triples.SecondReflection
  Cardinals.Triples.SecondThrough
  Cardinals.Triples.SecondInner
  Cardinals.Triples.ConstructSecond
  Cardinals.Triples.SecondInternal
  Cardinals.Triples.DiagonalTransfer
  Cardinals.Triples.DiagonalTower
  Cardinals.Triples.StageReflection
  Cardinals.Triples.StageInner
  Cardinals.Triples.ConstructStage
  Cardinals.Triples.StageInternal
  Cardinals.Triples.StageUnion
  Cardinals.Triples.StageUnionInternal
  Cardinals.Triples.StageUnionCodes
  Cardinals.Triples.StageUnionCut
  Cardinals.Triples.StageUnionReduction
  Cardinals.Triples.StageSupport
  Cardinals.Triples.StageSupportTwins
  Cardinals.Triples.StageSupportTransfer
  Cardinals.Triples.StageSupportInner
  Cardinals.Triples.StageBoundsSyntax
  Cardinals.Triples.StageBoundsTruth
  Cardinals.Triples.StageBoundsRead
  Cardinals.Triples.StageBoundsInduction
  Cardinals.Triples.StageBounds
)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true MahloAudit.lean
if [[ "${1:-}" == --replay ]]; then
  # Avoid overlapping the large support and bounded truth replays.
  LEAN_NUM_THREADS=1 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
