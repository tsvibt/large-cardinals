#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/check-tuples.sh in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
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
modules=(Cardinals.Triples.SyntaxPrimitive Cardinals.Triples.TupleLookup Cardinals.Triples.TupleMap Cardinals.Triples.TupleDomain Cardinals.Triples.TupleFrames Cardinals.Triples.TupleContext Cardinals.Triples.TupleTerms Cardinals.Triples.TuplePull Cardinals.Triples.TupleTables Cardinals.Triples.TupleFields Cardinals.Triples.TupleAtoms Cardinals.Triples.TuplePrimitives Cardinals.Triples.TupleLiterals Cardinals.Triples.TupleTrial Cardinals.Triples.TupleFill Cardinals.Triples.TupleGround Cardinals.Triples.TupleNumeric Cardinals.Triples.TupleRealize Cardinals.Triples.TupleRows Cardinals.Triples.TupleFilter Cardinals.Triples.TupleChecked Cardinals.Triples.TupleSpine Cardinals.Triples.TupleEligible Cardinals.Triples.TupleQualified Cardinals.Triples.TupleZero Cardinals.Triples.TupleSubstitute Cardinals.Triples.TuplePredecessor Cardinals.Triples.TupleArithmetic)
bash reflection-lake.sh --wfail build "${modules[@]}"
bash reflection-lake.sh env lean -DwarningAsError=true TupleAudit.lean
if [[ "${1:-}" == --replay ]]; then
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v "${modules[@]}"
fi
