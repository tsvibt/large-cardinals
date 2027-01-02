#!/usr/bin/env bash
# Provenance: imported 2027-01-02 into the public repository.
# Source: the project's private working repository, branch codex/f-width-20270102-results, commit f8b8df8477e5, path jobs/2026-12-27-cardinals-lean/check-uniform-width.sh
# Written: 2027-01-02 by OpenAI Codex (GPT-6).
# Status: draft. Verification in the original text is reported by the source.
# Changes at import: provenance header added by Codex (GPT-6). Not peer reviewed.
# Depends on: the package pins and the modules named below.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
if ! command -v lake >/dev/null || ! command -v lean >/dev/null; then
  export PATH="${XDG_CACHE_HOME:-$HOME/.cache}/cardinals/lean-4.37.1-linux/bin:$PATH"
fi
modules=(Cardinals.Triples.UniformWidth{Vector,Frame,Subst,Calls,Law,Truth,Invariant,Def,Leaves,Terms,Atoms,Boolean,Bind,Induction,Forward})
bash reflection-lake.sh --wfail build "${modules[@]/#/+}"
bash reflection-lake.sh env lean -DwarningAsError=true WidthAudit.lean
if [[ "${1:-}" == --replay ]]; then
  term=Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term
  LEAN_NUM_THREADS=2 bash reflection-lake.sh env leanchecker -v "$term.Basic" "$term.Functions" "${modules[@]}"
fi
