#!/usr/bin/env bash
# Provenance: imported 2027-01-02 into the public repository.
# Source: the project's private working repository, branch codex/rw-woodin-transfer-20270102-results, commit 200dc5378f27, path jobs/2026-12-27-replay-windows/lean/steel/prepare.sh
# Written: 2027-01-02 by OpenAI Codex (GPT-6).
# Status: draft. Verification in the original text is reported by the source.
# Changes at import: provenance header added by Codex (GPT-6). Not peer reviewed.
# Depends on: the package pins and the modules named below.
# Lean 4.37.0-rc1 resolves xy.trans on List.Subset to an unrelated theorem.
# Build the parent file with just this proof term expanded, inside Steel.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake/compat/Replay
sed 's/(xy.trans yz).trans (List.subset_append_left _ _)/(fun {_} he => List.subset_append_left _ _ (yz (xy he)))/' \
  ../Replay/RefLines.lean > .lake/compat/Replay/RefLines.lean
