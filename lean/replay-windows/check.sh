#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/lean/check.sh in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: Lean-checked (as the source reports; not rebuilt at import).
# Changes at import: none.
# Not peer reviewed.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake --wfail build Replay
lake env lean -DwarningAsError=true Examples.lean
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean -DwarningAsError=true Audit.lean | tee "$log"
python3 - "$log" <<'PY'
from pathlib import Path
import re, sys
lines = Path(sys.argv[1]).read_text().splitlines()
targets = Path("Audit.lean").read_text().count("#print axioms ")
checks = [re.fullmatch(r"'(.+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", l) for l in lines]
checks = [m for m in checks if m]
if not targets or len(checks) != targets:
    raise SystemExit(f"Missing audit output ({len(checks)} of {targets})")
for m in checks:
    if m[2] is None:
        continue
    unusual = set(m[2].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}
    if unusual:
        raise SystemExit(f"{m[1]} depends on {unusual}")
print(f"{targets} axiom reports checked")
PY
if [[ "${1:-}" == "--replay" ]]; then
  # Each checker task imports a separate environment. Limit peak memory.
  LEAN_NUM_THREADS="${REPLAY_CHECK_THREADS:-1}" lake env leanchecker -v Replay
fi
