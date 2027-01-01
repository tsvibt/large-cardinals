#!/usr/bin/env bash
# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/lean/steel/check.sh in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: Lean-checked (as the source reports; not rebuilt at import).
# Changes at import: 2 file names updated.
# Not peer reviewed.
set -euo pipefail
cd "$(dirname "$0")"
lake --wfail build +ReplaySteel
f=$(mktemp)
trap 'rm -f "$f"' EXIT
lake env lean -DwarningAsError=true Audit.lean | tee "$f"
lake --wfail build +ReplaySteel.Arithmetic
lake env lean -DwarningAsError=true ArithmeticAudit.lean | tee -a "$f"
python3 - "$f" <<'PY'
from pathlib import Path
import re, sys
names = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text() + Path("ArithmeticAudit.lean").read_text(), re.M)
rows = re.findall(r"^'(.+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)$", Path(sys.argv[1]).read_text(), re.M)
if not names or sorted(names) != sorted(n for n,_ in rows):
    raise SystemExit("incomplete axiom audit")
for name, deps in rows:
    extra = set(deps.split(", ")) - {"", "Classical.choice", "Quot.sound", "propext"}
    if extra:
        raise SystemExit(f"{name} uses {extra}")
print(f"{len(names)} axiom reports checked")
PY
LEAN_NUM_THREADS="${REPLAY_CHECK_THREADS:-1}" lake env leanchecker -v ReplaySteel
