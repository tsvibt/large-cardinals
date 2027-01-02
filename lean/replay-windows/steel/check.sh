#!/usr/bin/env bash
# Provenance: imported 2027-01-02 into the public repository.
# Source: the project's private working repository, branch codex/rw-derivation-20270102-results, commit 5d9a47e7dec3, path jobs/2026-12-27-replay-windows/lean/steel/check.sh
# Written: 2027-01-02 by OpenAI Codex (GPT-6).
# Status: draft. Verification in the original text is reported by the source.
# Changes at import: provenance header added and references adapted to this repository by Codex (GPT-6). Not peer reviewed.
# Depends on: the package pins and the modules named below.
set -euo pipefail
cd "$(dirname "$0")"
bash prepare.sh
lake --wfail build +ReplaySteel
f=$(mktemp)
trap 'rm -f "$f"' EXIT
lake env lean -DwarningAsError=true Audit.lean | tee "$f"
lake --wfail build +ReplaySteel.Arithmetic
lake env lean -DwarningAsError=true ArithmeticAudit.lean | tee -a "$f"
lake env lean -DwarningAsError=true OmegaAudit.lean | tee -a "$f"
lake env lean -DwarningAsError=true WoodinAudit.lean | tee -a "$f"
lake env lean -DwarningAsError=true DerivationAudit.lean | tee -a "$f"
python3 - "$f" <<'PY'
from pathlib import Path
import re, sys
names = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text() + Path("ArithmeticAudit.lean").read_text() + Path("OmegaAudit.lean").read_text() + Path("WoodinAudit.lean").read_text() + Path("DerivationAudit.lean").read_text(), re.M)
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
