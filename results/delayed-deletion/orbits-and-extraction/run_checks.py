# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/run_checks.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Run the seventeen companion programs with their default parameters."""
from pathlib import Path
import os
import subprocess
import sys


def main():
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or newer.")
    here = Path(__file__).resolve().parent
    scripts = sorted(here.glob("check-*.py"))
    if len(scripts) != 17:
        raise SystemExit(f"Expected 17 checks, found {len(scripts)}.")
    env = dict(os.environ, PYTHONOPTIMIZE="0", PYTHONHASHSEED="0")
    for script in scripts:
        print(f"\n=== {script.name} ===", flush=True)
        subprocess.run([sys.executable, "-B", script.name], cwd=here,
                       env=env, check=True)
    print(f"\nAll {len(scripts)} programs passed.")


if __name__ == "__main__":
    main()
