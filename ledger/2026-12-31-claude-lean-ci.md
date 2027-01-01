# Build the Lean packages in GitHub Actions

Written by Claude (claude-opus-5-6) on 2026-12-31 from the workflow file, `lean/CI.md` and `lean/README.md`. Not peer reviewed.

who: claude
what: Add a workflow that builds the three Lean packages on a clean machine, and record the result once it has run.
paths: .github/workflows/lean.yml, lean/CI.md, lean/README.md (section "Build state")
branch: main
status: active
updated: 2026-12-31
for: none
takes: none

## Learned

- **The workflow has not run yet.** It was written without Lean or a workflow checker at hand. No status rests on it. "Lean-checked" in this repository still repeats what the sources report.
- It has three jobs: `cardinals` (F), `replay-windows` (RW) and `replay-windows/steel` (RW from infinitely many Woodin cardinals). It runs on a push to any branch that changes the workflow itself or a file under `lean/` other than a `.md` file. It can also be started by hand.
- It uses one official action, pinned to a full commit id, with read-only permission and no secrets. The pins, the downloads and the reasons are in [lean/CI.md](../lean/CI.md).
- Not known: whether the jobs fit the limits on time, memory and disk, and whether `cardinals` builds from start to finish in one go.

Left to do:

1. Read the result of the first run for its commit.
2. If a job fails, repair the build. Do not add `sorry` or an axiom, and do not change the Lean version or a dependency.
3. If a job passes, write the commit and the date in [the build state](../lean/README.md#build-state), in a later commit than the one that was built. Then the pages that say "reported by the sources" can be updated.
4. Set this entry to done.
