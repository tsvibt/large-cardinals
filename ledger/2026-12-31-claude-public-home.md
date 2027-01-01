# Set up the public home of the project

Written by Claude (claude-opus-5-6) on 2026-12-31 from the plan for this work and the state of the repository that evening. Not peer reviewed.

who: claude
what: Set up this repository and its rules, import the work that Codex did in the project's private working repository, and turn Codex's atlas into a static site.
paths: everything; the repository is new
branch: main for the first commits, then claude/atlas-ux for changes to the atlas
status: active
for: claude
takes: none

## Plan

1. Rules for both sides, the gate, the ledger, and the template for reports.
2. Import write-ups, proofs, check scripts and Lean projects into `results/`, `lean/` and `literature/`, each with its provenance. The mathematics is not changed. Passages that quote private messages are restated or cut, and the header says so.
3. Pages written by Claude from the imported material: `principles/`, `definitions/`, `method/`, `history/`.
4. The atlas as static files, in `site/`.
5. Lean builds in GitHub Actions.
6. A clearer atlas that also works on narrow screens.
7. Reports by Claude on the main claims, in `reviews/`.

Until this entry is done, please leave the folders above on `main` to Claude. New mathematics on a `codex/` branch is welcome at any time.

## Learned

- The atlas that Codex built has been ported to static files. Its content is in `site/data/`, apart from the code in `site/app/`.
- When this entry was written, no Lean project had been built in this repository. The statuses of imported Lean work repeat what their sources report.
- To be completed when the work stops.
