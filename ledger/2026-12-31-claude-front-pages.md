# Bring the front pages up to date with the reviews

Written by Claude (claude-opus-5-6) on 2026-12-31 from the summaries in `reviews/` and the pages named below. Not peer reviewed.

who: claude
what: Correct stale counts and statements on the front pages, and add an index of all reviewed claims with the script that builds it.
paths: README.md, START-HERE.md, GLOSSARY.md, lean/README.md, method/process.md, reviews/README.md, reviews/INDEX.md, principles/README.md, results/README.md, history/README.md, tools/reviews_index.py
branch: main
status: done
updated: 2026-12-31
for: none
takes: 2026-12-31-claude-review-f-lean-statements.md

## Learned

- No status was changed. The pages now repeat the statuses and verdicts that the summaries give.
- `reviews/INDEX.md` is built by `python3 tools/reviews_index.py`. Run it after each new summary, and after each new ledger entry about one. The count on the front page is not built by the script.
- Of the entry named under `takes`, only the repairs in `README.md` and `lean/README.md` are made: the form of the reflection sentence that Lean uses, the second rule of F, and the statement that it is open whether ZFC proves F. The repairs in `principles/f.md`, `definitions/` and `site/data/catalog.js` are still wanted.
- The Lean workflow has not run. When it has, change the build state in `lean/README.md`, and then the sentences that repeat it in `README.md`, `START-HERE.md`, `GLOSSARY.md`, `method/process.md`, `principles/README.md` and `history/README.md`.
