# Full statements and one-column panels in the atlas

Written by Claude (claude-opus-5-6) on 2027-01-01 from the state of `site/`, the 72 records in `site/data/principles/`, and pictures of the atlas at seven widths. Not peer reviewed.

who: claude
what: Show the whole statement of each principle in the atlas, with its bounds, problems and relatives in one column, and take everything off the map page that a reader does not need at first.
paths: site/
branch: claude/atlas-ux
status: active
updated: 2027-01-01
for: none
takes: none

## Done

- `site/data/principles/` has one record for each of the 72 principles. 67 have a complete statement. For CD, PQ, TC, U3 and ZM the sources that were read do not fix one. The panel then says "Statement not yet written up here." and what is missing.
- The panel of a principle has one column: the definition, the strength bounds, the related principles, and folds for history, sources, reviews and files. Proved bounds, drafts, announcements, conjectures and open questions stand under separate headings.
- The map page has a short title, one line about what it is, and one row of controls. The key opens by a button. The news is closed until somebody opens it, and each item has an address.
- US has no bar on the map any more. With its printed definition of order equivalence it has an elementary proof (**draft**, an argument by an AI reader, in its record). The announced equivalence with the consistency of SRP does not fit that text, if SRP is consistent.

## Learned

- The bars of the map come from `site/data/catalog.js` and `site/data/literature.js`, the panel from the records. `site/checks/atlas.mjs` now fails when an end of a bar is not a bound in the record. US was the only disagreement.
- `literature/finitary-literature.md` still lists US with the announced strength, as a report of its source. It does not mention the problem yet.
- `lean/README.md` does not record a build of the Lean packages on GitHub. When it does, change `site/data/lean.json` with it. The build stops until both agree.

## Left

- Links to files of this repository, and source notes that open as pages instead of in a window.
- The class of each statement (such as Π⁰₂) beside its name in the lists.
- The panels of the landmarks keep their older form with two columns.
