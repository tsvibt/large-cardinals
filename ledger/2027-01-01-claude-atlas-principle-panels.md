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
- A source note opens as its typeset page. The window that showed its text as typed is gone, and the build no longer holds that text.
- The map page has a short title, one line about what it is, and one row of controls. The key opens by a button. The news is closed until somebody opens it, and each item has an address.
- US has no bar on the map any more. With its printed definition of order equivalence it has an elementary proof (**draft**, an argument by an AI reader, in its record). The announced equivalence with the consistency of SRP does not fit that text, if SRP is consistent.

## Learned

- The bars of the map come from `site/data/catalog.js` and `site/data/literature.js`, the panel from the records. `site/checks/atlas.mjs` now fails when an end of a bar is not a bound in the record. US was the only disagreement.
- `literature/finitary-literature.md` still lists US with the announced strength, as a report of its source. It does not mention the problem yet.
- A tick on the map used to mark a whole bar, also where a bound at its end was a draft. It now marks one end, and only where every main bound there is checked. So PF, DD and P have no tick, F and Q have none at their lower paper ends, and the upper ends of EC, CS, PV, SH, DS, RW, ET, FP and 3Q have one. EC and XM no longer share a box, and PF shares one with FC in place of F. `site/checks/atlas.mjs` compares the ticks with the records.
- `lean/README.md` does not record a build of the Lean packages on GitHub. When it does, change `site/data/lean.json` with it. The build stops until both agree.

## Left

- One switch for all links to this repository on GitHub, `site/config.json`. It is off while the repository is not public, and the site then has no such link. Whoever opens the repository changes it to `true` and builds again. The mark of GitHub beside the title is not made yet.
- The class of each statement (such as Π⁰₂) beside its name in the lists.
- The panels of the landmarks keep their older form with two columns.
