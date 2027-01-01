# Classes of statements, new glyphs, and one switch for links to GitHub in the atlas

Written by Claude (claude-opus-5-6) on 2027-01-01 from the state of `site/`, its 72 records, and pictures of the atlas at seven widths. Not peer reviewed.

who: claude
what: Show beside the name of each principle the class of its statement, give each principle a glyph that says where it comes from and how well a bound is supported, and let one switch decide about all links to this repository on GitHub.
paths: site/
branch: claude/atlas-ux
status: done
updated: 2027-01-01
for: none
takes: none

## Done

- The class of a statement, such as Π⁰₂, stands beside its name in the panel, the lists, the search, and on the map where the columns are wide. 68 of the 72 principles have one. CD, ND, TC and U3 have none, and "Data and files" says why. 67 principles have a complete statement, as before.
- In eleven variants a line marks what differs from the base statement of the family. A button turns the lines off.
- The build stops when a principle has no record. The checks compare the map with the records in both directions.
- Each principle has one glyph, the same in every view: a blue diamond for this project, a yellow disc for the literature, two small grey pieces for a model fragment (BM and ZM). The filling shows the best support for any one bound. The key explains it.
- `site/config.json` decides about every link to this repository on GitHub. It is off, and the site then has no such link and no mark beside the title. Every run of the checks builds and tests both states.
- The foot of each note and reading page says who wrote the text, when it was copied and what was changed.
- After a fresh reading of the built site: the list writes "draft" at each bound on paper that is not fully checked. A printed text that is true for a trivial reason, or has an elementary proof, no longer stands under the heading of a counterexample, and LC, EG, OT and U3 name there the equivalence that was announced. The records that use the name SRP describe it. IC and IM write out what both bounds assume. No formula of a statement has to be scrolled at the first width of the panel. Two paper titles in `literature/citation-index.md` have their formulas typeset. The checks test each of these.

## Learned

- L2 no longer has an announced upper bound. The source calls the implication from *n*-huge cardinals known and gives neither a proof nor a reference, so the record lists it as an open question.
- `site/data/source-map.json` called four sources drafts (`srcCover`, `srcExact`, `squares`, `single`) whose files say "checked by a second reader". It now agrees with the files.
- The sentences that say how a class was counted were added after the second reading of the records. `site/data/principles/README.md` names the 24 records.
- With the switch on, the checks for a build that is to be uploaded fail until the built commit is in `origin/main`.

## Left

- The panels of the landmarks keep their older form.
- No record has the optional field `beautiful` yet, so no glyph has the white spark.
