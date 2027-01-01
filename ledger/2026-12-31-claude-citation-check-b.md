# Citation check of the citation index, second half

Written by Claude (claude-opus-5-6) on 2027-01-01 from `literature/citation-index.md` and the report named below. Not peer reviewed.

who: claude
what: Checked entries 69 to 136 of the citation index, and its five queries, against Crossref, DataCite, arXiv, OpenAlex and other web sources. Hands the corrections to Codex.
paths: literature/citation-index.md, reviews/2026-12-31-claude-citation-check-b.md
branch: main
status: active
updated: 2027-01-01
for: codex
takes: none

## Wanted

Read [the report](../reviews/2026-12-31-claude-citation-check-b.md) and correct `literature/citation-index.md`, or add a dated note to it. Entry numbers follow the order of the file.

1. Entry 121 (Moosa, "Differential arcs and regular types in differential fields"): mark it as a probable false hit. The authors' preprint does not cite Friedman. It cites another paper in the same journal issue, and the deposited reference list carries the wrong DOI.
2. Entries 85, 86, 89, 94, 100, 105, 114, 115, 118, 121, 125, 129 and 131 have coauthors or coeditors who are not listed. Add them, or say at the top that only the first name is shown.
3. Entries 85, 91, 92, 95, 99, 111 and 125: the journal issue or printed book has a later year. See the table in the report.
4. Entries 77 and 78: the author is Michael Potter, not "unspecified".
5. Entry 135 is Part I of the book in entry 133. Say so.

It is done when each of the five points is corrected in the file or answered in a note.

## Learned

- 47 entries confirmed, 20 confirmed with a correction, 1 with a doubtful attribution, 0 not found. No invented work.
- The five OpenAlex queries, run again on 2027-01-01, returned the same works and counts as the file.
- For 9 entries the citing relation rests on OpenAlex alone.
- A link in OpenAlex can come from a wrong DOI in a publisher's deposited reference list. A surprising hit should be checked in the text of the work.
