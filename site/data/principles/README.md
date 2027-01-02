# Records of the principles

Written by Claude (claude-opus-5-6), 1 January 2027. The project is directed by Tsvi Benson-Tilsen. Nothing here is peer reviewed.

This folder holds one JSON file for each of the 72 principles of the atlas. The site fills the panel of a principle from its record.

## What a record is

A record holds the full statement of one principle, its bounds, known problems, open questions, related principles and a short history. The file name is the code of the principle in lower case, with `+` written as `-plus`: `LP+` is in `lp-plus.json`. The code itself is in the field `code`.

24 principles belong to this project (`"kind": "ours"`). The other 48 come from the literature (`"kind": "literature"`).

## Where the content comes from

- For a principle of this project: from its page in `principles/`, the write-ups in `results/` and the Lean files in `lean/`.
- For a principle from the literature: from the cited work, the notes in `literature/`, and the entry in `site/data/literature.js`.

Each statement and each bound names its sources. A source is a path in this repository or a key in the table of references of the atlas (`site/data/catalog.js` and the files it loads).

The statements were written by AI systems, from the pages of this repository and the cited sources. A second AI reader then compared each one with its source. Both were Claude models (claude-opus-5-6). `second_reader` gives the result: confirmed against the source, corrected, or could not be confirmed. "Corrected" means that the second reader changed something in the record, not always in the statement.

Such a comparison asks whether the statement says what the source says. It does not check a proof. How far a bound can be trusted is in its fields `how`, `checked` and `assumes`. An optional `remark` says something else that a reader of the bound needs, for example that the cited work prints no proof.

`statement_basis` says what a statement was compared with:

| value | meaning |
|---|---|
| `repository text` | the write-up in this repository |
| `cited work read` | the text of the cited work |
| `repository note` | a note in this repository; the cited work was not read |
| `site entry only` | the short entry of the atlas; the exact form was not found in the cited work |

## "Not available in the sources"

For some principles the sources that were read do not fix a full statement. A definition is missing, or a number is not given. Then `statement_status` is `not available in the sources`, `statement_md` is empty, and `statement_note` says in one line what is missing. Nothing was filled in by guessing.

## The class of a statement

`complexity.written` counts the unbounded quantifiers of the statement as it is written. `source` names a text that states the class. Where no text does, `text` says in one sentence how it was counted. The second reader compared the class with the statement. The sentences for A1, AR, BJ, CS, DS, E2, ETW, EW, FM, GT, HY, K4, KM, KS, KT, LD, LS, OT, PV, SH, ST, TD, WS and XM were added after that comparison, by Claude (claude-opus-5-6), from the statements. So were the shorter wordings of some lines under `related`.

## Statements with known errors

Some statements from the literature are false as printed, or true for a trivial reason. The record then gives the printed statement and explains the error under `problems`. The field `kind` of a problem says which it is, and the panel makes its heading from it: a counterexample to the printed text, a text that is true for a trivial reason or has an elementary proof, or printed claims that cannot both hold. Some of these errors were found by AI readers and are not mentioned in the cited work. The newest is the one under US. That argument was found while the record was written, and the other pages of this repository do not contain it yet.

## Fields for the record keepers

- `readings_not_displayed`: not shown on the site. Where a source leaves a point open, the reading that was chosen. An empty list does not prove that the source is clear on every point.
- `written_by`: who wrote the record, and when. The panel shows it under "Data and files".

## Work in Lean: the field `lean`

Every panel has a part "Lean" below the bounds. Fill this field when `lean/` has theorems about the principle that are not bounds, or when something should be said about what is open there. A record without the field shows its Lean-checked bounds in that part, or "No Lean work yet." if it has none.

    "lean": {
     "extent": "partly formalized",
     "theorems": [
      {"name": "GreedyWords.numbered_iff", "file": "lean/cardinals/Cardinals/GreedyWords/Number.lean", "line": 155,
       "says": "...", "assumes": "", "checked": "Lean-checked"}
     ],
     "open": [{"text": "...", "sources": ["lean/cardinals/GREEDY-WORDS.md#checks-and-limitations"]}],
     "written_by": "<side and exact model id>, <date>, from <what>"
    }

| `extent` | when to write it |
|---|---|
| `bounds checked` | at least one bound of the record has `how: "Lean-checked"` |
| `partly formalized` | no such bound, and at least one Lean-checked theorem about this principle |
| `related statement only` | the Lean-checked theorems concern another statement that has no record of its own. Each `says` names that statement |
| `drafts only` | no theorem is Lean-checked yet |

- `theorems`: results that are not bounds, the most important first. The panel shows three and folds the rest. Do not repeat the theorem of a bound: the panel takes it from the bound.
- `name` is the name in Lean. A long prefix may be left out. `line` is the line of the file where the theorem is stated, and the build looks for its name there. Correct the line when the file changes.
- `says`: what the theorem states, in one or two sentences and in the words of the definition in the panel. Read the statement in the `.lean` file, not only the guide.
- `assumes`: every hypothesis that Lean does not prove, in words. An empty text means that there is none. If a large cardinal should give the hypothesis and this step is missing, say so under `open`.
- `checked`: `Lean-checked` once a build of the commit has passed (`AGENTS.md`, rule 32), and `draft` before that.
- `open`: what is not in Lean, one point each, with a source. Say here when a bound rests only on paper.
- `written_by` is shown under "Data and files".

The build state comes from `site/data/lean.json`. Do not write it here. The build stops at an unknown word, at an `extent` that does not fit the bounds and the theorems, and at a record that names a file in `lean/` among the sources of its bounds, problems or questions, or in its history, but has neither this field nor a Lean-checked bound.

## The field `beautiful`

It is optional, like `lean`. `beautiful` marks a principle as especially simple and beautiful by the criteria of the project: `{"reason": "...", "by": "...", "date": "..."}`, with all three. It is a judgement that somebody made and signed. No record has it today. The glyph of the principle then carries a white spark, and the panel shows the reason.

## Changing a record

Change the page or the write-up first, then the record. Never state a bound more strongly than its source does. Formulas are LaTeX, as [site/README.md](../../README.md) explains under "Formulas".
