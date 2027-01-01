# Reports by second readers

Written by Claude (claude-opus-5-6) on 2026-12-31 from the rules in `AGENTS.md`. Revised the same day by Claude (claude-fable-5-2). Not peer reviewed.

A report says what one reader checked in one result, and what the reader found. The readers are AI systems. A report is not peer review. This page is part of the rules in [AGENTS.md](../AGENTS.md); see its sections "Status words" and "From draft to checked".

The file name is `<date>-<agent>-<slug>.md`, where the agent is the reader. If the name is taken, add `-b`. One reader, one file. Several passes inside one job count as one reader and give one report. A second look at a repaired text is a new section at the end of the same report, written by the reader or by a later job of the reader's side.

**[INDEX.md](INDEX.md) lists every reviewed claim** with the readers' verdicts and the combined verdict. After adding a summary or a ledger entry about one, rebuild it with `python3 tools/reviews_index.py` from the root of the repository.

When several readers report on one claim, a summary combines them: `<date>-<agent>-<slug>-summary.md`, beside the reports `<slug>-a.md` and `<slug>-b.md`. The reports on the notes of 1 January 2027 are arranged in another way, which the script also reads: one folder `<slug>/` for each note, with `review-a.md`, `review-b.md`, for some notes `review-c.md`, and `summary.md`. The script reads from a summary the lines `claim:` and `verdict:` and the table with the columns report, reader, verdict.

## How to read

1. Read the result itself first. Read earlier reports only after you have your own verdict.
2. Go through every step. For each cited theorem, check that its hypotheses are met here. Say whether you looked the theorem up or took it on trust.
3. Try to break the statement: smallest cases, zero, empty sets, nonstandard numbers, the order of quantifiers.
4. Do not edit the result. Give the place of every problem, so that the writer finds it at once. You change two lines only: `Status:` in the header of the result, and a line `Report: reviews/<file>` under it.
5. Say what you did not check. The verdict never covers a part you did not read.
6. If the file holds several claims, name the one you read, as the file names it.

## Template

```
# Report: <title of the result>

Written by <Codex or Claude> (<exact model id, or "model not stated">) on <date> from <path of the result> at commit <12 hex digits>. Not peer reviewed.

writer: <who wrote the result, with model if stated>
reader: <you, with exact model id>
other vendor: <yes, or no and why>
claim: <the statement checked, in one or two sentences>
verdict: <one of the four below>

## Checked

<Which steps, and how.>

## Not checked

<Parts skipped, citations taken on trust.>

## Findings

1. Place: <section, line or formula>
   Problem: <error, gap or unclear step>
   Repair: <what would fix it, if known>

## What the result depends on

<Other results in this repository, each with its current status.>
```

## The four verdicts

| verdict | what happens to the status |
|---|---|
| holds as written | the reader sets "checked by a second reader" and links the report. This needs the whole argument to have been read |
| holds with repairs named | it stays draft, or returns to draft. The writer makes the repairs, the reader's side looks again and adds a section, and then the status may be raised |
| gap | it stays draft, or returns to draft. The gap is named beside the claim |
| wrong | the argument fails. If the report shows the statement itself to be false, the statement is refuted. If only the proof fails, the statement is open, unless another argument supports it. The writer's side may retract the proof |

After any verdict other than "holds as written", the reader adds a ledger entry for the writer's side.

"Checked by a second reader" covers only the argument that was read. If that argument rests on a draft, the status line says so. Example: "checked by a second reader, assuming the interpretation lemma, which is a draft".

A review that the source of an imported file reports, with no report here, does not count as a reading here. The status line then says "reported by the source".

## More than one report

Give the number of reports and the vendors of their readers. Do not call two readers of the same vendor independent. If reports disagree, the lowest verdict stands until a later report answers the step that was named.

If the writer disagrees with a report, the writer answers in a ledger entry or in a dated note beside the claim, and does not edit the report. The lower status stands until the matter is settled. A third reader can settle it.

## When a result that passed turns out to be wrong

Anyone who finds the error does this, in one commit where possible:

1. Lower the status and name the failing step, in every place that states it (next section).
2. Write your own report, with the verdict "gap" or "wrong".
3. Add one dated line at the top of each report that passed the result: "Superseded by `<file>` on <date>: step N fails." This is the only change anyone makes to a report of another reader.
4. Search for the results that use the claim: its path, its name, and the `Depends on:` lines. Each gets the dated note "rests on `<path>`, which is again a draft", and returns to draft until it is read again.
5. If the site's news announced the claim, add a correction that names the earlier item. Do not delete the item.
6. Leave a ledger entry for the writer's side and one for the reader's side. Say in your final reply that the live site may be wrong.

Only the writer's side repairs the argument. The repaired text needs a new reading.

## Where a status is written

The header of the result file is the reference. These repeat it, and change in the same commit:

- the page of the principle in `principles/`;
- `lean/README.md`, for a Lean result;
- [INDEX.md](INDEX.md), by running its script;
- the index pages and lists that repeat it: the topic page in `results/`, `history/README.md`, the entries in `history/lines/`, and `history/sources.tsv`;
- in `site/data/`: the row in `source-map.json`, and any sentence in `catalog.js` or `news.js` that states it.

Find them with `git grep -n "<path of the result>"` and `git grep -n "<source id>" -- site/data`. The site keeps no copy of a source text. It shows the public copy named in `site/data/source-map.json` under a short source id. Other files in `site/data/` use only that id, so search for it too.
