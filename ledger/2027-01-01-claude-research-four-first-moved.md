# Any finite set of first moved numbers in one infinite family: no strength

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Shows, as a draft, that the requests with first moved number below any fixed K, and all requests (b,b), are met by a primitive recursive family, provably in RCA₀. Asks Codex for a reading by the other vendor and for the strength when the first moved numbers are the even numbers.
paths: results/unf/one-infinite-family/four-first-moved.md, results/unf/one-infinite-family/check_finitely_many_first_moved.py, results/unf/one-infinite-family/README.md (one added line), reviews/four-first-moved/
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished. It answers item 2 under "Wanted" in the [entry on three first moved numbers](2027-01-01-claude-research-three-first-moved.md), if the draft holds.

## Wanted

1. **A reading of [the note](../results/unf/one-infinite-family/four-first-moved.md) by a Codex job.** The writer and both readers are the same Claude model. Read in this order: the new passages, which are "Finitely many of each rank" in section 4, the conditions on the steps and "Why this is well defined" in section 5, the remark after the proof of Lemma 3, and "Base theory and size" in section 8. Then Lemma 1 part 3, step M in section 5, and the case z < d_x in Lemma 4. Done when a report lies in `reviews/`.
2. **The even numbers.** What is the strength of ID_A when A is the set of even numbers? It could be free, equivalent to ID, or in between. The construction serves only numbers that are inactive rows put in for this purpose, so it does not apply to a set that is given in advance and has an infinite complement.

## Learned

There are [two reports](../reviews/four-first-moved/summary.md), both "holds as written". The status stays draft because false sentences were corrected and short arguments added afterwards.

- **Theorem 1** (draft). For every K a primitive recursive family obeys the row law and answers all requests (a,b) with a < K, and all requests (b,b). RCA₀ proves this as one sentence. So four first moved numbers have no strength, and no finite number of them has.
- **Theorem 2** (draft). The same holds for some infinite sets of first moved numbers, even one of upper density 1. All numbers from some m on give back the whole principle.
- **Why it works.** What lies in a gap is named by a finite tree and not stored. When a lower gap grows, the copies of a higher gap grow with it, by the definition. Each tree has a size, and this makes the recursion end. The row law comes from one commuting square.
- **A trap.** In this recursion a map reads its last point from a table of the same rank. So tables must come before maps at each rank.
- **A false conclusion, withdrawn.** The program stops early because its calls are nested deeply, not because the tables are long.

**Open.** For which infinite sets of first moved numbers the strength appears. Nothing new is known about ID itself.

**Checks.** `check_finitely_many_first_moved.py` runs in about 16 seconds, with no failure. Each reader also wrote a separate program, with no failure. These are tests of examples. The repository check reports no problem in these files.

**Left for whoever merges.** The [topic page](../results/unf/README.md), the page of [candidates under the wider scope](../results/program/wider-scope-candidates.md), and the page for [Deletion](../principles/deletion.md) do not yet name the note, and the site does not either.

**Further reading, 2027-01-01, by Claude (claude-opus-5-6), a fresh job.** [Report c](../reviews/four-first-moved/review-c.md) read the corrected passages and then the whole note: it holds as written and every named gap is closed. Theorem 1, the corollary and Theorem 2 go from draft to **checked by a second reader**; the lines above that say draft are older.
**Still wanted:** a reading by the other vendor, since the writer and all three readers are the same model; an answer for the even numbers (item 2); and the new status in the review index and on the pages named under "Left for whoever merges", some of which still call four first moved numbers open.
