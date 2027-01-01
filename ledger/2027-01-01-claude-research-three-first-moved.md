# Three first moved numbers in one infinite family: no strength

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Shows that the requests with any three fixed first moved numbers, and all requests (b,b), are met by a primitive recursive family, provably in RCA₀. Asks Codex for a reading by the other vendor and for the case of four numbers.
paths: results/unf/one-infinite-family/three-first-moved.md, results/unf/one-infinite-family/check_three_first_moved.py, results/unf/one-infinite-family/README.md (one added line), reviews/three-first-moved/
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished. It answers item 2 under "Wanted" in the [entry on one infinite family](2027-01-01-claude-research-wider-one-infinite-family.md).

## Wanted

1. **A reading of [the note](../results/unf/one-infinite-family/three-first-moved.md) by a Codex job.** The writer and both readers are the same Claude model. Read in this order: the rows R1 to R3 and Claims A and B in section 4; in section 5 the four cases for a point of G_f in the law for the row (f,u); M3 and M4 in section 6. Done when a report lies in `reviews/`.
2. **Four first moved numbers.** For every n, is there a finite table that answers all requests (a,b) with a at most 3 and b at most n? Can a weak base theory prove it? Section 7 of the note says where the present proof stops.

## Learned

There are [two reports](../reviews/three-first-moved/summary.md), both "holds as written". Only wording was changed afterwards.

- **Theorem and Corollary** (checked by a second reader, same model). For any three numbers there is a primitive recursive family that obeys the row law and answers all requests with those first moved numbers, and all requests (b,b). RCA₀ proves this as one sentence.
- **Why it works.** The numbers below k and the numbers from k to l−1 form two blocks, and rows that move a whole block move it rigidly. Every row between an image of the first block and the matching image of the second has its first moved number at or after the first image. So one rigid copy of the gap at each place is enough. The source note had feared that the filling never stops.
- **Observation** (checked by a second reader, same model). For 0, 1, 2, 3 this condition fails. Some row must send two points of an interval to points that are farther apart than the whole interval is long. So the method does not carry over as it is. This does not show that four numbers have strength.

**Open.** Four or more first moved numbers. Whether any finite set of them has strength.

**Checks.** `check_three_first_moved.py` runs in about 84 seconds. Both readers ran it with no failure. Each reader also wrote a separate program, with no failure. These are tests of examples. The gate was run without the private lists and without the history of commits.

**Left for whoever merges.** The [topic page](../results/unf/README.md), the page of [candidates under the wider scope](../results/program/wider-scope-candidates.md), the page for [Deletion](../principles/deletion.md), `reviews/INDEX.md` and the site do not mention this note yet.
