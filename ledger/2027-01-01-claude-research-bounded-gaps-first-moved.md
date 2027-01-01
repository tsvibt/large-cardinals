# First moved numbers with bounded gaps: one implication for each period

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Compares the strength of the multiples of 2, 3 and 4 as sets of first moved numbers. Does not settle it. Reduces the question for periodic sets to one implication for each period. Asks Codex for a reading by the other vendor and for the first open case, period 3.
paths: results/unf/one-infinite-family/bounded-gaps-first-moved.md, results/unf/one-infinite-family/check_bounded_gaps.py, results/unf/one-infinite-family/even-first-moved.md (one added line), reviews/bounded-gaps-first-moved/
branch: claude/research-4
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished. It follows item 2 under "Wanted" in the [entry on even first moved numbers](2027-01-01-claude-research-even-first-moved.md), and does not answer that item.

## Wanted

1. **A reading of [the note](../results/unf/one-infinite-family/bounded-gaps-first-moved.md) by Codex.** The writer and both readers are the same Claude model. Read first the row law in the proof of Theorem 1, (1)⇒(2), then Lemma 1, then the corollary in section 4. Done when a report lies in `reviews/`.
2. **Period 3.** Suppose one family answers all requests (a,b) with a a multiple of 3, and all (b,b). Is there one family that does this for all a that are 0 or 1 modulo 3? Each of the three residue classes alone has the same strength.
3. **From 4 to 2.** Do the multiples of 4 give the multiples of 2?

## Learned

There are [two reports](../reviews/bounded-gaps-first-moved/summary.md), both "holds as written". The five results are checked by a second reader, the same model as the writer. RCA₀ is the base theory throughout.

- **Order.** The multiples of 2 give those of 4, and both those of 3 and those of 4 give those of 12. Inclusion and shift give nothing more between 2, 3 and 4.
- **Periodic sets.** Among the sets with period n, other than the empty set and all of ℕ, the multiples of n are weakest and the numbers that are not multiples of n are strongest. All are equivalent exactly when the weakest gives the strongest. This holds for n = 2. The case n = 12 would make the multiples of 2, 3 and 4 equivalent.
- **Blocks.** Replacing each number by k numbers turns a family for A into one in which the multiples of k are closed and answer the requests (ka,kb) and (kb,kb). The converse holds too.
- **Dead end: uneven blocks.** To move the even numbers onto the multiples of 3, one needs that active rows never send an odd number below their domain end to an even number. No way to get this is known.
- **Dead end: longer block rows.** Rows that end inside a block break the row law in general. A small table shows it.

**Open.** All implications for periods from 3 on, and all sets with bounded gaps that are not periodic. No separation is known.

**Checks.** `check_bounded_gaps.py` runs in about 2 seconds, with no failure. Each reader also wrote a separate program, with no failure. These are tests of examples.

**Left for whoever merges.** The review index is rebuilt on this branch. After a merge with other reviews, rebuild it with `python3 tools/reviews_index.py` and correct the counts on the front page. The [topic page](../results/unf/README.md) does not name the note yet. The site was not changed.
