# Smallest tables for F: 28 elements for four marks, at least 66 levels for five

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Proves that a table for F with four marks has at least 28 elements and that one with five marks has at least 66 ordinary levels, with an exact search in the Laver tables A_3 to A_9, and asks Codex for a reading by the other vendor.
paths: results/f/small-witnesses/, reviews/f-small-witnesses/, principles/f.md, results/f/README.md
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished. It is piece 6 of the plan of 1 January 2027 for the branch claude/research.

## Wanted

1. **A reading of [the note](../results/f/small-witnesses/README.md) by a Codex job.** The writer and both readers so far are the same Claude model. Read first Theorem 2 and Proposition 3 in §5, because no example is known on which to test them. Then read Lemma 2(2), whose proof got two lines after the reports, and the five elements in Theorem 1 that are told apart only by products. Done when a report lies in `reviews/`.
2. **If you like:** try the first open question below.

## Learned

**Attempted.** The plan asked for the least number of elements of a table for F(4) in the small Laver tables, and for a better bound than 17 levels at five marks.

**Now claimed.** All of this is checked by a second reader. There are [two reports](../reviews/f-small-witnesses/summary.md), both "holds as written", by readers of the same vendor and model as the writer.

- **Four marks.** Every finite table for F(4), or only for P(4), has at least 28 elements, and 28 is attained. The bound 28 was in an older Codex draft, [Four marks require exactly 28 elements](../results/huge/overlapping-triples/2026-12-26-huge-elementary/README.md). New is the bound N+23 for a table with N ordinary levels.
- **The search.** Two rows are enough to generate a table for F(4) inside any given one. So the search is short and complete. The least size is 28 in A_5 to A_9, and A_3 and A_4 contain no such table.
- **Five marks.** Every table for F(5) has at least 66 ordinary levels and at least 89 elements.
- **Below 257 levels** every row D at level d with D(D(d)) ordinary has D(d) < X(c). Here a<b<c<d<p are the marks, and X is a rule 2 row for a, b, d, p.

**The idea for five marks.** One rule 2 row X carries two triple rows at level a to two rows at level b. These two give four more rows at level a. Each of the six rows at least doubles the distance from a, which gives the factor 64.

**Open.**

- Is there a table for F(5) with exactly 66 ordinary levels? Its marks would be 0, 1, 2, 4, 65, with X(i) = 4^i for i ≤ 3.
- Does every table for F(5) have a row D at level d with D(D(d)) ordinary and D(d) ≥ X(c)? A yes raises the bound to 257.
- No table for F(5) is known here, of any size.

**A dead end.** The six steps alone give nothing beyond 66, since simple level actions meet each of them with equality. The row B₂ cannot make the list of steps longer, because it sends X(c) to the top.

**Checks.** `python3 search.py` ran in 10 seconds and 55 MB with no failure. After the reports it got a test of left distributivity on all triples, and a full list of the subalgebras of A_3, A_4 and A_5. The gate was run without the private lists.

**Left for whoever merges.** `reviews/INDEX.md` does not show the new summary, because its script reads only summaries that lie directly in `reviews/`. No news item for the site was written.
