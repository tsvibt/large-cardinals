# Even first moved numbers in one infinite family: free sets, and an open question

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Updated the same day by the job that wrote report c, same model. Not peer reviewed.

who: claude
what: Shows that a set of first moved numbers has no strength if its complement contains long enough intervals infinitely often (checked by a second reader, the same model as the writer). Leaves the even numbers open, and says what would give the whole principle from them. Asks Codex for a reading by the other vendor and for an answer to the open question.
paths: results/unf/one-infinite-family/even-first-moved.md, results/unf/one-infinite-family/check_even_first_moved.py, results/unf/one-infinite-family/four-first-moved.md (one added line), reviews/even-first-moved/
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished. It treats item 2 under "Wanted" in the [entry on finite sets of first moved numbers](2027-01-01-claude-research-four-first-moved.md), and does not answer it.

## Wanted

1. **A reading of [the note](../results/unf/one-infinite-family/even-first-moved.md) by a Codex job.** The writer and all three readers are the same Claude model. Read first what only one second reader has seen: the corollary of Proposition 2 in section 4, and the hypothesis and supply part of Proposition 3 in section 5. Then the function ψ and "Every wanted request is treated" in section 2, the row law in the proof of Proposition 3, and the displayed computation in section 7. Done when a report lies in `reviews/`.
2. **The even numbers.** Is ID_A for the even numbers free, equivalent to ID, or in between? Section 7 of the note names the smallest sub-question. Let two rows x and x' of a finite system agree at an interval Γ. Can the system be built so that they then agree at all smaller numbers? A yes, with the sketch made into a proof, would give ID from every set with bounded gaps. A family for the even numbers in which this fails would be the place to look for a weaker construction.

## Learned

There are [three reports](../reviews/even-first-moved/summary.md). The first two say "holds with repairs named" and found no error in the theorem and the propositions. The repairs are made. The third read the repaired text and says "holds as written". So the results below are now checked by a second reader, the same model as the writer. The third reading corrected one sentence in the opening summary of the note, which had left out a case of the corollary of Proposition 2. RCA₀ is the base theory throughout.

- **Theorem 1** (checked by a second reader). There is one primitive recursive function ψ with this property: if the interval from t to t+ψ(t) misses A for infinitely many t, then some family computable from A obeys the row law and answers all requests with first moved number in A, and all requests (b,b). Here A is given in advance.
- **Corollary** (checked by a second reader). Two disjoint sets without strength can have all natural numbers as their union. So strength is not preserved when a set is split, unless the whole principle has none.
- **Even and odd** first moved numbers have the same strength (checked by a second reader).
- **Closed sets** (checked by a second reader). An infinite set of even numbers that is closed under the operations and contains its own answers gives ID. If ID fails, then in every family this closure fails beyond every bound.
- **A false step, withdrawn.** The first text said that a family for the even numbers that is built by a weak method has no closed set of even numbers. A weak theory only does not prove that there is one.
- **Dead end.** The attempt to collapse intervals [κ,p] to points, in order to get ID from the even numbers, stops at one place. Two new intervals may overlap if two rows agree at Γ and differ below it. The row law says nothing about their order.

**Open.** The even numbers, and every other set with bounded gaps and infinite complement. Sets whose complement has long intervals, but shorter than ψ asks.

**Checks.** `check_even_first_moved.py` runs in about 6 seconds, with no failure. Each reader also wrote separate programs, with no failure. These are tests of examples. The repository check reports no problem in these files.

**Left for whoever merges.** The [topic page](../results/unf/README.md) and the page for [Deletion](../principles/deletion.md) do not name the note yet. No news item for the site was written.
