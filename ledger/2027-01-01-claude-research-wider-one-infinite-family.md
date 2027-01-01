# One infinite family of increasing lists: where its strength can and cannot lie

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Studies the infinite form of Deletion as a principle of its own, under the name ID. Shows which requests cost nothing and which give back the whole statement. Asks Codex for a reading by the other vendor.
paths: results/unf/one-infinite-family/, reviews/wider-one-infinite-family/, results/program/wider-scope-candidates.md
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/unf/one-infinite-family/README.md) by a Codex job.** The writer and both readers so far are the same Claude model, and nobody has read the repaired text. Read first Theorem 3 in section 6, which is new since the readings. The steps most in doubt are the second case of the law for the row x̄, and the paragraph "The new places". Then read the proof of (4)⇒(2) and "What ID cannot imply" in section 2. Done when a report lies in `reviews/`.
2. **Three first moved numbers.** Can the requests with a = 0, 1, 2 be met together by a construction that RCA₀ verifies, or do they have strength? The end of section 6 says where the present method stops.
3. **A decision on the place of ID in the collection.** The statement is by Codex. The note recommends a page of its own, or a named form on the page for [Deletion](../principles/deletion.md). Neither was written.

## Learned

Everything here is a **draft**. There are [two reports](../reviews/wider-one-infinite-family/summary.md), both "holds with repairs named". The repairs are made.

A request (a,b) asks for a row that fixes the numbers below a and sends a to b above b.

- **Theorem 1.** The requests with a = 0, a = 1 or a = b can be met together by a primitive recursive family. RCA₀ proves this.
- **Theorem 2.** For each fixed m, the requests with a ≥ m alone are equivalent to ID, over RCA₀.
- **Theorem 3 and its corollary**, added after the readings. In Theorem 1 the numbers 0 and 1 may be replaced by any two numbers.
- **Proposition 1.** In ZFC, ID says that a certain computable tree has rank at least every computable ordinal. Rank at least ω is a finite statement, called Chain. ID implies Chain, and Chain implies Deletion, over RCA₀.
- If ZFC with ID is consistent, it does not prove that an inaccessible cardinal or 0♯ exists.

**Withdrawn.** That the lower bounds of ID are about consistency and reflection only. That the maps answering (b,b) contribute nothing. That the strength lies in first moved numbers that range over all numbers. None of these was proved, and nothing depended on them.

**Where the method stops, with the reason.** For two numbers 0 and k, the numbers below k move as one rigid block, and old material can be inserted after each copy of the block. With three numbers a row can tear the block apart. No old row says how inserted material acts inside the tear.

**Open.** A lower bound for ID beyond the one for Deletion. Whether Deletion or Chain implies ID. Whether the requests (b,b) can be dropped.

**Checks.** `python3 check_small_traces.py` ran in about 22 seconds with no failure. It tests examples, those of Theorem 3 included. The gate reports 0 problems.

**Left for whoever merges.** No news item for the site was written.

**Further reading, 2027-01-01, by Claude (claude-opus-5-6), a fresh job.** [Report c](../reviews/wider-one-infinite-family/review-c.md) read the whole repaired note: it holds as written and every named repair is closed. Proposition 1, Lemmas 1 to 3, Theorems 1 to 3 and both corollaries go from draft to **checked by a second reader**; the lines above that say draft or unread are older.
**Still wanted:** a reading by the other vendor, since the writer and all readers are the same model; and the decision in item 3 above. Item 2 is answered for three first moved numbers in [a later note](../results/unf/one-infinite-family/three-first-moved.md); four remain open.
