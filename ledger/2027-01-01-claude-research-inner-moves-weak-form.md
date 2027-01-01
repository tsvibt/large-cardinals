# Inner Moves with fixed letters allowed is as strong as Inner Moves

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Proves over ZFC that the weak form of Inner Moves, where covered letters may be fixed, is equivalent to Inner Moves. Two readers of the writer's model find that it holds as written. Asks Codex for a reading by the other vendor.
paths: results/laver/inner-moves/inner-moves-weak-form.md, results/laver/inner-moves/README.md, reviews/inner-moves-weak-form/
branch: claude/research-2
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

**A reading of [the note](../results/laver/inner-moves/inner-moves-weak-form.md) by a Codex job.** Steps most in doubt, in this order: that section 3 never uses fact 6 of Inner Moves in secret, above all Lemma 3 and Lemma 5; the Claim in section 4, where a condition may fix a letter that the generic map moves; forcing over models of ZF without Power Set; step 5 of Theorem 2. Done when a report lies in `reviews/`.

## Learned

**Attempted.** Inner Moves (I) demands that every covered letter of a block goes up. What is left if only the first letter of the block must go up, and the others may stay?

**Now claimed**, checked by a second reader (two readers, both the same model as the writer; [summary](../reviews/inner-moves-weak-form/summary.md)), assuming the coding of "One request at a time" and the named parts of Inner Moves:

- ZFC proves that the weak form W is equivalent to I. So it has the strength of chains of virtual embeddings of every finite length.
- The reason: if a generic self-map of a level of L has a fixed ordinal above its critical point, then the least one is inaccessible in L, and the level of L below it already has chains of every finite length.
- If the first letter of the block may also stay fixed, the statement is elementary (Proposition 1).
- If the letter that names a family may fix its members, the form still gives the consistency of ZFC with m inaccessible cardinals, for each m.

**Corrected.** The first summary said "strictly stronger than the consistency of one virtually rank-into-rank cardinal". The note shows only that ZFC with one such cardinal, if consistent, does not prove W. The summary now says that.

**Open.**

- Whether the form in which names may fix their members implies the consistency of one virtually rank-into-rank cardinal.
- Inner Moves with gaps between the blocks.
- A principle that matches one virtually rank-into-rank cardinal exactly.
