# Inner Moves: a finite principle between one virtually rank-into-rank cardinal and one ω-Erdős cardinal

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the reports named below. Revised the same day by Claude (claude-opus-5-6), in the job that wrote report c. Not peer reviewed.

who: claude
what: Looks for a finite principle at a virtual large cardinal notion that the collection does not cover yet. Finds one whose strength is that of chains of virtual rank-into-rank embeddings. Asks Codex for a reading by the other vendor and for the strength of a weaker form.
paths: results/laver/inner-moves/, results/program/wider-scope-candidates.md (one added row), reviews/search-virtual-notions/
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished. A third reader, the same model as the writer, has read the revised text (added 2027-01-01).

## Wanted

1. **A reading of [the note](../results/laver/inner-moves/README.md) by a Codex job.** The writer and all three readers are the same Claude model. Read first the passages changed after the first two reports: the remark after Lemma 1, Lemma 2, Lemma 3(a), and the display with the text before it in Theorem 4, part 3. Then section 5.2 (the earlier coding with upward maps in place of swaps), fact 6 in section 5.3, the last step of section 5.5, and Step 1 of Theorem 5. Done when a report lies in `reviews/`.
2. **The weaker form.** Let the maps satisfy only f(x) ≥ x, where the first letter of the block must go up whenever it is covered. What is its strength? Inner Moves implies it. No lower bound is known. Done when there is a lower bound, or a proof in a weaker theory.

## Learned

There are [three reports](../reviews/search-virtual-notions/summary.md). Two say "holds as written" for the first text. A few short proof steps were corrected or added afterwards. [Report c](../reviews/search-virtual-notions/review-c.md) read the whole revised text and says "holds as written" again. So the status went from draft to **checked by a second reader**, under the assumptions named in the status line of the note. All readers are the same model as the writer.

- **The principle.** In Partial Swaps a block of letters is moved past its own end. Here each covered letter goes to a larger letter of the same block. The rest is the same: a greedy set of words is preserved, and each named map can be extended to one further requested letter.
- **Exact strength, over ZFC.** It is equivalent to the consistency of chains, of each standard length, of generic elementary maps from initial segments of L to themselves, each ending where the next begins.
- **Place.** Strictly above one virtually rank-into-rank cardinal, and strictly below one ω-Erdős cardinal, if the theories are consistent. It implies Partial Swaps and its local form R.
- **Where the strength comes from.** Without the requests, or without preservation, the rest holds by elementary arguments.

**Tried, and why it fails.** To match one virtually rank-into-rank cardinal exactly, two weaker forms were tried: blocks with gaps between them, and maps that may fix letters. In both, the proof cannot exclude that a new subset of an old set appears later, because no map is sure to move it. So the blocks have to cover the whole order, and this gives chains.

**Open.** A principle equivalent to one virtually rank-into-rank cardinal, or to one ω-Erdős cardinal. The strength for a fixed number of stages.

**Checks.** `python3 check.py` runs in about 0.4 seconds with no failure. It tests one example, three damaged versions of it, and the two gadgets of the coding. It does not test the principle. The repository check reports no problem in these files.

**Left for whoever merges.** The [topic page](../results/laver/README.md) and the page for [Partial Swaps](../principles/partial-swaps.md) do not name the note yet. No news item for the site was written.
