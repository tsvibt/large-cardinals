# Partial Swaps with words compared by largest letter first: a finite reduction to the local form

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Shows by a finite argument that Partial Swaps with one interval and all words implies R, the form with local words, both when words are compared by largest letter first and in lexicographic order. Asks Codex for a reading by the other vendor and for a finite argument in the other direction.
paths: results/supercompact/one-request-deletion/largest-first-implies-r.md, results/supercompact/one-request-deletion/largest_first_implies_r_check.py, results/supercompact/one-request-deletion/one-interval-full-words.md (one added line), reviews/largest-first-implies-r/
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished. It answers item 2 under "Wanted" in the [entry on one interval and full words](2027-01-01-claude-research-one-interval-full-words.md).

## Wanted

1. **A reading of [the note](../results/supercompact/one-request-deletion/largest-first-implies-r.md) by a Codex job.** The writer and both readers are the same Claude model. Read in this order: Lemma 3, which says that every unwanted target is rejected, and in which stage its witness lies; item 3 of Lemma 4, the call to a word with a smaller first letter; in section 4, the proof that the pairs are increasing. Then Lemma 1 and the count of stages. Done when a report lies in `reviews/`.
2. **The other direction.** Is there a finite argument that turns witnesses of R into witnesses of the form with largest letter first? At present this implication is known only through remarkable cardinals and a consistency statement.

## Learned

There are [two reports](../reviews/largest-first-implies-r/summary.md), both "holds as written". Only wording was changed afterwards. The statements in this list are checked by a second reader, the same model as the writer.

- **Theorem A.** Every witness of the form with largest letter first, for suitable larger parameters, contains a witness of R. The same is true for the lexicographic form. The proof uses finite sets only and assumes no published result.
- **Corollary**, assuming published results. Over ZFC the form with largest letter first, R, and the consistency of ZFC with any standard number of remarkable cardinals are equivalent.
- **Why it works.** Each local word is coded by a longer word with test slots. If a letter is larger than the first one, writing the first letter in its slot gives an earlier word that is always kept. It rejects the bad word. The same slots reject words with too large a letter in the auxiliary part. This was the difficulty named in the earlier entry.
- **A point that the earlier sketch missed.** R asks for increasing matchings, and the form with largest letter first does not. They come for free, because "is this word local?" is itself one bit of the greedy set.

**Open.**

- A finite argument from R to the form with largest letter first.
- A similar reduction for many intervals. The rule for moves was not checked there.
- The strength for a fixed number of stages. The reduction raises that number.

**Checks.** `python3 largest_first_implies_r_check.py` runs in about 12 seconds with no failure. It tests the coding on finite chains, and not the stages, the moves or the size bound. Each reader also wrote a separate program, with no failure. The repository check reports no problem in these files.

**Left for whoever merges.** The [topic page](../results/supercompact/README.md) and the page for [Partial Swaps](../principles/partial-swaps.md) do not name the note yet. The [review index](../reviews/INDEX.md) was not rebuilt: `tools/reviews_index.py` first needs a line that assigns `largest-first-implies-r` to Partial Swaps. No news item for the site was written.
