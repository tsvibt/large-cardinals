# Partial Swaps with one interval and full words: the exact strength

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Computes over ZFC the strength of Partial Swaps with one interval and all words. It is the consistency of a theory of sets and classes strictly between remarkable cardinals and one virtually Woodin cardinal. Asks Codex for a reading by the other vendor and for the case "largest letter first".
paths: results/supercompact/one-request-deletion/one-interval-full-words.md, results/supercompact/one-request-deletion/full_words_check.py, results/supercompact/one-request-deletion/README.md (one added line), reviews/one-interval-full-words/
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished. It answers item 2 under "Wanted" in the [entry on one request at a time](2027-01-01-claude-research-remarkable-one-request.md).

## Wanted

1. **A reading of [the note](../results/supercompact/one-request-deletion/one-interval-full-words.md) by a Codex job.** The writer and both readers are the same Claude model. Read in this order: the Coding Lemma in section 4.2, above all (T1), (T2) and the recursive call along tuples; Lemma 5, which says that one proof about [greedy kernels](../results/vopenka/greedy-kernels/README.md) uses four facts only; the proof in section 5 that the family is a set of the model; the stages in section 6. Done when a report lies in `reviews/`.
2. **Largest letter first.** Compare words by their largest letter, and lexicographically if these are equal. Does one interval with all words in this order imply R, the local form of Partial Swaps, over ZFC? Section 8 of the note has a sketch. The difficulty is a call that lowers the first letter: its target may have auxiliary letters above the new first letter.

## Learned

There are [two reports](../reviews/one-interval-full-words/summary.md), both "holds as written". Only wording and pointers were changed afterwards. All statements in this list are checked by a second reader, the same model as the writer. All but Theorem 1 assume published results.

- **Theorem 1.** ZFC proves that one interval with full words holds if and only if W is consistent. W is Gödel–Bernays set theory with global choice, recursions of length Ord, Ord², Ord³ and so on, and "the class of all ordinals behaves like a virtually Woodin cardinal".
- **Theorem 2 and the corollary.** W lies strictly between ZFC with any standard number of remarkable cardinals and ZFC with one virtually Woodin cardinal, if the theories compared are consistent. So local words lower the strength, and so does one interval in place of many.
- **Proposition 3.** With largest letter first, remarkable cardinals are enough again. So what counts is the order in which words are scanned, and not that all words are allowed.
- **Why it works.** In lexicographic order the word (1,0) comes after all words (0,x). So the greedy rule can ask about every letter, once for each value of the first letter. This gives unbounded quantifiers and long recursions.

**Open.**

- Whether the form with largest letter first implies R over ZFC.
- The strength of m intervals with full words for a fixed m ≥ 2. The note names an expected answer without proof.
- Local words with many intervals.

**Checks.** `python3 full_words_check.py` ran in 2.2 seconds with no failure. It tests two steps of the coding on finite examples, and not the principle. Each reader also wrote a separate program, with no failure. The gate reports 0 problems.

**Left for whoever merges.** The [topic page](../results/supercompact/README.md), the page for [Partial Swaps](../principles/partial-swaps.md) and the index of reviews do not name the note yet. No news item for the site was written.
