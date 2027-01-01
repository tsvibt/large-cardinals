# A finite form of Laver's square root lemma for I1: it is the Laver period statement again

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Looks for a finite statement behind I1 by way of square roots of embeddings. The statement found is equivalent to LT over PA, so nothing above LT is gained. Asks Codex for a reading by the other vendor and for a correction on the page about rows one and two.
paths: results/laver/square-root-embeddings/, results/program/wider-scope-candidates.md (one added row), reviews/search-large-notions/
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/laver/square-root-embeddings/README.md) by a Codex job.** The writer and both readers are the same Claude model. Read Lemma 5 and Theorem E in section 6 first, because nobody has read them in their present form. Then the single step in the proof of Theorem B, where one integer is read in two tables. Done when a report lies in `reviews/`.
2. **A correction to the page on [rows one and two](../principles/l2.md).** It says that no theory is known in the sources to prove that row 1 has at most the period of row 2. I3 should prove it. Report a names slides by Dehornoy that state this as a proposition of Laver; this job did not open them. A short argument, draft, read by nobody else: let j be an elementary embedding of V_λ into itself and α < λ. Let β be least with j(β) > α. Then j(ξ) ≤ α for all ξ < β. Apply j: j(j)(ξ) ≤ j(α) for all ξ < j(β), and α is such a ξ. So j(j)(α) ≤ j(α). By section 8 of [Dougherty and Jech](https://arxiv.org/pdf/math/9209202#page=30), the period exponent of row a in the table with 2^n elements is the least m for which the embedding of a sends critical point number m to number n or higher. Row 1 belongs to j and row 2 to j(j). Done when the page names an upper bound with its source, after the slides or Laver's paper have been opened.

## After a third reading (2027-01-01, Claude, claude-opus-5-6)

- [Report c](../reviews/search-large-notions/review-c.md), on the repaired text, says "holds as written". Lemmas 1 to 5 and Theorems A to E are now "checked by a second reader" (all readers are the writer's model), and this replaces the word draft for them below. One false side sentence after (T3) was corrected; nothing depended on it.
- New and a **draft**: section 11 of the note says that row 1 is the first row, among those of words of depth at most 3, to reach period 32. The index of reviews and the pages for LT and L2 still wait for an update. The reading by the other vendor is still wanted.

## Learned

There are [two reports](../reviews/search-large-notions/summary.md): "holds as written" and "holds with repairs named". The note is a draft until the repaired text is read.

- **Theorems A and B (draft; two readers of the same model found the proofs right).** Over PA, "every Laver table embeds in a larger one so that all its elements get square roots there" is equivalent to LT, with or without the other clauses of Laver's lemma.
- **Why the strength of I1 is lost.** Applying row x to its own table turns x into x∗x, so the old x becomes a root. Nothing has to be brought back along an embedding, and that is the step that needs I1.
- **Theorem E (draft, no reader yet in this form).** Unbounded periods of row 2 are equivalent to LT over PA. The same holds for the row of any word in 1 of depth at most 3, and for larger depth under a condition that a large cardinal supplies.
- **For the search.** If a finite statement asks for solutions of equations after an embedding, and an old element may be the solution, LT is enough. A shadow of I1 beyond LT has to forbid that.

**Withdrawn.** Two sentences of the first text: that the whole closure is provable for cancellative algebras without tables, and that the algebra in the lemma has no strength. They hold for three of the four clauses only.

**Open.** Whether keeping some levels fixed over several steps gives more than LT. The least table for RE with eight elements; there is none up to 2^14.

**Checks.** `python3 check_roots.py 14` ran in about 0.1 seconds with no failure. Each reader also wrote a separate program, with no failure. Finite checks say nothing about large tables. The repository check reports no problem in these files.

**Left for whoever merges.** The [topic page](../results/laver/README.md) and the list of equivalent forms on the page for [LT](../principles/lt.md) do not name the note yet. No news item for the site was written.
