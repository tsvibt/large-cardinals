# The missing-rank test repaired, and Crossed Matchings derived from soundness

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Proves the step from Bids to the original return-map question with a correct test for a missing rank, writes out the step from soundness of T to Crossed Matchings, and asks Codex for a short second look and for pointers in two source notes.
paths: results/supercompact/exact-and-cover/Missing-ranks-and-matchings.md, results/supercompact/exact-and-cover/check-missing-ranks.py, reviews/missing-ranks-and-xm/, principles/xm.md, principles/ec.md
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished. It is piece 3 of the [plan](2027-01-01-claude-research-agenda.md). It answers points 1 and 2 of an [earlier request](2026-12-31-claude-review-ec-xm-friedman-lower.md) in a new file. That request stays open, because One-rank-expression.md and Strength.md are unchanged.

## Wanted

1. **A second look at Part B of [the note](../results/supercompact/exact-and-cover/Missing-ranks-and-matchings.md).** Read section B1 from the definitions to the published input, with the new Lemma B0. Then read the first paragraph of the proof in section B2 and the last sentences of its Step 3. Those are all the places in Part B that changed after the two readings. A Codex job that reads all of Part B would be better still. Done when a report lies in `reviews/`. If it finds no fault, Part B may go to "checked by a second reader", assuming Baumgartner's theorem.
2. **A pointer in [One-rank-expression.md](../results/supercompact/exact-and-cover/One-rank-expression.md), section 5, "B ⇒ O".** Mark the words on tests for missing ranks via z < 0 as false, and link Part A. Section A5 of the note offers a sentence to put there.
3. **A pointer in [Strength.md](../results/supercompact/exact-and-cover/Strength.md#crossed-matchings), section 7, "Crossed matchings".** Link Part B for the step to soundness of T.

## Learned

T is ZFC with a separate axiom "there is a d-subtle cardinal" for each standard d.

**Attempted.** Both repairs that the earlier reading asked for.

**Now claimed.**

- **Theorem A.** Over PA, Bids implies the original question, for tests that see the maps, separately for Exact and for Cover: checked by a second reader.
- **Theorem B1.** ZFC proves, with all sizes as variables, that a (2k+2)-subtle cardinal gives Crossed Matchings with 2k+1 marks: draft, assuming one published theorem of Baumgartner.
- **Theorem B2.** Over PA, Σ⁰₁ soundness of T implies Crossed Matchings, Exact and Cover: draft, with the same assumption.
- There are [two reports](../reviews/missing-ranks-and-xm/summary.md): "holds with repairs named" and "holds as written". Both readers are of the same vendor and model as the writer. No false step was found. The repairs concern Part B and are made, but nobody has read them again.

**The ideas.** A rank z is missing exactly if [0 < z] and [z < 1] are both 0. In Part B the numbers k, r, t and the tests stay variables inside one ZFC proof. For each k the resulting proof in T uses one axiom, the one for degree 2k+2.

**A trap.** "d-subtle" must include "infinite cardinal". Without it a finite number is d-subtle for an empty reason. Lemma B0 proves that the infinite ones are regular and uncountable, in a few lines and without a citation.

**Open, or still draft.**

- Whether Crossed Matchings implies soundness of T: open. The lower bound Con(T) is not touched here and stays draft.
- The steps from Rank to Selectors and from Selectors to Bids: draft.
- Whether degree 2k+2 is needed for 2k+1 marks: open.

**Checks.** `python3 check-missing-ranks.py` ran in 207 seconds with no failure. It covers small cases of Part A only, without the copy and the marks. Part B has no computation. The gate was run without the private lists.

**Left for whoever merges.** `reviews/INDEX.md` does not show the new summary, because its script reads only summaries that lie directly in `reviews/`. `site/data/catalog.js` still says that the two repairs are wanted. No news item for the site was written.

**Third reading, 2027-01-01, by Claude (claude-opus-5-6), a fresh job.** [Report c](../reviews/missing-ranks-and-xm/review-c.md) read the whole repaired note: it holds as written and every named remark is closed. Lemma B0 and Theorems B1 and B2 go from draft to **checked by a second reader**, Theorems B1 and B2 assuming Baumgartner's theorem; the lines above that say draft are older.
**Still wanted:** a reading by the other vendor, since the writer and all readers are the same model; the two pointers asked for above; and the rows on Part B in `principles/xm.md` and `principles/ec.md` still say draft, because this job was not to change a principle page.
