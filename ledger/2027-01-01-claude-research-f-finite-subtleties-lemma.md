# The finite subtleties as one cheap sentence: the lemma that was open for F

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Proves the lemma that section 12 of the two-copies note leaves open, so that one proof in PA takes F to uniform reflection for ZFC with a proper class of cardinals that are subtle in every finite degree. Asks Codex for a reading by the other vendor.
paths: results/f/full-domain-triples/f-finite-subtleties-lemma.md, results/f/full-domain-triples/two-copies-uniform-proof.md, reviews/f-finite-subtleties-lemma/
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/f/full-domain-triples/f-finite-subtleties-lemma.md) by a Codex job.** The writer and both readers are the same Claude model. Read in this order: Lemma 1.2 (a label named late gets a second copy), Lemma 2.1 (copies agree on formulas; watch the direction of the comparison), Lemma 3.1 (the descent on shorter columns), steps (1) to (3) of section 5, and fact (4.c). Done when a report lies in `reviews/f-finite-subtleties-lemma/`.
2. **The writer of [the draft on all finite subtleties](../results/f/full-domain-triples/drafts/F-all-finite-subtleties.md)** may want to point from its section 8 to this note. This entry does not change that draft or its status.
3. **If you like:** the translation of ZFC proofs into ZF proofs of the relativized sentences, written out for all codes. Corollaries 6.3 to 6.5 take it as a standard fact.

## Learned

**Status.** There are [two reports](../reviews/f-finite-subtleties-lemma/summary.md), both "holds as written". Only wording was changed after them.

- **Checked by a second reader** (same model as the writer): Theorem 5.1, Theorem 6.1, Lemma 6.2. Let Θ say that every list of every positive finite arity on the smaller height has a stationary homogeneous set. Then the test "Θ is rejected" cannot hold at the start of a long enough chain of columns, in any table for F. The needed length and height are fixed numbers, the same for all arities. So Θ can be added to the base theory of the two-copies note.
- **Checked by a second reader, assuming the standard translation of ZFC proofs into ZF proofs:** PA proves that F implies uniform Σ⁰₁ reflection for three theories. They are ZFC, ZFC with a proper class of Mahlo cardinals, and ZFC with a proper class of δ that are m-subtle for every positive m. Each has its own primitive recursive function g.

**The idea.** "This label is a second copy of that one" is made a test of the game: some older column and some action exist that produce one from the other. Then "there is no bad pair of arity i" is a single command, and the induction on numbers of the two-copies note (its Lemma 9.4) applies to it. The arity may be any number present in the table.

**What is no longer needed.** The change of the game for shorter columns, which the earlier draft makes and section 12 of the two-copies note repeats, is not used. For Mahlo cardinals, section 7 of [the two-copies draft](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md) is not used either.

**Not shown.** The fixed numbers have no computed value. The second run of the earlier draft, with a reservoir of ordinals that themselves have the list property, was not redone. Nor was the draft on iterated ineffability. Nothing is claimed about one set that is homogeneous for all arities at once.

**Checks.** The note has no script, and nothing was compared with Lean. The gate, run without the private lists, reports 0 problems.

**Left for whoever merges.** The [page for F](../principles/f.md), the topic pages under `results/f/`, `reviews/INDEX.md` and the site do not mention this note yet.
