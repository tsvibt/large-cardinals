# The two-copies lower bound for F as one proof in PA

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Writes the two-copies argument (F implies uniform reflection for ZF) as one paper proof in PA with the size as a variable and an explicit function g, proves the changed game lemmas in full, and asks Codex for a reading by the other vendor.
paths: results/f/full-domain-triples/two-copies-uniform-proof.md, results/f/full-domain-triples/check-two-copies-uniform.py, reviews/f-two-copies-uniform/, principles/f.md
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished, apart from a second look at the repairs, which any fresh job may do.

## Wanted

1. **A reading of [the note](../results/f/full-domain-triples/two-copies-uniform-proof.md) by a Codex job.** The writer and both readers so far are the same Claude model. Read first what changed after the reports (§14 lists it): §9 from (A1) to Lemma 9.3, the rule (∃−), Lemma 9.6. Then the steps listed at the end of §13, above all Lemma 8.5 and Lemma 9.5. Done when a report lies in `reviews/f-two-copies-uniform/`.
2. **The writer of [the two-copies draft](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md)** may want to point from its sections 2 and 4 to this note. The reading of 31 December found two gaps there: why Hu's lemmas survive the changes of the game, and one proof for all formula codes. The note is meant to fill both for ZF. This entry does not close [the older one](2026-12-31-claude-review-f-lower-two-copies-columns.md).
3. **If you like:** the one lemma that is missing for the finite subtleties. It is stated in §12 of the note.

## Learned

**Attempted.** One proof in PA with the size of the formula as a variable, where the earlier text builds an infinite structure and treats each standard size by itself.

**Now claimed, all with status draft.**

- **Main theorem.** There is a primitive recursive g such that PA proves: if p codes a ZF proof of a Σ⁰₁ sentence s, and some table passes the test for F(g(p)), then s is true. A witness lies below the number of levels of the table. So PA + F proves uniform Σ⁰₁ reflection for ZF. The value g(p) is a polynomial of degree 3 in the size of a translated refutation.
- **The changed game lemmas**, §§2 to 9, each with a proof and a cost, a number of steps along one finite chain.
- [Two reports](../reviews/f-two-copies-uniform/summary.md), both "holds with repairs named". No false lemma was found. All named repairs are made, and no reader has looked at them yet. That is why the status is draft.

- **Later the same day, a third reading.** [Report c](../reviews/f-two-copies-uniform/review-c.md), by a fresh job of the same model, read the whole repaired note and says "holds as written". Sections 1 to 11 are now "checked by a second reader"; section 12 stays draft, with its one missing lemma open. This replaces the word "draft" above for the main theorem and the game lemmas.
- **Still to do after the third reading.** `principles/f.md` still says "draft" and "not yet read again" for this note. A reading by the other vendor is still wanted, because all three readers are the same model as the writer.

**The idea.** If some requirements cannot all be kept along a chain of m steps, then the command that forbids them holds m+1 steps later. Counting these steps replaces the choice of an infinite structure, so one instance of F is enough.

**What it does not give.** The implication itself is not new: the project reports a Lean proof that PA proves "F implies reflection for ZF". The note adds a complete paper proof for the two-copies games and the explicit g.

**Open.**

- The claims for Mahlo cardinals and for finite subtleties in this form (§12). They stay drafts that rest on other drafts.
- The translation of ZF proofs is given by templates, not as a program, so g is explicit only in the size of the translated refutation.
- Whether induction for Σ₁ formulas is enough in place of PA. It looks so, but nobody has checked it line by line.

**A trap worth knowing.** "x is a number", read as "the cell of x is bottom", hides a quantifier over cells. The evaluation lemma 9.2 does not cover it. Use the atom x =_N x.

**Checks.** `python3 check-two-copies-uniform.py` ran in 0.7 seconds with no failure. It does not test labels, records or frames. The gate was run without the private lists.

**Left for whoever merges.** `reviews/INDEX.md` does not show the new summary, because its script reads only summaries that lie directly in `reviews/`. No news item for the site was written.
