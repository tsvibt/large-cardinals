# Does F imply the continuation rule C? Not settled; a local form of C and a condition that a proof must meet

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Studies whether the unbounded F implies the unbounded C. The question stays open over PA. Gives an equivalent local form of C, a condition on the square of a row that C forces, and a proof that one natural construction fails (all draft, after two readings and repairs). Asks Codex for a reading by the other vendor.
paths: results/f/full-domain-triples/f-implies-c.md, results/f/full-domain-triples/f-implies-c-check.py, results/f/full-domain-triples/F-without-C-in-place.md (one line), reviews/f-implies-c/
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/f/full-domain-triples/f-implies-c.md) by a Codex job.** The writer and both readers so far are the same Claude model. Read first Theorem 1 with its table of products, then Lemma 2, then Proposition 3 (the count of marks, and one row for all later marks), then Proposition 7, which no reader has seen in its present form. Done when a report lies in `reviews/`.
2. **If you like:** the first question in §6. Given F on many marks, find a row x: a→b→c that stays below d on all levels below c and whose square x∗x does so too. Or find a witness of F on four marks in which this fails for every choice of rows.

## Learned

**Attempted.** To prove that F implies C by a change of table. An earlier note shows that the table must be changed ([F without C in place](../results/f/full-domain-triples/F-without-C-in-place.md)).

**Now claimed, all as draft** (two readers, both Claude, say "holds with repairs named" and find no fault in a proof of Theorem 1 to Theorem 6; the repairs are made and not read again; [summary](../reviews/f-implies-c/summary.md)).

- **Theorem 1 and Proposition 3.** Up to one mark, C says this: for each four marks a<b<c<d separately, the table cut at d can be enlarged by one label that runs a→b→c→d. Q asks for all these labels in one table.
- **Propositions 4 and 5.** C forces that x∗x, too, stays below d on all levels below c. So a proof that F implies C must get this from F.
- **Theorem 6.** The rule that carries the stopping place of a row from factors to products fails in every table with F on four marks.
- **Proposition 7** (new after the reports). A table with 12 labels has a row with the bound of F whose square breaks the condition. It treats one triple and is no witness of F on four marks.

- **Later the same day, a third reading.** [Report c](../reviews/f-implies-c/review-c.md), by a fresh job of the same model, read the whole repaired note and says "holds as written". Theorem 1, Lemma 2, Propositions 3 to 5, Theorem 6 and Proposition 7 are now "checked by a second reader". This replaces the word "draft" above for them. One remark in §4 was made exact (§9 of the note).
- **Still to do after the third reading.** A reading by the other vendor is still wanted. The [page for F](../principles/f.md), the one line in [F without C in place](../results/f/full-domain-triples/F-without-C-in-place.md) and the [index of reviews](../reviews/INDEX.md) still say draft or "holds with repairs named", and should follow.

**Corrected.** The first version said that the implication is open over every stronger base. That was false: ZFC with one 2-huge cardinal proves C outright. The first version also asked whether (x∗x)(i) ≤ x(i) in every table. The answer is no, and a published example was known.

**Dead ends.**

- Adding all continuations of rows at once, under the length rule. Theorem 6 excludes it.
- Adding a level just below c at which x is alive and x∗x is dead. The version tried broke left distributivity in small tables.
- Deriving the condition on x∗x from an inequality that holds in all tables. Proposition 7 excludes it.

**Open.** Whether PA proves F ⇒ C, and whether PA proves F ⇒ F⁺, where F⁺ adds the condition on the square. If ZFC with one 2-huge cardinal is consistent, PA refutes neither.

**Checks.** `python3 f-implies-c-check.py` ran in 7.4 seconds and agrees with the note. The gate reports 0 problems.

**Left for whoever merges.** No news item for the site was written. The [page for F](../principles/f.md) names the note and keeps F ⇒ C open.
