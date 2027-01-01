# Summary of three reports: does F imply the continuation rule C?

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [f-implies-c.md](../../results/f/full-domain-triples/f-implies-c.md). Updated the same day by the writer of [report c](review-c.md), a third reader of the same model, who read the repaired text. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: Whether F implies C for all sizes stays open over PA. Proved over PA: (Theorem 1) a row a→b→c has a continuation to d exactly when the table cut at d has a one-row extension a→b→c→d. (Proposition 3) C′(k+1) implies C(k), where C′ lets the row depend on d. (Propositions 4 and 5) C(k) implies F⁺(k) on the same marks, where F⁺ also keeps the square of the row below d on all levels below c. (Theorem 6) the length rule for continuing rows fails in every table with F on four marks. (Proposition 7) A table with 12 labels has a row with the bound of F for one triple whose square breaks the condition of F⁺.
verdict: holds as written

**Now.** Report c read the whole repaired text and says "holds as written" for Theorem 1, Lemma 2, Propositions 3 to 5, Theorem 6 and Proposition 7. This verdict is for the present text. The two earlier verdicts are for the text before the repairs. The sections from "Where the reports differ" to "What I checked again" are by the job that made the repairs and are left as it wrote them.

In the first round, both readers said that every numbered statement and its proof hold as written. The repairs concern one false sentence about strong theories, and one question that was called open and has a known negative answer. Every finding is answered in the note, and report c finds each of them closed.

Readers a and b read the same uncommitted text. Its SHA-256 begins with 4f4300bfdd2f, and this job found the same value before it changed anything. Report c read the revised note as committed.

## The three verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 1, a question called open that is answered | 0 | 4 |
| b | Claude (claude-opus-5-6) | holds with repairs named | 1, in §5; and the same question | 0 | 2 |
| c, on the repaired text | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 1, a remark in §4, repaired |

The counts for a and b are those of the job that made the repairs. None of the errors is in a proof. The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Report b alone saw that the implication is trivial over ZFC with one 2-huge cardinal. Report a alone saw that the cut discussed after Theorem 6 is not the cut of the definition of C, and that the text on the gap left out some levels.

Both found that (x∗x)(i) ≤ x(i) can fail, in different ways. Report a found it in the literature, in a paper by Van Name. Report b found a table with 11 labels by a search. The two examples act alike on levels.

## The repairs

The number in the report is in brackets. Section 8 of the note gives the same list with more detail.

1. **A false sentence on strong theories** (b1). The note said that F ⇒ C is open "over PA or any stronger base". ZFC with one 2-huge cardinal proves C, so it proves F ⇒ C. The sentence is withdrawn. No numbered statement depended on it.
2. **The inequality for the square of a row** (a1, b2). It fails in some tables. The example with 11 labels, and one with 12 labels that has a bound d, are now Proposition 7. The old question is replaced by this one: can the condition on the square fail for every choice of rows in a witness of F on four marks?
3. **Two different cuts** (a2). Now said, with the case where they agree settled.
4. **Levels covered by monotonicity** (a3). Added.
5. **Demands that hold by themselves** (a4). Said.
6. **The summary at the top of the note** (b3). It now names the cut and the one mark that is lost.
7. **The script** (a5, b4). It now tests Theorem 1 from a given one-row extension, and skips no case in silence.

No statement of Theorem 1 to Theorem 6 changed.

## New in the repaired text

Proposition 7 as it stands. Report c is its first reading. The 11 labels and the added level come from report b. This job wrote the general proof that a new highest level can always be added. It also added that no row 0→1→3 of the table with 12 labels has a continuation to level 5. The proposition treats a single triple. It does not show that F fails to imply F⁺.

## What I checked again

This is not a third full reading. I followed the passages that changed, and the proofs of Propositions 4 and 5 and of Theorem 6, on which they rest. I checked the tables with 11 and 12 labels with a separate program and with the script, which ran in 7.4 seconds without a failure. I opened §6.3 and §1.2 of Van Name's paper, built the table of its Example 6.40, and found what report a says: 32 labels after the identification, the three laws, the comparison, and the failure at level 2.

## Not checked by anyone here

- Laver's theorem on the classical tables. It serves only a remark on the sample of the script.
- The two failed constructions that §4 of the note tells without writing them out. Nothing rests on them.
- Q from one 2-huge cardinal, and Q ⇒ C. Both are taken from [earlier](../2026-12-31-claude-f-tree-algebra-summary.md) [reports](../2026-12-31-claude-f-variants-and-growth-summary.md).
- Anything in Lean.

## Status

Set by the third reader.

- **Checked by a second reader:** Theorem 1, Lemma 2, Propositions 3 to 5, Theorem 6 and Proposition 7. All three readers are the same model as the writer.
- **Draft:** the accounts of failed constructions in §4.
- **Open:** whether PA proves that F implies C. Also open: whether PA proves that F implies F⁺.
- Wanted: a reading by the other vendor. The [ledger entry](../../ledger/2027-01-01-claude-research-f-implies-c.md) asks for it.
- The [source note](../../results/f/full-domain-triples/F-without-C-in-place.md) has one new line that points to this note. That line and the [page for F](../../principles/f.md) still name it as a draft. The third reader left both as they are. The site was not changed.
