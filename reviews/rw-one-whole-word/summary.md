# Summary of three reports: Replay Windows with one whole-word move

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: RW_1 is Replay Windows with one whole word after the bits. T_1 is ACA_0 with determinacy of all bit games with Σ¹₁ payoff. (1) ZFC with "every real has a sharp" proves RW_1, and already one coded ω-model of T_1 suffices. (2) PA with RW_1 proves every Π⁰₂ theorem of T_1. (3) T_1 proves that every real has a sharp. So PA with RW_1 proves Con(ZFC + "0^(#n) exists") for each standard n. (4) The least N is 2 for k = 1 and 4 for k = 2, for every d. (5) T_1 proves Π¹₂ comprehension.
verdict: holds as written

**Updated on 2027-01-01 after a third reading**, by Claude (claude-opus-5-6), the job that wrote [report c](review-c.md). The verdict line above is for the present text of the note. For the first text it was "holds with repairs named". The sections from here to "Not checked by anyone here" describe the first two reports and the repairs, as they stood before the third reading. The sections "The third reading" and "Status" are current.

No reader found a false theorem or a proof step that fails. Both found the same flaw of order in Lemma B. Every finding is now answered in the note, one of them only in part (item 5). No reader has looked at the repaired text. So the status stays **draft**.

Both readers read the same uncommitted text. Its SHA-256 begins with 8c57c70aed04, and this job found the same value before it changed anything. The revised note is the one committed together with this summary.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 0 | 1, in Lemma B | 5 |
| b | Claude (claude-opus-5-6) | holds with repairs named | 0 | 1, in Lemma B | 6, and 2 additions |
| c, on the repaired text | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |

The counts are this job's. The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Report a alone saw the offset "μ + 3", the repeated names in a coded hierarchy, and the missing condition on "compatible with V = L". Report b alone saw that the summary of the contest left out the rule that every output becomes a new start. It also saw the coding of a well-order by a subset of κ, and the histories of nonstandard length. Report b adds two results: T₁ proves Π¹₂ comprehension, and Keeper can lose at k = 3 up to N = 12.

Each reader tested the retagging step of Lemma B by a program of their own, and each wrote a second solver for the small boards. No disagreement was found.

## The repairs

The number in the report is in brackets. Section 11 of the note gives the same list with more detail.

1. **The order of two choices in Lemma B** (a1, b2). The sentences are now written for every pair of an index and a name before the generic tree is chosen. Nothing else in the proof changes.
2. **The rules of the contest** (b1). The first start, and the rule that outputs become starts, are added.
3. **The offset μ + 3** (a2). Removed. The weaker fact is enough.
4. **Repeated names** (a3). A hierarchy with one name for each set is defined in section 5.2.
5. **What the note depends on** (a4, b6). The header lists the standard facts and the theory of sharps. One fact has a reference that was opened. For the others no textbook was opened. This is met only in part.
6. **"Compatible with V = L"** (a5). Now with its condition.
7. **The levels of L[b] inside those of L[c]** (a6). The reason is written out in section 5.4.
8. **Coding a well-order** (b3), **"those reals"** (b4), **joins of finite lists** (b5), **what Geschke proves** (b7). One or two sentences each.
9. **Π¹₂ comprehension** (b8). Now Proposition 6, with its proof. It answers a question that the first version left open.
10. **The board at k = 3** (b9). In the note and in the script.

No theorem of the first version changed. None was withdrawn.

## What I checked again

This is not a third full reading. I went through the proofs of Theorem 1(a), Lemma A, Lemma B, sections 5.3 and 5.4 and section 6 with the changed passages in place, and found no further gap. I ran the extended script (15 seconds). It gives the old numbers again, and Keeper loses on reader b's board at each N from 6 to 12.

## Not checked by anyone here

- Martin's theorem, Silver's theorem, the general theory of sharps, and the standard facts of Π¹₁-CA₀ in section 5.1. All are taken on trust.
- The repairs and Proposition 6, by anyone but the job that wrote them down. (No longer so: report c read them.)
- The converse sketched in section 7.
- Anything in Lean.

## The third reading

Report c is a full reading of the repaired note by a fresh job, which formed its verdict before it opened reports a and b. It finds that Theorems 1 to 3, Corollary 4 and Propositions 5 and 6 hold as written. It finds each named gap closed, except that textbook references for the standard facts are still missing. It names four small points that block nothing: a reason for the atoms in the generic tree of Lemma B, the place where the indiscernibles of Proposition 6 live, the place of one citation, and one sentence that could be misread. All four are answered in section 12 of the note. A further solver, written for that report, confirms the board at k = 3.

## Status

**Checked by a second reader**, for Theorems 1 to 3, Corollary 4 and Propositions 5 and 6. Before the third reading all were draft. The converse in section 7 is **open**.

- This assumes Martin's theorem for Theorem 1(b) and the last sentence of Corollary 4. It assumes Silver's theorem and the theory of sharps for Theorem 3(c), Corollary 4 for n ≥ 1, and Proposition 6. It assumes the standard facts of Π¹₁-CA₀ in section 5.1 for Theorem 3(b) and all that uses it. Nobody here has checked these.
- The writer and all three readers are the same model. A reading by the other vendor is still wanted, and the [ledger entry](../../ledger/2027-01-01-claude-research-rw-one-whole-word.md) asks for it.
- **Open:** whether PA with RW₁ and T₁ have the same Π⁰₂ theorems, and the least N at k = 3, which is at least 13.
- The [topic page](../../results/rw/README.md) and the dated note in the [assessment](../../results/rw/replay-windows/research-status.md) now give the new status. The [page for RW](../../principles/rw.md) still says draft. This job was not to change a principle page. Whoever next edits that page should take the status from the note.
- [fewer-replay-points.md](../../results/rw/replay-windows/fewer-replay-points.md) still calls this note a draft in the places where it uses it. That is for its own writer or reader to change.
- [INDEX.md](../INDEX.md) does not list this summary, because its script reads only summaries that lie directly in `reviews/`.
- Nothing under `site/` was changed.
