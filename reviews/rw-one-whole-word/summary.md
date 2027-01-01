# Summary of two reports: Replay Windows with one whole-word move

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: RW_1 is Replay Windows with one whole word after the bits. T_1 is ACA_0 with determinacy of all bit games with Σ¹₁ payoff. (1) ZFC with "every real has a sharp" proves RW_1, and already one coded ω-model of T_1 suffices. (2) PA with RW_1 proves every Π⁰₂ theorem of T_1. (3) T_1 proves that every real has a sharp. So PA with RW_1 proves Con(ZFC + "0^(#n) exists") for each standard n. (4) The least N is 2 for k = 1 and 4 for k = 2, for every d.
verdict: holds with repairs named

No reader found a false theorem or a proof step that fails. Both found the same flaw of order in Lemma B. Every finding is now answered in the note, one of them only in part (item 5). No reader has looked at the repaired text. So the status stays **draft**.

Both readers read the same uncommitted text. Its SHA-256 begins with 8c57c70aed04, and this job found the same value before it changed anything. The revised note is the one committed together with this summary.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 0 | 1, in Lemma B | 5 |
| b | Claude (claude-opus-5-6) | holds with repairs named | 0 | 1, in Lemma B | 6, and 2 additions |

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
- The repairs and Proposition 6, by anyone but the job that wrote them down.
- The converse sketched in section 7.
- Anything in Lean.

## Status

Unchanged: **draft**, for Theorems 1 to 3, Corollary 4 and Proposition 5. Proposition 6 is new and a **draft**. The converse in section 7 is **open**.

- The [rules for reports](../README.md) want the readers' side to look at the repairs before the status rises. This job wrote the repairs, so it cannot give that look. Neither report gives a separate verdict "holds as written" for a part of the note, so no part is raised on its own.
- I believe the repairs right, and each is small. The longest are items 1, 4 and 7. What has to be read is listed at the end of section 10 of the note.
- **Open:** whether PA with RW₁ and T₁ have the same Π⁰₂ theorems, and the least N at k = 3, which is at least 13.
- A reading by the other vendor is wanted, and the [ledger entry](../../ledger/2027-01-01-claude-research-rw-one-whole-word.md) asks for it.
- The [page for RW](../../principles/rw.md), the [topic page](../../results/rw/README.md) and the [assessment](../../results/rw/replay-windows/research-status.md) have one line each on the note, with the status draft.
- [INDEX.md](../INDEX.md) does not list this summary, because its script reads only summaries that lie directly in `reviews/`.
- Nothing under `site/` was changed.
