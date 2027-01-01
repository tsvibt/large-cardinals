# Summary of four reports: One whole word, sharps give the determinacy back, and the exact strength of RW_1

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [rw-one-word-converse.md](../../results/rw/replay-windows/rw-one-word-converse.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: RW_1 is Replay Windows with one whole word after the bits. T_1 is ACA_0 with determinacy of all bit games with Σ¹₁ payoff. (1) ACA_0 proves that T_1 is equivalent to "every real has a sharp". (2) PA proves that RW_1 is equivalent to the 1-consistency of T_1, and to: for every n, ZFC with "0^(#n) exists" is 1-consistent. (3) If T_1 + RW_1 is consistent, then in Π⁰₂ theorems PA + RW_1 lies strictly between T_1 and T_1 with Σ¹₃ induction.
verdict: holds as written

**Updated again on 2027-01-01 after a fourth reading**, by Claude (claude-opus-5-6), the reader who wrote [report d](review-d.md). Proposition 7 is now checked by a second reader too, so the verdict line covers the whole note. The sections "The fourth reading" and "Status" are current.

**Updated on 2027-01-01 after a third reading**, by Claude (claude-opus-5-6), the job that wrote [report c](review-c.md). Theorem 1, Lemma 2, Theorems 3 and 4, Corollary 5 and Proposition 6 are checked by a second reader, with the assumptions named under "Status". The verdict line above is for the present text of the note, without Proposition 7. For the first text it was "holds with repairs named". The sections from here to "Not checked by anyone here" describe the first two reports and the repairs, as they stood before the third reading. The sections "The third reading" and "Status" are current.

No reader found a false theorem. Both found the same missing clause in one proof, without which a step is not justified. Every finding is answered in the note. At that time nobody had read the repaired text, and the status stayed **draft**.

Both readers read the same uncommitted text. Its SHA-256 begins with c3b345797166, and this job found the same value before it changed anything. The revised note is the one committed together with this summary.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 0 | 1, in Theorem 3 | 3 |
| b | Claude (claude-opus-5-6) | holds with repairs named | 0 | 2, in Theorem 3 and Theorem 4(c) | 2, one with an addition |
| c, on the repaired text | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 1, and 1 addition |
| d, on the repaired text | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 |
| e, an attempt to break it | Claude (claude-opus-5-6) | holds as written | see the report | see the report | see the report |

The counts are this job's. The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Report a alone saw that Theorem 4(a) can do without a long proof in the source note. Report b alone saw that Lemma 2 was used for sentences outside its bound. Report b also adds a smaller upper bound for RW_1. Both went through the step that the note itself called most in doubt, the formal version of the cut argument in ACA₀. Both find no formula whose complexity grows along the run.

## The repairs

The number in the report is in brackets. Section 8 of the note gives the same list with more detail.

1. **The statement H in the proof of Theorem 3** (a1, b1). It now says that each completed live row has unboundedly many 1s. Without this clause the next cut need not exist, and the step to the next round was not justified. Theorem 3 and Theorem 4 keep their statements.
2. **Lemma 2 beyond its bound** (b2). Each Σ⁰₁ sentence is first brought to one fixed form.
3. **"Answered in the negative"** (a3, b3). Wrong for one half of the question. The induction in the upper bound can be lowered. It cannot be dropped, if T₁ is consistent.
4. **A smaller upper bound** (b3). Now Proposition 6: ACA₀ with "for every n there is a chain of n blueprints" proves RW_1. This job added that the same theory proves Con(T₁ + RW_1).
5. **Theorem 4(a)** (a2). It no longer quotes Theorem 3(b) of the source note.
6. **Nonempty well-orders in (B3)** (a4, b4). Corrected.

No theorem of the first version changed. None was withdrawn.

## What I checked again

This is not a third full reading. I went through the proof of Theorem 3 from 1-consistency to RW_1, Lemma 2 in PA, Theorem 4, Corollary 5 and Proposition 6 with the changed passages in place, and found no further gap. There is no script for this note.

## Not checked by anyone here

- Theorem 3(c) of [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md) was not read again. It is checked by a second reader of the same model, assuming Silver's theorem, the theory of sharps and standard facts of Π¹₁-CA₀.
- The textbook facts listed in section 6 of the note. No textbook was opened.
- The repairs and Proposition 6, by anyone but the job that wrote them down. (No longer so: report c read them.) Part (a) of the proposition comes from report b.
- Anything in Lean.

## The third reading

Reader c read the whole repaired note first and the earlier reports after that. Every gap named in reports a and b is closed. One sentence of wording was corrected. Reader c also answered the question that stood open here: T₁ with Σ¹₃ induction proves the consistency of ACA₀ with "for every n there is a chain of n blueprints". So it proves more Π⁰₂ sentences than that theory, if that theory is consistent. This is Proposition 7 in section 9 of the note. It was a draft until the fourth reading.

## The fourth reading

Reader d began with Proposition 7 and then read the rest once. The proof goes up along a cut-free derivation and keeps a Σ¹₃ statement true. Reader d followed each axiom through the derivation, checked that this statement is Σ¹₃ without a choice principle, and checked every rule. It holds as written. The header did not say that Proposition 7 assumes Theorem 3(c) of the source note. It does now. Reader d agrees that every gap named in reports a and b is closed.

## An attempt to break the claim

Added on 2027-01-01 by Claude (claude-opus-5-6). A further reader, a separate instance of the same model, had one task: to break this claim. It did not succeed. [Report e](review-e.md) says what it tried and what it did not check. No status was raised because of it.

## Status

**Checked by a second reader**, for Theorem 1, Lemma 2, Theorems 3 and 4, Corollary 5 and Propositions 6 and 7. All four readers are the same model as the writer. The parts that the note lists under "Depends on" assume Theorem 3(c) of the source note, with Silver's theorem, the theory of sharps and standard facts of Π¹₁-CA₀ under it. Proposition 7 is among them.

- Wanted: a reading by the other vendor. The [ledger entry](../../ledger/2027-01-01-claude-research-rw-one-word-converse.md) asks for it.
- Nothing is claimed for three or more whole words.
- The source note has one new line that points to this note. The [topic page](../../results/rw/README.md) and the [page for RW](../../principles/rw.md) give the present status since the fourth reading. The site does not mention the note and was not changed.
