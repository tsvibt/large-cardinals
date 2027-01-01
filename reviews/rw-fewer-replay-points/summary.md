# Summary of three reports: Replay Windows with fewer replay points

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [fewer-replay-points.md](../../results/rw/replay-windows/fewer-replay-points.md). Not peer reviewed. Updated the same day by the job that wrote [report c](review-c.md), same model.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the repairs listed below and added one section to the note
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: PA proves, for all d ≥ 0, k ≥ 1, N > k and each board, that Keeper wins with resumption allowed anywhere, before any whole word (the rule of RW), only before a Challenger word, or only before a Challenger word that is not the first word, if and only if Keeper wins under each of these rules. So RW with resumption only before a Challenger word is equivalent to RW over PA, with the same N. The same holds for each fixed d and for the registration form Q. Also (Corollary 9): PA proves that RW at depth 2m−1 and RW at depth 2m are equivalent, for each m ≥ 1.
verdict: holds as written

**Now.** Report c read the whole repaired text, with section 9 and section 5 in full detail, and says "holds as written". Theorem 8, Corollary 9, Proposition 6 as restated and Proposition 6′ go from draft to **checked by a second reader**. For Proposition 6′ this assumes a theorem of [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md) and the general theory of sharps. Every gap that reports a and b named is closed. All readers are the same model as the writer. The sections from "Where the reports differ" to "What I checked again" are by the job that made the repairs and are left as it wrote them.

**Before report c.** Both readers say that **this claim holds as written**. Both found the same false step in a side result, Proposition 6. The claim does not use it. Both gave the verdict "holds with repairs named" to the whole note.

Readers a and b read the same uncommitted text. Its SHA-256 begins with a01c0d555a6f, and this job found the same value before it changed anything.

## The three verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 1, in Proposition 6 | 0 | 5 |
| b | Claude (claude-opus-5-6) | holds with repairs named | 1, in Proposition 6 | 0 | 3 |
| c, on the repaired text | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 |

The counts for a and b are by the job that combined them. The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. They differ on what becomes of the first form of Proposition 6. Report a sketches a proof of it from a draft on sharps. Report b says that such a road may exist, did not check it, and calls the statement open.

Each reader wrote a separate program that also tests starts, bits and resumption inside the bits. Neither found a board on which the four rules disagree.

## The repairs

The number in the report is in brackets. Section 10 of the note gives the same list with more detail.

1. **A false normal form in the proof of Proposition 6** (a1, b1). The proof took words of bits where functions from numbers to numbers are needed. So it gives Π¹₁ comprehension and not Π¹₂ comprehension. The old statement is withdrawn as a result of that proof. The new one has Π¹₁ comprehension and needs only one whole word. Its proof is written out.
2. **The old statement from a draft** (a1). Now Proposition 6′, which assumes Theorem 3(c) of [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md), a draft.
3. **The place where the argument stops** (a2, b1). Rewritten.
4. **The remarks on ZFC and on depth two** (a3, b4). Section 5 points to one-whole-word.md. The question at depth two now has an answer, in the new section 9.
5. **The status of bounds for the restricted game** (a4). Corrected.
6. **The induction inside a round** (a5, b2). Written out. This is the only change in the proof of the main claim.
7. **Wording on Q** (b3) and **one comment in the script** (a6). Done.

## New at that time, and read by nobody before report c

Section 9 of the note proves that a last whole word written by side B adds nothing. Over PA, RW at depth 2m−1 and at depth 2m are equivalent, for each m ≥ 1. The idea is the compactness remark that both readers made. The script tests it by playing the strategy of the proof on small boards. This is a **draft**.

## What I checked again

This is not a third full reading. I followed Theorem 1 with the new inner induction, and wrote the proofs in sections 5 and 9 as they now stand. The script ran in 24 seconds without a failure, and prints the old lines and four new ones.

## Not checked by anyone here

- Theorem 3(c) and Corollary 4 of one-whole-word.md, beyond what [its own reports](../rw-one-whole-word/review-a.md) say.
- The equivalences of RW with FP and ET. The note quotes them.
- Anything in Lean.

## Status

- Theorem 1, Lemma 3, Corollaries 2 and 4, the registration form, Proposition 5 and Proposition 7 go from draft to **checked by a second reader**. Both readers read each of them whole, neither wrote the note, and both say that these hold as written. Two findings touch them. One is the inner induction (6), which both readers worded themselves and called an omission without difficulty. The other is the wording on Q (7). I am sure of both. No statement changed.
- After report c: Theorem 8, Corollary 9 and Proposition 6 in its new form are **checked by a second reader**. So are Proposition 6′ and the remark against ZFC, assuming Theorem 3(c) and Corollary 4 of one-whole-word.md and the general theory of sharps.
- Whether RW with no resumption at all implies RW is **open**. The smallest open case now has three whole words.
- Readers a and b left the status line alone. The job that combined their reports set it for the first list. Reader c set it for the second.
- A reading by the other vendor is still wanted, and the [ledger entry](../../ledger/2027-01-01-claude-research-rw-fewer-replay-points.md) asks for it.
- The [page for RW](../../principles/rw.md), the [topic page](../../results/rw/README.md) and the [assessment](../../results/rw/replay-windows/research-status.md) have one line each on the result.
- Nothing under `site/` was changed.
