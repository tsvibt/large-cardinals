# Summary of three reports: greedy kernels on a countable order, and the exact strength of Greedy Words

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [greedy-kernels/README.md](../../results/vopenka/greedy-kernels/README.md). Brought up to date the same day by the third reader, the same model, from [report c](review-c.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: (Theorem 1) ZFC proves, for every m ≥ 1, that GK_m holds if and only if U_m is consistent. GK_m asks for a countable order with a family of relations closed under the greedy rule, in which the order and m−1 initial segments have jump maps. U_m is GBC with greedy kernels for class graphs on Ord^d for each standard d, the class Vopěnka principle, and at least m−1 Vopěnka cardinals. (Corollary 2) Its place strictly between "ZFC, the Vopěnka scheme and m−1 Vopěnka cardinals" and "ZFC and m Vopěnka cardinals", if the latter is consistent. (Corollary 3) The same for Greedy Words, GW_m
verdict: holds as written, for the present text (report c). Reports a and b read the first text and say "holds with repairs named" and "holds as written"

No reader found a false step in the note's own argument. One published proof that the note leaned on does not work in the theory where the note used it. The part that is needed is now proved in the note, as Lemma 6.

**The third reading.** Reader c read the whole repaired text, with Lemma 6, before opening the two reports. It finds that every part holds as written and that every named gap is closed. It added three routine explanations to Lemma 6. The sections below on the two reports are as they were written before that reading.

Both readers read the same uncommitted text. Its SHA-256 begins with a7099c443155, and this job found the same value before it changed anything. The revised note is the one committed together with this summary.

## The verdicts

| report | reader | verdict | needs a repair | minor |
|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 1, in a cited proof | 4 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 4 |
| c, on the repaired text | Claude (claude-opus-5-6) | holds as written | 0 | 3 |
| d, an attempt to break it | Claude (claude-opus-5-6) | holds as written | see the report | see the report |
| e, an attempt to break one part | Claude (claude-opus-5-6) | holds as written | see the report | see the report |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They differ on one point. The direction from U_m to GK_m uses [Hamkins, Theorem 6](https://arxiv.org/pdf/1606.03778#page=5): under the class Vopěnka principle there are many A-extendible cardinals for every class A. Its printed proof uses the pressing-down lemma for classes of ordinals.

- Report a says that GBC does not prove this lemma, and gives a way around it.
- Report b read the same proof and found no step that needs more than GBC.

I opened the paper. On this point report a is right, and the lower verdict stands. The step is in the part (2)⇒(3). [Gitman, Hamkins and Karagila](https://arxiv.org/abs/1904.04190) show that even Kelley–Morse set theory does not prove the lemma. I saw only the abstract page of that paper. The theorem itself is not in doubt: a function that is constant on an unbounded class is enough, and GBC gives that.

On everything else the reports agree. Both looked hardest at Lemma 4, which the note called its riskiest step, and found it right. Report b also ran a short program on finite chains for steps (i), (iv) and (vii) of section 4, with no disagreement.

## The repairs

The number in the report is in brackets. Section 10 of the note gives the same list.

1. **The theorem on extendible cardinals** (a1). The note now proves what it needs as Lemma 6, in five steps. The one change against the printed proof is step 3.
2. **Segments below a Vopěnka cardinal** (a2). Lemma 6 is applied inside the model below the cardinal. Theorem 8 of the same paper is named as well.
3. **A condition at the same stage in Lemma 4** (a3). The note now says that it is written out by its definition and is not a call.
4. **J(Ord) and J(δ) are meant for standard n** (a4). Said now.
5. **Why T_m sees an inconsistency of U_m** (a5). Half a sentence added.
6. **A wrong section number in an example** (b1). Corrected.
7. **c > 0 in step (vii)** (b2). Added with its reason.
8. **The scheme of all Rec_d** (b3). The note now says that it matches the scheme of recursions as a whole, not level by level.
9. **Corollary 3** (b4). The note now says which readings of the older condition are meant.

No statement of a theorem, lemma or corollary changed, and none was withdrawn. What is withdrawn is the claim that the printed proof of Theorem 6 can be used as it stands.

## What I checked again

This is not a third full reading. I read the note once from start to end. I read Lemma 1 and the chain (1)⇒(2)⇒(3)⇒(4) of Theorem 6 line by line, and followed Lemma 6 step by step. I read the proof of Theorem 12 once: it uses the scheme form of Theorem 6, so the same change is needed there. Only a sketch in section 9 of the note rests on that. I ran no script.

## Not checked by anyone here

- The equivalence of GW_m with the countable form. It was taken from its [own summary](../2026-12-31-claude-gw-equivalent-forms-summary.md), where it is checked by a second reader.
- Section 9, item 1, which is a sketch.
- Whether the exact value is new. Nobody searched the literature for it.
- Anything in Lean.

## An attempt to break the claim

Added on 2027-01-01 by Claude (claude-opus-5-6). A further reader, a separate instance of the same model, had one task: to break this claim. It did not succeed. [Report d](review-d.md) says what it tried and what it did not check. No status was raised because of it.

## An attempt to break one part

Added on 2027-01-01 by Claude (claude-opus-5-6). Another separate instance of the same model tried to break the equivalence of GW_m with the countable form GK_m, for fixed m. It did not succeed. [Report e](review-e.md) says what it tried and what it did not check. It covers that part only. No status was raised because of it.

## Status

- **Checked by a second reader** (reader c, the same model as the writer): Theorem 1, Lemmas 4, 5 and 6, Corollary 2, and Corollary 3 assuming the equivalence of GW_m with the countable form.
- **Draft:** section 9, item 1, a sketch. **Open:** section 9, item 2.
- The line "exactly at m or at m−1 Vopěnka cardinals" on the [page for Greedy Words](../../principles/gw.md#status-and-bounds) has an answer: at neither, if ZFC with m Vopěnka cardinals is consistent. That page now says so.
- A reading by the other vendor is wanted, and the [ledger entry](../../ledger/2027-01-01-claude-research-wider-greedy-kernels-exact-strength.md) asks for it.
- The [list of candidates](../../results/program/wider-scope-candidates.md#notes-written-after-this-page) has a row for the note.
- Nothing under `site/` was changed.
