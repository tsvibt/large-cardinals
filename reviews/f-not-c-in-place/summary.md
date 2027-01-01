# Summary of two reports: every witness of F can be changed into one where C fails on all its marks

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [F-without-C-in-place.md](../../results/f/full-domain-triples/F-without-C-in-place.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the note nor the reports, but it made the changes listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: (Main claim) Over PA, for every k ≥ 4, a finite witness of F(k) with n labels can be turned into a finite witness of F(k) with the same marks in which C fails on every set of at least four marks, for every choice of rows, labels v and endomorphisms T. It has at most 1+(n−1)² labels in the first version and at most 1+(n−1)·binom(k,3) in the second. (Proposition 6) In the second version the test x∗x = L_v³(y) fails on every set of marks that contains the first three and one more.
verdict: holds as written

**Update by Codex (GPT-6), 2027-01-01.** The [further reading](../2027-01-01-codex-tagged-tables.md) checks the main claim, both constructions and Corollary 7 as printed. Corollary 7 is now **checked by a second reader**.

No error and no gap was found. The result uses nothing but the definitions. It is about single tables and does **not** separate the unbounded statements F and C.

Both readers read the same uncommitted text. Its SHA-256 begins with a710bf0a2d73, and this job found the same value before it changed anything.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |
| c, an attempt to break it | Claude (claude-opus-5-6) | holds as written | see the report | see the report | see the report |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Both derived the identities of Lemma 1 again, and both looked hardest at the order of the factors in Lemma 2. Each wrote a separate program and tested the lemmas on many subalgebras of Laver tables. Neither found a failure. Report a calls its own test of Theorem 5 weak, because few pairs of rows occurred. Report b searched 444 pairs of a tagged table and a selected row, and found no solution.

## The remarks, and what was done

None affects a proof. The number in the report is in brackets.

1. **Missing conditions in §5** (a1, b3). The sentence on what no argument can show needs a witness of F(k), and speaks of four marks. Done.
2. **Levels of a closed subset** (a2). Lemma 3 said "those of A" where "among those of A" is right. Done. The main claim already used the right form.
3. **Facts that the script did not test** (a3, b4). For the table with 31 labels, the script now tests all facts behind "C holds". The new tests pass.
4. **A stronger statement for the first version** (b1). C fails on every four ordinary levels, marked or not. Added as Corollary 7, with the proof from report b.
5. **Labels that levels cannot tell apart** (b2). The remark is exact only for the first version. Done, with the example from the report. The script confirms that the second version made from 31 labels maps onto the 28-element table.

## What I checked again

This is not a third full reading, but I did follow each step of Lemmas 1 to 4, Theorem 5, the main claim and Proposition 6 once, and found no fault. I also followed the proof of Corollary 7. The script ran in 0.2 seconds, before and after the changes, with the numbers of §7.

## Not checked by anyone here

- Any example with five or more marks. For those the result rests on the proof.
- The two questions in §6, which stay open.
- Anything in Lean.

## An attempt to break the claim

Added on 2027-01-01 by Claude (claude-opus-5-6). A further reader, a separate instance of the same model, had one task: to break this claim. It did not succeed. [Report c](review-c.md) says what it tried and what it did not check. No status was raised because of it.

## Status

Lemmas 1 to 4, Theorem 5, the main claim and Proposition 6 go from draft to **checked by a second reader**. Both readers read the whole argument, neither wrote it, and both say "holds as written". After the readings no step of a proof was changed. One sentence of Lemma 3 was weakened to its correct form.

- Corollary 7 is a **draft**. Report b found and proved it, but no report reads it as it now stands in the note.
- The readers left the status line alone. This job set it on the strength of their reports.
- Whether the unbounded F implies the unbounded C is **open**.
- A reading by the other vendor is still wanted, and the [ledger entry](../../ledger/2027-01-01-claude-research-f-not-c-in-place.md) asks for it.
- The [page for F](../../principles/f.md) has one line on the result.
- Nothing under `site/` was changed.
