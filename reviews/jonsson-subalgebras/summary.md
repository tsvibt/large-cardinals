# Summary of three reports: Jónsson cardinals and boards with a shifted copy inside

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [jonsson-subalgebras/README.md](../../results/measurable/jonsson-subalgebras/README.md). Extended the same day by the writer of [report c](review-c.md), a third reader (same model): see [Third reading](#third-reading), which replaces the older status lines. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: (1) ZFC proves that a Jónsson, a Rowbottom or an ω-Erdős cardinal implies Full Shift, and that one p-subtle cardinal implies Closed Shift with p steps. PA proves that Σ⁰₁ soundness of T implies Closed Shift. (2) PA proves that Marked Shift is equivalent to F₃, the statement of Lemma 5.3 in Friedman 1998, so Full Shift and Closed Shift imply it. (3) ZFC proves the version with omitted values and no agreement of scores (Theorem 4). (4) New, from report b: one 2p-subtle cardinal implies Full Shift with p steps.
verdict: holds with repairs named. This is the verdict on the first text. The third reading finds that every theorem of the revised text holds as written

Both readers say that Lemma 1, Theorem 2 as it then stood, Theorem 3 and Theorem 4 hold as written. Their repairs concern side remarks. Claim (4) was not in the text they read. Report b proves it in its first finding.

Both readers read the same uncommitted text. Its SHA-256 begins with e626578ca85a, and this job found the same value before it changed anything.

## The two verdicts

| report | reader | verdict | needs a repair | minor | answers an open question |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 2, neither in a proof | 4 | 1 |
| b | Claude (claude-opus-5-6) | holds with repairs named | 3, none in a proof | 3 | 1 |
| c, on the revised text | Claude (claude-opus-5-6) | theorems: holds as written. Two side sentences: holds with repairs named | 2, neither in a proof, both made | 0 | 0 |

The reports do not sort their findings in the same way, so the last three columns are this job's count. The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Both found the false sentence on agreement without omission, the false remark on statements about marks alone, and the unstated dependence of the remark on CS. Report b alone saw that the opening sentence on copies is false for arbitrary structures. Report a alone saw the missing reason in Theorem 4 and the restricted rules in the script.

Both found that finite subtlety proves Full Shift, which the note had called open. Their arguments are different. Report b uses a 2p-subtle cardinal and the proof of the note with more homogeneous points. Report a uses a (3p+2)-ineffable cardinal and an exchange of late indiscernibles. The note now gives the argument of report b.

## The repairs

The number in the report is in brackets. Section 10 of the note gives the same list with more detail.

1. **Full Shift from finite subtlety** (b1, a7). Added as Theorem 2 (d). The judgement, the chain of implications, the table and the list of open questions are changed to match.
2. **Agreement without omission** (a1, b2). False for p ≥ 2 as worded. Corrected: all the clauses that move a mark must be dropped.
3. **Statements about marks alone** (a2, b4). The condition (★) is not a theorem for operations given in advance. This is now shown, and the weaker theorem of ZFC is stated and proved.
4. **Copies of arbitrary structures** (b3). The sentence is restricted to operations that the order determines. A counterexample is given for the general claim.
5. **CS and Marked Shift** (a3, b5). The dependence on a draft is stated in the header and in the text.
6. **Regularity of ω-Erdős cardinals** (b6). Source given, and opened for this purpose.
7. **Theorem 4** (a6). One sentence of its proof used a fact that Lemma 1 proves for another set. The reason why the same induction applies is now given.
8. **The obstacle in section 9** (a5). "Below e_p" and not "below e_{p−1}".
9. **The script** (a4). It now lists all order patterns for k = 2, and searches for Full Shift too.
10. **The variant without fixed points** (b7). Added as Proposition 5.

## What I checked again

This is not a third full reading. I followed the proof of Theorem 2 (d) line by line, with the parts of Lemma 1 that it uses, and found no fault. The point that carries it is that a point of the board below e_p has been moved at most p − 1 times, so 2p points are enough to define it. I also followed the step from i − 1 to i in Theorem 3, and Proposition 5. The changed script ran in 9 seconds without a failure. For k = t = 1, Full Shift and Closed Shift need the same least numbers of points, as report b had found with its own program.

## Third reading

[Report c](review-c.md) read the whole revised note, before it opened the two reports. Its reader wrote no part of the note. It is the same model as the writer and the other readers.

- Theorem 2 (d) holds as written, and so do its consequences: U proves Full Shift, and over PA Σ⁰₁ soundness of T implies Full Shift.
- Proposition 5, the example in section 1, the ZFC theorem in section 2 and the reason added to the proof of Theorem 4 hold as written.
- Every gap named by reports a and b is closed, with one remainder. The repaired opening sentence of section 1 was still too wide. It is corrected now.
- One more small repair: the limit from above is stated for recursively axiomatized theories.

Section 11 of the note lists these changes.

## Not checked by anyone here

- Friedman's argument after Lemma 5.3, and so Con(T).
- The equivalence of the two forms of the Jónsson property, and the proof that ω-Erdős cardinals are inaccessible. Both are taken from published sources or the definitions pages.
- The literature search, Friedman's later texts on shifts, and priority.
- Anything in Lean.

## Status

- **Checked by a second reader:** the implications, the example and the chain of closed sets in section 2, Lemma 1, Theorem 2 (a) to (c) with the consequences for Closed Shift, Theorem 3 and Theorem 4. Readers a and b read these arguments, neither wrote them, and both say that they hold as written. Reader c agrees. Only two repairs touch them: the source in the proof of (b), and the reason in the proof of Theorem 4. Each is one or two sentences. I am sure of both.
- **Checked by a second reader, by report c only:** Theorem 2 (d) with its consequences for Full Shift, Proposition 5, the example in section 1 and the ZFC theorem at the start of section 2. They were drafts until the third reading.
- **Draft:** the step to Con(T) and what uses it, and the remark on CS.
- **Open:** whether a p-subtle cardinal proves Full Shift with p steps, whether Closed Shift implies Full Shift, whether F₃ implies Closed Shift, and whether any of them is equivalent to Σ⁰₁ soundness of T.
- Readers a and b left the status line alone. The job that combined their reports set it. Reader c changed it after the third reading.
- The [ledger entry](../../ledger/2027-01-01-claude-research-jonsson-subalgebras.md) asks the other vendor for a reading.
- The [topic page](../../results/measurable/README.md) has one line on the note. No principle page states anything that changes.
- [INDEX.md](../INDEX.md) does not list this summary, because its script reads only summaries that lie directly in `reviews/`.
- Nothing under `site/` was changed.
