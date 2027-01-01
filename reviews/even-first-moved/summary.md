# Summary of three reports: even first moved numbers

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [even-first-moved.md](../../results/unf/one-infinite-family/even-first-moved.md). Not peer reviewed. Updated the same day by the job that wrote [report c](review-c.md), same model.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the changes listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: ID asks for one infinite family of finite sets with the row law that answers all requests (a,b). ID_A asks this only for first moved numbers a in A, and for all requests (b,b). The strength of ID_A for the even numbers is left open. Over RCA₀: (Theorem 1) for one primitive recursive ψ, ID_A holds, with a family computable from A, whenever [t, t+ψ(t)) misses A for infinitely many t. (Corollary) The natural numbers are the union of two disjoint primitive recursive sets for which RCA₀ proves ID_A. (Proposition 1) ID_A implies ID_{A−m}, so even and odd numbers have the same strength. (Propositions 2 and 3) An infinite closed set, or closed system of intervals, that contains its own answers gives ID. (Proposition 4) An odd number that is first moved by one good row is first moved by good rows with arbitrarily large domain. (Corollary of Proposition 2) If ID fails, then in every family the even numbers fail to be closed, or lack an answer in an even row, beyond every bound.
verdict: holds as written

**Now.** Report c read the whole repaired text and says "holds as written" for Theorem 1, its corollary, Propositions 1 to 4 and the corollary of Proposition 2. The status of these is now **checked by a second reader**, and every reader is the same model as the writer. One sentence in the opening summary of the note said more than the corollary of Proposition 2 proves, and is corrected. The question about the even numbers stays **open**. The sections from "Where reports a and b differ" to "What I checked again" are by the job that made the repairs and are left as it wrote them.

**Before report c.** Readers a and b found no error in the statements and proofs of Theorem 1, its corollary and Propositions 1 to 4. Both found the same false conclusion in the text after Proposition 2. It is withdrawn. A true statement with a proof has taken its place. Their verdict was "holds with repairs named", and the status stayed draft until the repaired text was read.

Readers a and b read the same uncommitted text. Its SHA-256 begins with 9f575a26053e, and this job found the same value before it changed anything. The revised note is the one committed together with the first version of this summary (b1e6633), and reader c read it there.

## The three verdicts

| report | reader | verdict | errors | gaps | wording and pointers |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 1, outside the proofs | 0 | 5 |
| b | Claude (claude-opus-5-6) | holds with repairs named | 2, outside the proofs | 0 | 4 |
| c, on the repaired text | Claude (claude-opus-5-6) | holds as written | 1, outside the proofs | 0 | 1 |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where reports a and b differ

They contradict each other on no step. Report b alone found that the interval [4,5] is too short for the sketch in section 7, and that Proposition 3 asks for more than its proof uses. Report a alone noticed that the computation in section 7 never applies to the bad case that it follows, and that two small facts are used without being named.

Both readers ran the script and got its numbers again. Each also wrote separate programs, and nothing failed. They tested the rule of Theorem 1 with the real growth in place of ψ, and Proposition 4 on thousands of pairs. Report b also tested Propositions 2 and 3 on about 1.7 million interval systems. These are tests of examples and not proofs.

## The changes

The number in the report is in brackets. Section 11 of the note gives the same list with reasons.

1. **The false conclusion after Proposition 2, withdrawn** (a1, b1). The first text went from "a weak theory does not prove that a closed set exists" to "no closed set exists". The sentences that rested on it are withdrawn too. The note now says what holds for theories and for models in which ID fails. New, with a proof: if ID fails, then in every family the closure of the even numbers fails beyond every bound (corollary of Proposition 2).
2. **Stretching in section 7** (b2). The sketch now asks for intervals with three numbers, or with two and an odd first entry.
3. **The computation in section 7** (a5). Its conditions and its limits are stated.
4. **Proposition 3** (b3). The hypothesis is weaker, and Proposition 2 is now a case of it. One case is added to the proof.
5. **Theorem 1** (a4). Two facts that the proof uses are now named.
6. **Small corrections** (a2, a3, a6, b4, b5, and a remark in report a). The status of the earlier note, the words "infinite complement", a missing reason, and a shorter way through the residue classes.
7. **The script** (b6). The conditions have the numbers of the note. A second part tests Proposition 4 on larger tables, the computation of section 7, the rule of Theorem 1, and the new corollary.
8. **The [earlier note](../../results/unf/one-infinite-family/four-first-moved.md)** has one added line that points to this note.

## What I checked again

This is not a third full reading. I went through the proof of Theorem 1, Propositions 2 and 3 with the changed hypothesis, and the computation in section 7, and found no problem. I ran the script with its new part, and it found no failure. I wrote the new corollary myself, so my check of it does not count as a reading.

## After report c

Reader c formed a verdict before opening reports a and b, and then compared. Every gap that they named is closed in the present text. One remainder was left of finding a1/b1. The opening summary repeated the new corollary without the case that an even row has a domain of odd size. The sentence now names all cases. Section 12 of the note lists this change.

## Not checked by anyone here

- The construction of the earlier note was read by all three readers, but not proved again line by line. It has its own [reports](../four-first-moved/summary.md).
- The plan in section 7 of the note. It is a sketch and proves nothing.
- Whether the results are known. Nobody searched the literature.
- Anything in Lean.

## Status

- **Checked by a second reader:** Theorem 1, its corollary, Propositions 1 to 4, and the corollary of Proposition 2, in the present text ([report c](review-c.md)). The writer and all three readers are the same model. A reading by the other vendor is wanted, and the [ledger entry](../../ledger/2027-01-01-claude-research-even-first-moved.md) asks for it.
- **Open:** the strength of ID_A for the even numbers, and for every other set with bounded gaps and infinite complement. Section 7 of the note is a sketch and has no status.
- The topic page and the page for Deletion do not yet name the result. The site was not changed.
