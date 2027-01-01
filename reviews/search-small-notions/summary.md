# Summary of three reports: two Ramsey lengths, a countable statement for weakly compact cardinals, and its exact strength

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [Two Ramsey lengths](../../results/weakly-compact/ramsey-lengths/README.md). Brought up to date the same day by the third reader, the same model, from [report c](review-c.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: RL_m says that some countable linear order, with a countable family of relations closed under one greedy rule, has the Ramsey property for pairs on its whole length and on m proper initial segments. ZFC proves that RL_m is equivalent to the consistency of M_m, which is ZFC with m-1 weakly compact cardinals and, above them, an n-Mahlo cardinal for each standard n. If ZFC with m weakly compact cardinals is consistent, RL_m lies strictly between the consistency of ZFC with m-1 and with m of them.
verdict: holds as written, for the present text (report c). Reports a and b read the first text and say "holds as written" and "holds with repairs named"

**The third reading.** Reader c read the whole repaired text, with Proposition 4 and the new proof of Corollary 3 (2), before opening the two reports. It finds that every part holds as written and that every named gap is closed. It added two half sentences of explanation. The sections below on the two reports are as they were written before that reading, apart from the table and the last two sections.

The verdicts of reports a and b are for the first version. Both readers went through the whole note, and neither found a gap in the proofs of Theorem 1, Theorem 2 and Corollary 3. Both found the same wrong clause in a definition of section 5. Every finding is answered in the note. When this was written nobody had read the repaired text, and the status stayed draft until report c.

Both readers read the same uncommitted text. Its SHA-256 begins with 45de02ec5150, and this job found the same value before it changed anything. The revised note is the one committed together with this summary.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 1, wrong advice in section 10 (with an answer to an open question) | 0 | 3 |
| b | Claude (claude-opus-5-6) | holds with repairs named | 1, in section 5 | 1, a remark outside the theorems | 3 |
| c, on the repaired text | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 2 |

The counts are this job's. The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. They weigh the wrong clause in section 5 differently. Report a calls it a slip, because the definition just before it is right. Report b found by a small computation that the clause, taken literally, gives a wrong truth value, and asks for a repair. The lower verdict stands.

Report a alone answered the question that the note called its smallest open one. Report b alone saw that a remark on the recursions Rec_d had no proof.

## The repairs

The number in the report is in brackets. Section 12 of the note gives the same list with more detail.

1. **The quantifier in Sat** (a4, b1). It ranges over the points below γ that lie in A. The recursion stays guarded, and nothing after it changes.
2. **Two proper Ramsey lengths** (a1). This is now Proposition 4: to ask for m+1 proper Ramsey lengths, with nothing asked of the whole order, is equivalent to RL_m. So ZFC does not prove that two proper lengths give the consistency of ZFC with one weakly compact cardinal, if that theory is consistent. This job changed one step of the argument in report a: all tests are restricted to the segment, not only the relations of the family.
3. **Advice in section 10** (a1). To place the cardinal strictly inside the board is not enough. The text now names another Ramsey length above it.
4. **Inaccessibility** (a2, b3). Corollary 3 (2) used that a weakly compact cardinal is inaccessible without saying so. The new proof needs only the partition property.
5. **"The recursions add nothing in consistency strength"** (b2). Now a remark outside the theorems. It rests on a theorem of Enayat.
6. **Strictness** (b4). The summary at the top now carries the hypothesis that the larger theory is consistent.
7. **Use of regularity of the whole order** (b5). The list is completed.
8. **Codes of tuples in Rec_d** (a3). The missing line is added.
9. **Short steps.** Four steps that the readers filled in are now written out.

No statement of Theorem 1, Theorem 2 or Corollary 3 changed. None was withdrawn.

## New in the repaired text

Proposition 4, the new proof of Corollary 3 (2), and the remark on Rec_d. The ideas come from the reports. This job wrote them out.

## What I checked again

This is not a third full reading. I went through the changed passages and the steps that use them: the recursion of section 5, Lemma 7, (5.3), (6.1), Rec_d in section 6, Corollary 3, Proposition 4 and the remark. I read Definitions 2.4.3 and 2.4.10 and Theorem 2.4.12 of Enayat's paper in the HTML text of arXiv 2008.07706. They say what the remark needs.

## Not checked by anyone here

- The proof of Enayat's theorem, and his paper of 2004, which was not opened. Theorems 1 and 2, Corollary 3 and Proposition 4 do not use it.
- Friedman's announcements. The comparison rests on the literature page here.
- The claim that no earlier statement is known for m ≥ 2. It rests on one short search.
- Anything in Lean. Reports b and c describe small scripts for finite checks. They are not in the repository.

## Status

- **Checked by a second reader** (reader c, the same model as the writer): Theorems 1 and 2, Corollary 3 and Proposition 4. Also the remark on Rec_d, assuming Enayat's theorem as printed.
- **Open:** how strong one Ramsey length above ω is when the whole order is only asked to be regular. Also open: a finite form.
- Wanted: a reading by the other vendor. The [ledger entry](../../ledger/2027-01-01-claude-research-search-small-notions.md) asks for it.
- The [list of candidates](../../results/program/wider-scope-candidates.md) has one new row for the note. The topic page and the site were not changed.
