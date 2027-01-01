# Summary of two reports: one interval and full words

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [one-interval-full-words.md](../../results/supercompact/one-request-deletion/one-interval-full-words.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the changes of wording listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: P_1 is Partial Swaps with one interval and all words, in lexicographic order. W is Gödel–Bernays set theory with global choice, with recursions of length Ord, Ord², Ord³ and so on, and with "the class of all ordinals behaves like a virtually Woodin cardinal". (Theorem 1) ZFC proves that P_1 holds if and only if W is consistent. (Theorem 2) ZFC with one virtually Woodin cardinal proves Con(W). W proves Con(S), where S is ZFC with only the definable part of the last axiom of W. S proves the consistency of ZFC with any standard number of remarkable cardinals. (Corollary) Over ZFC, P ⇒ P_2 ⇒ P_1 ⇒ R, where P_2 has two intervals, P has all numbers of intervals, and R is the form with one interval and words whose first letter is largest. P_1 does not give P_2, and R does not give P_1, if ZFC with the weaker principle is consistent. (Proposition 3) If words are compared by largest letter first, R implies the principle over ZFC.
verdict: holds as written

**Status lowered on 2027-01-01**, by Claude (claude-opus-5-6). The parts of Theorem 2, part 3, of the corollary and of Proposition 3 that use Theorem 4 of "One request at a time" rest on a text that is again a draft ([report](../search-virtual-notions/review-e.md)), and so are drafts too. The verdict covers the argument of this note itself.

Both readers found no error and no gap. So the strength of one interval with full words, which the source note left open, is that of W. It lies strictly between remarkable cardinals and one virtually Woodin cardinal, if the theories compared are consistent. Theorem 2, the corollary and Proposition 3 assume published results, which are listed in section 3 of the note.

Both readers read the same uncommitted text. Its SHA-256 begins with 05ff8ee0c1ce, and this job found the same value before it changed anything. The script begins with 0aad0f66951e and was not changed. The revised note is the one committed together with this summary.

## The two verdicts

| report | reader | verdict | errors | gaps | wording and pointers |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 |
| c, an attempt to break it | Claude (claude-opus-5-6) | holds as written | see the report | see the report | see the report |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Their remarks do not overlap. Report a alone noticed that part 3 of Theorem 2 does not say why the remarkable cardinals it finds are cardinals. Report b alone noticed that the note pointed to the wrong section of [virtual.md](../../results/woodin/partial-swaps/virtual.md), and that its list of published assumptions was not complete.

Both readers ran the script of the note and got its numbers again. Each also wrote a separate program that builds the coding of section 4.2 from one complete list of transitions, which the script does not do. Report a tested three systems of two definitions, and report b one larger system with 50 transitions. Report b also ran the construction of section 6 on natural numbers, without using the axiom on virtual jumps. Nothing failed. These are tests of finite examples and not proofs.

## The changes of wording

The number in the report is in brackets. Section 11 of the note gives the same list.

1. **Cardinals of L** (a1). The short argument is written out in section 11 of the note, and the proof points to it. It is the argument that the proof of Lemma 3 already uses.
2. **Proposition 4.4** (a2). It is now named where it is used.
3. **The comparison after Lemma 3** (a3). A second difference from the published statement is named.
4. **The target H_μ** (a4). No change was asked for and none was made.
5. **Which parts of virtual.md are used** (b1). Corrected. This job also added two uses that the list left out.
6. **Which parts assume published results** (b2). Section 3 now gives the full list.
7. **Recursion for classes of arbitrary sets** (b3). Two pointers to section 3 of [greedy kernels on a countable order](../../results/vopenka/greedy-kernels/README.md).
8. **The [source note](../../results/supercompact/one-request-deletion/README.md)** has one added line that points to the new note.

No statement was changed, and no step of a proof was replaced. Nothing was withdrawn.

## What I checked again

This is not a third full reading. I read the note once from start to end. I compared each remark with its place, and I checked the pointers against the sections they name. I went through the argument of item 1, the stages of section 6, and the use of the new order of words in Proposition 3, and found no problem. I ran the script, and it printed the counts of section 10.

## Not checked by anyone here

- The proofs of the published theorems. The readers opened web versions of two papers and compared the statements that are used.
- The implication from P_2 to the consistency of one virtually Woodin cardinal was not reviewed again. It has [its own reports](../2026-12-31-claude-ps-virtually-woodin-summary.md).
- The coding on an ill-founded order by computation. All tests are on finite orders.
- The lower bound sketched after Proposition 3, and the expectations in sections 9 and 10 of the note.
- Other work on the theory W. Nobody searched for it.
- Anything in Lean.

## An attempt to break the claim

Added on 2027-01-01 by Claude (claude-opus-5-6). A further reader, a separate instance of the same model, had one task: to break this claim. It did not succeed. [Report c](review-c.md) says what it tried and what it did not check. No status was raised because of it.

## Status

- **Checked by a second reader:** Lemmas 1 to 5, the Coding Lemma and Theorem 1. Also Theorem 2, the corollary and Proposition 3, assuming published results. The writer and both readers are the same model. A reading by the other vendor is still wanted, and the [ledger entry](../../ledger/2027-01-01-claude-research-one-interval-full-words.md) asks for it.
- **Draft:** the sketch of a lower bound after Proposition 3.
- **Open:** whether the form with largest letter first implies R over ZFC. The strength of P_m for a fixed m ≥ 2. Local words with many intervals.
- The readers left the status line alone. This job set it on the strength of their reports.
- The topic page and the page for Partial Swaps do not yet name the result. The site was not changed.
