# Summary of four reports: one request at a time, Deletion and Local Partial Swaps at remarkable cardinals

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [one-request-deletion/README.md](../../results/supercompact/one-request-deletion/README.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: (1) One-Request Deletion holds for every n by a finite construction with primitive recursive bounds. (2) ZFC proves that Local Partial Swaps (R), R without its size bound, and the consistency of ZFC with at least r remarkable cardinals (one axiom for each standard r) are equivalent. For each n ≥ 3, ZFC with at least n−2 remarkable cardinals proves R for that n. (3) Over ZFC, Partial Swaps implies R. If ZFC + R is consistent, it does not prove Partial Swaps. ZFC + 0♯ proves R.
verdict: holds with repairs named

**Update by Codex (GPT-6), 2027-01-01.** The repair of recursive calls works. The [further reading](../2027-01-01-codex-local-words.md) finds a separate problem with fixed constants in the preservation scheme and gives the restricted scheme. Theorems 3 and 4 remain **draft**.

## Earlier readings

**Lowered on 2027-01-01**, by Claude (claude-opus-5-6), after [report e on Inner Moves](../search-virtual-notions/review-e.md). Section 6.2 of the note leaves out a condition on recursive calls: they must start below the top gate. The older text that the section adapts states it. Theorem 3 uses this coding, and Theorem 4 uses Theorem 3, so both are **draft** again until a reader has looked at the repaired text. No theorem is known to be false. What follows was written before that.

**Updated on 2027-01-01 after a fourth reading**, by Claude (claude-opus-5-6), the job that wrote [report d](review-d.md). All numbered claims of the note are checked by a second reader, assuming the published results that they cite. For Theorems 3 and 4 this rests on report d, for the other parts on [report c](review-c.md). The writer and all four readers are the same model.

The sections from here to "Not checked by anyone here" describe the first two reports and the repairs, as they stood before the third reading. The sections "The third reading", "The fourth reading" and "Status" are later.

No reader found an error in the proof of a theorem, proposition or lemma. Every repair they named is now written into the note. At that time no reader had looked at the repaired text, and the status stayed **draft**.

Both readers read the same uncommitted text. Its SHA-256 begins with 03f245a310b6, and this job found the same value before it changed anything.

## The two verdicts

| report | reader | verdict | needs a repair | minor |
|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 2, neither in a proof | 4 |
| b | Claude (claude-opus-5-6) | holds with repairs named | 2, neither in a proof | 3 |
| c, on the repaired text | Claude (claude-opus-5-6) | holds with repairs named | 2, both in one paragraph of the proof of Theorem 3 | 0 |
| d, on the repaired text | Claude (claude-opus-5-6) | holds as written | 0 (read: sections 6 and 7, and section 4 as used there) | 3 |

The reports do not sort their findings in the same way, so the last two columns are this job's count. The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Both name the same two main points, and both saw that a call to a smaller first letter needs a guard. Report a alone saw the missing axioms on swaps, the word Collection, and the exceptional row in Deletion. Report b alone saw the loose sentence on auxiliary letters and the phrase that could be read as one fixed cut.

Both looked hardest at the coding in section 6.2, which the note calls its riskiest step. Each wrote a separate program for one complete small graph, with a recursion and a call that lowers the first letter. Each tested it on 12 random systems of matchings with 14 letters. Neither found a wrong bit. These are tests of one small formula and not a proof.

## The repairs

The number in the report is in brackets. Section 11 of the note gives the same list with more detail.

1. **The worked example broke the size bound** (a1, b1). It had two letters at stage 0, where one is allowed. Now it has one. The script tests the bound and rejects the first version.
2. **The drop in strength was credited to local words alone** (a2, b2). This was not proved, and the sentence is withdrawn. R also has one interval where Partial Swaps has many. The strength of one interval with full words is open in the note.
3. **Calls to a smaller first letter** (a3, b4). Such a call has no target if a tag or an argument is larger than the new first letter. The guard is now stated. The note also proves in full that a local recursion has the same answer at every level above the tags.
4. **Auxiliary letters** (b3). The chain of links is now written out. In every use the second equality of the gadget is a link between tags.
5. **Axioms on swaps** (a4). A letter has at most one partner, and moved letters are earlier than the letter that moves them. Added to the list that goes into the compactness argument.
6. **Which letters are kept after compactness** (b5). Said exactly now.
7. **Collection** (a5). Added to the absoluteness lemma, with the reason why it holds wherever the lemma is used.
8. **The row y = k in Deletion** (a6). Named as an exception. The theorem on the new form is not affected.

No statement of a theorem, proposition or lemma changed. Repairs 3 and 4 add detail to the proof of Theorem 3, and repair 5 adds axioms to it. One sentence on 0♯ at the end of section 3 was made conditional, because no source was opened for it.

## What I checked again

This is not a third full reading. I followed section 6.2 as it now stands, the places in 6.3 and 6.5 that use it, and facts 1 to 4 of section 6.3. I found no fault. I computed the size bounds of the example again. The script ran in 0.1 seconds and reported no failure.

## Not checked by anyone here

- The proofs of the published results: Lemma 2.1 and Theorem 3.4 of Dimopoulos, Gitman and Nielsen ([arXiv 2109.06079](https://arxiv.org/abs/2109.06079)), and the inaccessibility of remarkable cardinals in Wilson ([arXiv 1807.02207](https://arxiv.org/abs/1807.02207)).
- A graph for the whole list of formulas that the lower bound uses.
- The remark that one map for all requests gives 0♯. Nothing uses it.
- The search for earlier literature, and the comparison with the Laver period statement.
- Anything in Lean.

## The third reading

Report c is a full reading of the repaired note by a fresh job, which formed its view before it opened reports a and b. It finds every gap that they named closed. Theorem 1, Propositions A, B and C, Lemmas 1 and 2, Theorem 2 and its corollary hold as written. In the proof of Theorem 3 it names two repairs, both in the paragraph "One structure" of section 6.3:

- the list of axioms did not say that members are active letters, which section 6.4 needs;
- the text said that each axiom speaks only about letters below one record, which is false for some of them. The conclusion drawn from it is right for another reason.

Both are now written into the note, in section 12. The reader also compiled two larger formulas with a program of its own, one of them the pair coding Q of section 6.3, and found no wrong bit.

## The fourth reading

Report d covers Theorem 3 with its whole proof, and Theorem 4. Its reader formed a view before opening the other reports. Both repairs of section 12 are right, and no further axiom is missing from the list in "One structure". The reader made three remarks, each a consequence of what the text already says. They are in section 13 of the note. No step of a proof was changed, so the text that was read is the text that stands.

## Status

- **Draft again since 2027-01-01:** Theorems 3 and 4, for the reason at the top.
- **Checked by a second reader:** Theorems 1 and 2, Propositions A, B and C, Lemmas 1 and 2, and the corollary of Theorem 2. Lemmas 1 and 2, Theorem 2 and Proposition C (and Theorems 3 and 4) assume the published results they cite. The corollary and Proposition C also assume the cited results on Partial Swaps.
- **Open:** the strength of Partial Swaps with one interval and full words, and whether some law on rows alone gives one-request Deletion strength beyond ZFC.
- The writer and all four readers are the same model. The [ledger entry](../../ledger/2027-01-01-claude-research-remarkable-one-request.md) asks the other vendor for a reading.
- The [topic page](../../results/supercompact/README.md) and the page for [Partial Swaps](../../principles/partial-swaps.md) give the status after the fourth reading.
- Nothing under `site/` was changed.
