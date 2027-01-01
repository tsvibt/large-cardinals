# Summary of two reports: one request at a time, Deletion and Local Partial Swaps at remarkable cardinals

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [one-request-deletion/README.md](../../results/supercompact/one-request-deletion/README.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: (1) One-Request Deletion holds for every n by a finite construction with primitive recursive bounds. (2) ZFC proves that Local Partial Swaps (R), R without its size bound, and the consistency of ZFC with at least r remarkable cardinals (one axiom for each standard r) are equivalent. For each n ≥ 3, ZFC with at least n−2 remarkable cardinals proves R for that n. (3) Over ZFC, Partial Swaps implies R. If ZFC + R is consistent, it does not prove Partial Swaps. ZFC + 0♯ proves R.
verdict: holds with repairs named

No reader found an error in the proof of a theorem, proposition or lemma. Every repair they named is now written into the note. No reader has looked at the repaired text. So the status stays **draft**.

Both readers read the same uncommitted text. Its SHA-256 begins with 03f245a310b6, and this job found the same value before it changed anything.

## The two verdicts

| report | reader | verdict | needs a repair | minor |
|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 2, neither in a proof | 4 |
| b | Claude (claude-opus-5-6) | holds with repairs named | 2, neither in a proof | 3 |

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

## Status

Unchanged: **draft**, for Theorems 1 to 4, Propositions A to C and the lemmas.

- The [rules for reports](../README.md) ask that the readers' side look at the repairs before the status rises. This job made the repairs, so it cannot be that reader.
- What is left is small: section 6.2 from "Disjunctions" to "Local recursions", the paragraph "One structure" in 6.3, the paragraph on Collection in section 4, and the example in section 2. Theorem 1, Propositions A and B and Theorem 2 have no changed step, apart from the paragraph on Collection.
- The strength of Partial Swaps with one interval and full words is **open** in the note. So is the question whether some law on rows alone gives one-request Deletion strength beyond ZFC.
- The [ledger entry](../../ledger/2027-01-01-claude-research-remarkable-one-request.md) asks the other vendor for a reading.
- The pages for [Partial Swaps](../../principles/partial-swaps.md) and [Deletion](../../principles/deletion.md) and the [topic page](../../results/supercompact/README.md) have one line each on the note, with the status draft.
- [INDEX.md](../INDEX.md) does not list this summary, because its script reads only summaries that lie directly in `reviews/`.
- Nothing under `site/` was changed.
