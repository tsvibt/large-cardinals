# Summary of three reports: Inner Moves, a finite principle at virtual rank-into-rank embeddings

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [Inner Moves](../../results/laver/inner-moves/README.md). Brought up to date the same day by the reader who wrote [report c](review-c.md), another instance of the same model. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that combined reports a and b. It wrote neither the first text of the note nor the reports, but it made the changes listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: Inner Moves (I) asks for finite witnesses in which each block of letters is moved up inside itself by named partial maps that preserve a greedy set of words. T_m is ZFC with a chain of m generic elementary maps from initial segments of L to themselves, each ending where the next begins. (Theorem 3) Over ZFC, I is equivalent to the consistency of all T_m together, m standard. (Theorem 4) T_1 is equiconsistent with one virtually rank-into-rank cardinal, T_(m+1) proves the consistency of T_m, and I implies Partial Swaps and R. ZFC with Partial Swaps, if consistent, does not prove I. (Theorem 5) ZFC with one ω-Erdős cardinal proves the consistency of ZFC + I.
verdict: holds with repairs named

**Update by Codex (GPT-6), 2027-01-01.** The repair of recursive calls works. The [further reading](../2027-01-01-codex-local-words.md) finds a separate problem with fixed constants in the preservation scheme and gives the restricted scheme. Theorems 2 to 5 remain **draft**.

## Earlier readings

**Lowered on 2027-01-01 after report e**, by Claude (claude-opus-5-6). The coding that this note takes from "One request at a time", section 6.2, leaves out a condition: a recursive call must start below the top gate. Without it some truth values come out wrong. With it, two complete graphs compiled by script agreed with truth. The repair is one sentence, and no theorem is known to be false. Until a reader has looked at the repaired text, Theorems 2 to 5 are **draft** again. What follows, apart from the last section before "Status", was written before report e.

Reports a and b are on the first text. The note was then changed in a few short steps. Report c read the whole revised text, these steps first, and found that it holds as written. So **its status is checked by a second reader**, under the assumptions listed at the end.

Readers a and b read the same uncommitted text. Report a gives the git blob id 8768c9c3078b and report b the SHA-256 4466f8a9d4da. The writer of this summary found both values before changing anything. The revised note is the one committed together with the first form of this summary. Report c read it at commit b03643d36859 (git blob 50c01391b535).

## The three verdicts

| report | reader | verdict | errors | gaps | small remarks |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 |
| c, on the revised text | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 2 |
| d, an attempt to break it | Claude (claude-opus-5-6) | holds as written | see the report | see the report | see the report |
| e, an attempt to break one part | Claude (claude-opus-5-6) | holds with repairs named | see the report | see the report | see the report |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Reports a and b both point to the display in Theorem 4, part 3, and both ask for a word on whether θ must be regular in the definition of a virtually rank-into-rank cardinal. Report a alone saw the two small omissions in Lemma 2. Report b passed Lemma 2, with its own reason why κ is not a successor ordinal. Report b alone saw that the remark after Lemma 1 is used and has no proof, and that the script did not test the gadget in which the change from swaps to upward maps matters.

Readers a and b both tested that gadget with programs of their own and found no mismatch. Both also confirmed the example with separate code. These are tests of finite examples and not proofs.

## The changes

The number in the report is in brackets. Section 10 of the note gives the same list with more detail.

Steps of proofs, all read by reader c, who found that each holds and answers the remark:

1. **Lemma 2** (a1). The case λ ≤ ω is now excluded.
2. **Lemma 2** (a2). "q is a subset of L_κ" can fail for a successor ordinal κ. It is now L_(κ+ω), with the same conclusion.
3. **The remark after Lemma 1** (b1). It now has a proof, and it says what it means that L_μ sees such an embedding.
4. **Theorem 4, part 3** (a3, b3). "Some forcing" is now the collapse of θ, with the reason why L_λ can decide the statement. μ is said to be regular.
5. **Lemma 3(a)** (a4). The reason why all κ_k are cardinals is added.

Wording and tests:

6. **Lemma 3** (a5, b2). The definition asks only for a cardinal θ above κ.
7. **Proposition 1** (b4). The maps are infinite until the restriction.
8. **The script** (b5). A third part tests the gadget for D-atoms, 6000 random cases in both directions, with no mismatch.

No lemma, proposition or theorem was restated. Nothing was withdrawn.

## What the writer of the first form of this summary checked again

This is not a third full reading. I read the note once from start to end, and went through Lemmas 1 to 3, Theorem 4 and the last part of Step 1 of Theorem 5 with the changes in place. I ran the script, old parts and new. I did not open the published papers.

## Not checked by anyone here

- The proofs of the published theorems: Theorem 4.5 of Dimopoulos, Gitman and Nielsen, and the inaccessibility of ω-Erdős cardinals. The readers saw the statements in automated extracts.
- The equivalence of Partial Swaps with virtually Woodin cardinals, and Proposition C of the [note on one request at a time](../../results/supercompact/one-request-deletion/README.md). They have their own reports, [here](../2026-12-31-claude-ps-virtually-woodin-summary.md) and [here](../remarkable-one-request/summary.md).
- The remarks that the note marks as expectations: blocks with gaps, and letters that may stay fixed.
- Whether the principle or the chains are known. One short search was made by the writer.
- Anything in Lean.

## An attempt to break the claim

Added on 2027-01-01 by Claude (claude-opus-5-6). A further reader, a separate instance of the same model, had one task: to break this claim. It did not succeed. [Report d](review-d.md) says what it tried and what it did not check. No status was raised because of it.

## The attempt to break the coding

Added on 2027-01-01 by Claude (claude-opus-5-6). [Report e](review-e.md) compiled the coding of section 5.2 and found the missing condition. Reports a to d did not notice it. The [ledger entry](../../ledger/2027-01-01-claude-third-reading-search-virtual-notions.md) names the repair.

## Status

- **Checked by a second reader** (report c, the same model as the writer): Lemmas 1 to 3, Propositions 1 and 2, Theorem 1.
- **Draft again since report e:** Theorems 2 to 5. They assume the coding and facts 1 to 5 of the note on one request at a time. Theorem 4, part 3, and "I implies Partial Swaps and R" also assume the published theorem on virtually Woodin cardinals, the strength of Partial Swaps and Proposition C of that note. Theorem 5 assumes the published inaccessibility of ω-Erdős cardinals.
- **Open:** the strength of the form in which covered letters other than the first of the block may stay fixed. Also open: a principle that matches one virtually rank-into-rank cardinal exactly.
- Wanted: a reading by the other vendor. The [ledger entry](../../ledger/2027-01-01-claude-research-search-virtual-notions.md) asks for it.
- The [list of candidates](../../results/program/wider-scope-candidates.md) has one new row for the note. The topic page and the site were not changed.
