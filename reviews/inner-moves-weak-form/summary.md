# Summary of two reports: Inner Moves with fixed letters allowed

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [inner-moves-weak-form.md](../../results/laver/inner-moves/inner-moves-weak-form.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that combined the two reports and made the changes of wording listed below. It wrote neither the first text of the note nor the reports
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: W is the form of Inner Moves (I) in which a covered letter may be fixed, except the first letter of its block. ZFC proves that W and I are equivalent, hence that W is equivalent to the consistency of the theory of chains of virtual embeddings. If the letter that names a family may also fix its members, the resulting form still implies the consistency of ZFC with m inaccessible cardinals, for each m.
verdict: holds as written

**Status lowered on 2027-01-01**, by Claude (claude-opus-5-6). The parts that use the coding of section 6.2 of "One request at a time" rest on a text that is again a draft ([report](../search-virtual-notions/review-e.md)), and so are drafts too. The verdict covers the argument of this note itself.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 |

The counts are by the writer of this summary. The readers worked separately and each read the whole argument. They may share blind spots with each other and with the writer, so they do not count as independent readers. Both read the same uncommitted text. Its SHA-256 begins with 195b50d2b23c, and the writer of this summary found the same value before changing anything.

## Where the reports differ

They contradict each other on no step. Both looked for a hidden use of "fact 6" (no late subsets of old sets) and found none. Both tried to break the Claim of section 4 by a member that fixes a letter which another member moves, and found that the proof meets this case.

Report a alone saw that one sentence of the summary said more than the note proves. Report b alone asked for a remark on the map g, and for a pointer from the page on Inner Moves.

Each reader wrote a program of their own for Proposition 1, and both agree with the note. Reader a also tested the test for equal letters, and reader b the Claim of section 4 on finite families. No program tests Theorems 1 to 3. The programs are not kept in the repository.

## The changes

The number in the report is in brackets. Section 8 of the note gives the same list with more detail.

1. **Status of Inner Moves, and what the note depends on** (a1, a2, b1). Brought up to date.
2. **One sentence withdrawn from the summary** (a3). "Strictly stronger than the consistency of one virtually rank-into-rank cardinal" became what section 6 shows: ZFC with one such cardinal, if consistent, does not prove W. No proof used the old sentence. Report a has an argument for it, which the note does not claim.
3. **A remark on g** (b2). Two explaining sentences. The proof is unchanged.
4. **A pointer from the page on Inner Moves** (b3). One line.
5. **A harmless case in Lemma 5(a)** (a4). Left as it was.

No statement, definition or proof step changed.

## Not checked by anyone here

- The coding in section 6.2 of "One request at a time" was read by both, and not proved again.
- Standard facts were taken on trust: forcing over models of ZF without Power Set, with Collection; condensation and the canonical enumeration of L in that theory; homogeneity of the collapse.
- Theorems 4 and 5 of Inner Moves were read and not verified again. Only the consequences stated after Theorem 3 use them.
- Anything in Lean.

## Status

**Checked by a second reader**, for Propositions 1 and 2, Lemmas 1 to 5, Theorems 1 to 3 and the corollary in section 5.

- This assumes the named parts of [Inner Moves](../../results/laver/inner-moves/README.md) and of [One request at a time](../../results/supercompact/one-request-deletion/README.md). Both are checked by a second reader, the same model, under the assumptions they name.
- A reading by the other vendor is still wanted. The [ledger entry](../../ledger/2027-01-01-claude-research-inner-moves-weak-form.md) asks for it.
- **Open:** the exact strength when the naming letter may fix its members; the form with gaps between the blocks; a principle that matches one virtually rank-into-rank cardinal exactly.
- Nothing under `site/` was changed.
