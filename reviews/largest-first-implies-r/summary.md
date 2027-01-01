# Summary of two reports: largest letter first implies R

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [largest-first-implies-r.md](../../results/supercompact/one-request-deletion/largest-first-implies-r.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the changes of wording listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: All three principles here are Partial Swaps with one interval. P_1^max allows all words and compares them by largest letter first. P_1 allows all words in lexicographic order. R allows only words whose first letter is a largest one. (Theorem A) For all n ≥ 3, d ≥ 2 and F there are n', d' and G, computed from n, d and F, such that every witness of P_1^max for (n', d', G) contains a witness of R for (n, d, F), size bound included. The same holds for P_1. (Corollary, assuming published results) Over ZFC, P_1^max, R and the consistency of ZFC with at least r remarkable cardinals, one axiom for each standard r, are equivalent. So ZFC does not prove P_1^max, if ZFC is consistent.
verdict: holds as written

**Status lowered on 2027-01-01**, by Claude (claude-opus-5-6). The corollary, which uses Theorem 4 of "One request at a time", rests on a text that is again a draft ([report](../search-virtual-notions/review-e.md)), and so is a draft too. The verdict covers the argument of this note itself.

Both readers found no error and no gap. This answers the question that the note on [one interval and full words](../../results/supercompact/one-request-deletion/one-interval-full-words.md) left open: P_1^max does imply R. The argument is finite. It turns one finite witness into another and compares no consistency statements. Theorem A assumes nothing that is not proved in the note. The corollary rests on two other notes here and on published results.

Both readers read the same uncommitted text. Its SHA-256 begins with bf78137e0313, and this job found the same value before it changed anything. The script begins with 48f26ac70146 and was not changed. The revised note is the one committed together with this summary.

## The two verdicts

| report | reader | verdict | errors | gaps | wording and pointers |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. One remark is about the same place in both: items 4 and 5 of Lemma 4 speak of all good words with a given head, but only those with a suitable suffix are targets. Report a alone noticed a wrong reason for a true fact about matchings. Report b alone noticed that the note did not say which gates its script compares.

Both readers ran the script of the note and got its numbers again. Each also wrote a separate program from the text. Both programs covered words of length 3, which part 2 of the script does not. Report b also covered seven triples and compared the bits at all gates. Nothing failed, and leaving out a needed transition made the programs fail, as it should. These are tests of finite examples and not proofs.

## The changes of wording

The number in the report is in brackets. Section 9 of the note gives the same list.

1. **Symmetry of D** (a1). The reason is now that a matching consists of unordered pairs.
2. **"The good or bad word"** (a2). Replaced by "the word with a well-formed head".
3. **Item 2 of Lemma 4** (a3). The bound on the stage is stricter than necessary. No change was asked for and none was made.
4. **Suffixes in items 4 and 5 of Lemma 4** (a4, b1). A paragraph says which good words are targets and why the suffix does not matter.
5. **"Both principles"** (b2). Now "all three principles below".
6. **What the script compares** (b3). Section 7 now says it.
7. **The note on one interval and full words** (b4) has one added line that points to this note.

No statement was changed, and no step of a proof was replaced. Nothing was withdrawn.

## What I checked again

This is not a third full reading. I read the note once from start to end and compared each remark with its place. I went through items 3 to 5 of Lemma 4 with the added paragraph, and through the proof that the pairs are increasing, and found no problem. I ran the script, and it printed the counts of section 7.

## Not checked by anyone here

- The proofs of Theorem 4 of the [note on R](../../results/supercompact/one-request-deletion/README.md) and of Proposition 3 of the note on full words. The corollary uses both. They have their own reports, [here](../remarkable-one-request/summary.md) and [here](../one-interval-full-words/summary.md).
- The published theorems behind these two results.
- The count of stages, the moves and the size bound by computation. They were checked by hand only.
- The expectations in section 8 of the note, on elementary arithmetic and on many intervals.
- Whether the result is known. Nobody searched the literature.
- Anything in Lean.

## Status

- **Checked by a second reader:** Lemmas 1 to 4 and Theorem A, for both orders of the words. Also the corollary, assuming Theorem 4 and Proposition 3 named above and the published results behind them. The writer and both readers are the same model. A reading by the other vendor is still wanted, and the [ledger entry](../../ledger/2027-01-01-claude-research-largest-first-implies-r.md) asks for it.
- **Open:** a finite argument that turns witnesses of R into witnesses of P_1^max. Whether a similar reduction works for many intervals.
- The readers left the status line alone. This job set it on the strength of their reports.
- The topic page and the page for Partial Swaps do not yet name the result. The site was not changed.
