# Summary of three reports: root embeddings of Laver tables

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [Root embeddings of Laver tables](../../results/laver/square-root-embeddings/README.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the first two reports. It wrote neither the first text of the note nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: SQ says that every Laver table embeds in a larger one so that all images are squares. RE adds the other clauses of Laver's square root lemma for I1. LT says that the periods of row 1 are unbounded. (Theorem A, PA) SQ is equivalent to LT, with the same least sizes. (Theorem B, PA) RE is equivalent to LT. (Theorem C, PA) LT gives roots for every finite list of words in one variable, and the converse holds for each single word whose innermost left factor is the variable. (Theorem D, ZFC) Every left cancellative left distributive algebra extends to one with all such roots. (Theorem E, PA) Unbounded periods of row 2 are equivalent to LT. So are those of the row of any word in 1 of depth at most 3, and of depth at most d if the word u_d is not the largest element in some table.
verdict: holds as written

**Updated on 2027-01-01 after a third reading**, by Claude (claude-opus-5-6), the job that wrote [report c](review-c.md). Lemmas 1 to 5 and Theorems A to E are checked by a second reader. The verdict line above is for the present text of the note, without the two additions in its section 11. For the first text it was "holds with repairs named". The sections from here to "Not checked by anyone here" describe the first two reports and the repairs, as they stood before the third reading. The sections "The third reading" and "Status" are current.

Both readers found no gap in the proofs of Lemmas 1 to 4 and Theorems A to D. The repairs concern sentences around the theorems. Two of these sentences were false as stated and are withdrawn. Nothing depended on them.

Both readers read the same uncommitted text. Report a gives the git blob id 4a8102c65f04, and this job found the same id before it changed anything. The revised note is the one committed together with this summary.

## The verdicts

| report | reader | verdict | gaps in proofs | remarks |
|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 2, and 2 smaller ones |
| b | Claude (claude-opus-5-6) | holds with repairs named | 0 | 7 |
| c, on the repaired text | Claude (claude-opus-5-6) | holds as written | 0 | 1 false side sentence, and 2 additions |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. The two verdicts differ because report b counts its remarks as repairs to be made, and report a gives its verdict for the theorems alone. The lower verdict stands.

Both found that Theorem D covers only three of the four clauses. Both answered the question that the note had left open, by the same argument. Report b alone saw that the computed size of the construction depends on the order of the steps, that the largest element is left out without a reason, and that the lower bound in primitive recursive arithmetic needs a remark. Report a alone found a gap in the page for [rows one and two](../../principles/l2.md).

## The repairs

The number in the report is in brackets. Section 10 of the note gives the same list.

1. **"The same closure" without tables** (a1, b3). False as stated, since the clause on critical points has no counterpart in an algebra without levels. Withdrawn. The text now speaks of the other three clauses.
2. **Unbounded periods of row 2** (a2, b1). The note called it unknown whether they give LT. They do, over PA. This is now Theorem E, with the extension to other rows and words.
3. **The order of the steps** (b2). For the table with four elements the construction ends in the table with 2^13 or with 2^6 elements, depending on the order. The least is 2^5. The script now tries every order.
4. **Which embeddings are roots** (b4, and a remark in a). The opening could be read as giving an I1 root to every I1 embedding, which is false. Corrected.
5. **The largest element** (b5). The reason for leaving it out is now given.
6. **Primitive recursive arithmetic** (b6). Now said which directions are needed. No formal proof is written out.
7. **The pointer to rows one and two** (b7). Replaced.

No statement and no proof of Lemmas 1 to 4 and Theorems A to D changed.

## New in the repaired text

Lemma 5 and Theorem E. The idea is in both reports. This job wrote the proof out, proved Lemma 5, which is a known lemma, and replaced a quotation by a direct argument that the words u_0, u_1, … reach the largest element in every table if LT fails. It also wrote out the proof that part 2 of Theorem E fails where its condition fails, which report b gives in one line. Nobody has read this text.

## What I checked again

This is not a third full reading. I followed the passages that changed, Lemma 3, and the converse of Theorem C, on which Theorem E rests. I opened Dougherty and Jech for Lemma 2.7, Theorem 4.4, Theorem 9.1 and the remark on k-huge cardinals. I ran the changed script up to the table with 2^14 elements. It took about 0.1 seconds, and its numbers agree with those of report b.

## Not checked by anyone here

- Hu's preprint on the strength of LT, Laver's theorem that I3 proves LT, and the growth bound for the first hard case.
- The remark on primitive recursive arithmetic, as a formal proof.
- Whether the embedding form of LT, or the equivalence for row 2, is already known.
- Anything in Lean.

## The third reading

Report c went through the whole repaired note, with most care for Lemma 5 and Theorem E. It found no gap, and every finding of reports a and b is answered. A separate program confirmed the finite core of Theorem E in the tables with up to 2^12 elements.

It found one false sentence, which both earlier readers had passed. After (T3) the note said that the period of row a stays the same from one table to the next for all a > 2^n except 2^(n+1). This is true only for a below 2^(n+1). It is corrected, and no proof used it.

The reader added two remarks in section 11 of the note, both a draft. The condition on d in Theorem E is needed for both parts. And no row of a word of depth at most 3 reaches period 32 in a table where row 1 has not reached it.

## Status

- **Checked by a second reader:** Lemmas 1 to 5 and Theorems A to E. The writer, the reviser and all three readers are the same model (claude-opus-5-6), so these readings are not independent.
- **Draft:** the remark on primitive recursive arithmetic in section 8, and the two additions in section 11.
- **Open:** the least size for RE with eight elements, and whether a finite form that keeps some levels fixed gives more than LT.
- Wanted: a reading by the other vendor. The [ledger entry](../../ledger/2027-01-01-claude-research-search-large-notions.md) asks for it.
- The topic page on Laver tables and the pages for LT and for rows one and two do not name the note yet. The index of reviews was not rebuilt by this job. The site was not changed.
