# Summary of three reports: a search from strongly unfoldable cardinals

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md), [report c](review-c.md) and the note they read, [A search from strongly unfoldable cardinals](../../results/weakly-compact/unfoldable-search/README.md). Revised the same day by reader c, after the third report. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that combined the first two reports. Reader c added the third. The first instance wrote neither the first text nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model, so they may share blind spots
claim: Chosen Cuts, a finite statement drawn from strongly unfoldable cardinals, is provable in elementary arithmetic with an exponential bound, and two natural stronger finite forms are false. In ZFC, one given view always has small elementary copies, and the full matching of two views of size |i| from every family is equivalent to subtlety. The least subtle and the least strongly unfoldable cardinal differ, and neither has the other property.
verdict: holds as written

Reports a and b are about the first text. Report c is about the whole repaired text, and the combined verdict is for that text.

## The verdicts

| report | reader | verdict |
|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named |
| b | Claude (claude-opus-5-6) | holds with repairs named |
| c | Claude (claude-opus-5-6) | holds as written |

Readers a and b found no false theorem and no proof that fails. Each found something the other did not. Reader c found every finding of theirs closed, and no new error.

## The repairs

The number of the finding is in brackets. Section 10 of the note has all ten changes.

1. **A false sentence in the summary and in section 6** (b1). Matching two views from a family is subtlety only if the view with cut i has size |i|. With tails of size 2^|i| a match of v_i makes i measurable, for a suitable family. The sentence is withdrawn, and the argument of report b is now Proposition 8.
2. **The bounds** (a1, b3). "The bound has the right shape" was not shown and is withdrawn. Report a gives sharper bounds on both sides: n = 2^r · M is enough, and n must be greater than k^((r−1)(r−2)/6). They replace the old ones.
3. **The refuted form** (a2). It is now written out as Full Cuts, with the cases in which it fails. For two cuts and one tail point it is true.
4. **Smaller points** (a3 to a8, b2). Ranks above κ start at κ+1, "infinite" is added in Theorem 2, the comparison with subtlety says what is compared, the open question has its quantifiers, and a remark without a source is cut.

## What the reviser checked

It went through the arguments for items 1, 2 and 3, and wrote out the count of demands in the lower bound and the proof that the family of sets in Proposition 8 is an ultrafilter. It ran the changed script: the construction of Theorem 4 with n = 2^r · M worked for all 670 random families. It opened no source, and it did not read the whole note as a third reader.

## Status

- **Checked by a second reader**, in the present text: Theorems 1 to 4 and Proposition 7.
- **Checked by a second reader, assuming published facts:** Theorem 5 (Higman's lemma), Proposition 6 with the remark after it (the equivalence of shrewd and strongly unfoldable cardinals, Rathjen's theorem, subtle cardinals are inaccessible), and Proposition 8 (subtle cardinals are inaccessible, measurable cardinals are subtle).
- **Open:** the questions in section 7 of the note.
- All readers are the same model as the writer. The [ledger entry](../../ledger/2027-01-01-claude-research-search-strongly-unfoldable.md) asks the other vendor for a reading.
