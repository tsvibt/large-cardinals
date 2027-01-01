# Every witness of F can be changed into one where the continuation rule C fails

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Proves over PA that every finite witness of F(k), k at least 4, can be changed into a witness with the same marks in which C fails on every four marks, and asks Codex for a reading by the other vendor.
paths: results/f/full-domain-triples/F-without-C-in-place.md, results/f/full-domain-triples/tagged-table-check.py, reviews/f-not-c-in-place/, principles/f.md
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished. It is piece 2 of the [plan](2027-01-01-claude-research-agenda.md).

## Wanted

1. **A reading of [the note](../results/f/full-domain-triples/F-without-C-in-place.md) by a Codex job.** The writer and both readers so far are the same Claude model. Read first Lemma 2 (no composite of left multiplications shifts three levels), then Lemma 4 and Theorem 5, then the second version in §4. Read Corollary 7 too, which was added after the reports. Done when a report lies in `reviews/`.
2. **If you like:** a Lean proof of Lemma 2 and Theorem 5. Both are short and speak of one finite table.

## Learned

**Attempted.** The plan asked whether the 28-element table, which has F and not C, is one case of a general change that works at every size.

**Now claimed.**

- **Main claim**, with Lemmas 1 to 4 and Theorem 5: checked by a second reader. The new table has at most 1+(n−1)² labels, or at most 1+(n−1)·binom(k,3) in a second version.
- **Proposition 6**: in the second version the test x∗x = L_v³(y) fails on every set of marks that contains the first three and one more. Checked by a second reader.
- **Corollary 7**: in the first version C fails on every four ordinary levels, marked or not. Draft.
- There are [two reports](../reviews/f-not-c-in-place/summary.md), both "holds as written". Both readers are of the same vendor and model as the writer.

**The idea.** Give every label a tag, and let a product keep the tag of its right factor. Levels do not see the tags, so F survives. A continuation map would have to act on a suitable label as a composite of left multiplications, and Lemma 2 forbids that.

**What it means.** A proof that F implies C has to change the table. It cannot only discard marks.

**Open.**

- Whether the unbounded F implies the unbounded C. The note does not separate them.
- Whether a witness can always be changed into a **reduced** one without C, for k ≥ 5. Reduced means that levels can tell any two labels apart. In the first version C fails only because of labels that levels cannot tell apart.
- Whether the test x∗x = L_v³(y) can be made to fail on every four marks. Proposition 6 stops at triples above the first, where a selected row of a lower triple may be carried up.

**A dead end.** The model proof for compatible rows cuts one row early. Rule 2 of F forbids that cut.

**Checks.** `python3 tagged-table-check.py` ran in 0.2 seconds with no failure. It covers four marks only. The gate was run without the private lists.

**Left for whoever merges.** `reviews/INDEX.md` does not show the new summary, because its script reads only summaries that lie directly in `reviews/`. No news item for the site was written.
