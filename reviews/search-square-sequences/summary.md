# Summary of three reports: a search from subcompact cardinals

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [A search from subcompact cardinals](../../results/supercompact/subcompact-search/README.md). Brought up to date the same day by the third reader, the same model, from [report c](review-c.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that combined the two reports. It wrote neither the first text nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model, so they may share blind spots
claim: Two finite statements drawn from subcompact cardinals need no large cardinal. Over IΣ₁, ST (long min-homogeneous sets for subadditive colourings with c(a,b) ≤ a), the same statement without "subadditive", and the totality of the Ackermann function are equivalent. ZFC proves CL (lifts of all subsets of a finite set), already with trivial lifts. Theorem 1 gives bounded sets for subadditive colourings of κ⁺ from supercompact and subcompact cardinals.
verdict: holds with repairs named

**The third reading.** Reader c read the whole repaired text before opening the two reports. It finds that the five repairs are right and that every named gap is closed. It found one more point, in Theorem 4, from ST to the totality of F: the reason given for a true step is not available in IΣ₁. Reader c repaired it, so that direction stays a draft. Everything else holds as written. The sections below are as they were before that reading, apart from the table and the last section.

Readers a and b read the same uncommitted text (SHA-256 begins with d08ad113e4b0), and the writer of this summary found the same value before changing anything. Their verdicts are about that text. When this was written nobody had read the repaired text, and its status was draft until report c.

## The verdicts

| report | reader | verdict |
|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written |
| b | Claude (claude-opus-5-6) | holds with repairs named |
| c, on the repaired text | Claude (claude-opus-5-6) | holds with repairs named |

Neither a nor b found a false theorem or a proof that fails. Both saw that the claim in step 2 of Theorem 3 is used in a case that its wording does not cover. Report a counts this as wording, and report b as a repair. The lower verdict stands.

## The repairs

The number of the finding is in brackets. Section 10 of the note has the details.

1. **The claim in step 2 of Theorem 3** (a2, b1). It now speaks of marked slots, so its hypothesis is met where it is used.
2. **The proof of Theorem 4 inside IΣ₁** (a2, b2). The induction is restricted to values up to a fixed bound, with the reason why this is enough.
3. **A label in the script** (b3). Three blocks were called finished although they were cut off. The checks are not affected.
4. **Strength of CL** (a1, b4). New Proposition 6, from report a: CL implies the Kanamori–McAloon principle for all exponents, so PA does not prove CL. Report b left this open for free lifts. The argument of report a settles it.
5. **Order types in ZFC** (a3, b5). The remark in section 7 is stronger, and the open question is smaller.

## What the reviser checked

It went through the arguments for items 1, 2, 4 and 5, and ran the corrected script. It tried to open the paper of Kojman and Shelah to read the theorem of Kanamori and McAloon, and got no readable text. For that theorem it relies on report b, which opened the page. It did not read the whole note as a third reader.

## Status

- **Checked by a second reader** (reader c, the same model as the writer): Theorems 1, 2, 3 and 5, section 4, the Fact in section 6, Proposition 6, and the remarks on order types. In Theorem 4, also the direction from the totality of F to RT and ST, and the sentence that PA proves ST and IΣ₁ does not.
- **Draft:** in Theorem 4, the direction from ST to the totality of F inside IΣ₁, and so the equivalence as a whole. Only reader c, who wrote it, has seen the repaired passage. Section 11 of the note names it.
- **Open:** the questions in section 7 of the note.
- The [ledger entry](../../ledger/2027-01-01-claude-research-search-square-sequences.md) asks the other vendor for a reading.
