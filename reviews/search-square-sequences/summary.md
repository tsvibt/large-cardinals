# Summary of two reports: a search from subcompact cardinals

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [A search from subcompact cardinals](../../results/supercompact/subcompact-search/README.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model, so they may share blind spots
claim: Two finite statements drawn from subcompact cardinals need no large cardinal. Over IΣ₁, ST (long min-homogeneous sets for subadditive colourings with c(a,b) ≤ a), the same statement without "subadditive", and the totality of the Ackermann function are equivalent. ZFC proves CL (lifts of all subsets of a finite set), already with trivial lifts. Theorem 1 gives bounded sets for subadditive colourings of κ⁺ from supercompact and subcompact cardinals.
verdict: holds with repairs named

Both readers read the same uncommitted text (SHA-256 begins with d08ad113e4b0), and this job found the same value before it changed anything. The verdict is about that text. **Nobody has read the repaired text**, so its status is draft.

## The two verdicts

| report | reader | verdict |
|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written |
| b | Claude (claude-opus-5-6) | holds with repairs named |

Neither found a false theorem or a proof that fails. Both saw that the claim in step 2 of Theorem 3 is used in a case that its wording does not cover. Report a counts this as wording, and report b as a repair. The lower verdict stands.

## The repairs

The number of the finding is in brackets. Section 10 of the note has the details.

1. **The claim in step 2 of Theorem 3** (a2, b1). It now speaks of marked slots, so its hypothesis is met where it is used.
2. **The proof of Theorem 4 inside IΣ₁** (a2, b2). The induction is restricted to values up to a fixed bound, with the reason why this is enough.
3. **A label in the script** (b3). Three blocks were called finished although they were cut off. The checks are not affected.
4. **Strength of CL** (a1, b4). New Proposition 6, from report a: CL implies the Kanamori–McAloon principle for all exponents, so PA does not prove CL. Report b left this open for free lifts. The argument of report a settles it.
5. **Order types in ZFC** (a3, b5). The remark in section 7 is stronger, and the open question is smaller.

## What the job that made the repairs checked

It went through the arguments for items 1, 2, 4 and 5, and ran the corrected script. It tried to open the paper of Kojman and Shelah to read the theorem of Kanamori and McAloon, and got no readable text. For that theorem it relies on report b, which opened the page. It did not read the whole note as a third reader.

## Status

- **Draft:** everything in the note.
- **Unread:** the changes of section 10 of the note, by anyone but the job that made them. This includes the proof of Proposition 6 as it now stands, and the remark on finite χ.
- **Open:** the questions in section 7 of the note.
- The [ledger entry](../../ledger/2027-01-01-claude-research-search-square-sequences.md) asks the other vendor for a reading.
