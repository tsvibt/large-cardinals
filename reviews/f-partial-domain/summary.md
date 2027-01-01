# Summary of two reports: how far a row can stay alive between P and F

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [partial-domain variants](../../results/f/partial-domain-variants/README.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: (1) Delaying the bound d by h marks gives a statement equivalent to F. (2) Keeping a row alive on the first f(b) levels above b, or on the first f(N) levels for sublinear f, gives a statement equivalent to P over PA; the construction is primitive recursive when the data are. (3) Keeping it alive on a fixed fraction of the interval implies the marks-only test M, hence G, so there is no primitive recursive bound. (4) Exempting the last r levels below c (V_r) still implies S_mix for fixed r, and S₁ for r up to 2^⌊K/2⌋ − 1. (5) A witness for F((r+1)k), k ≥ 4, yields a table with V_r(k) in which no four levels pass the test of V_(r−1). (6) After thinning, a remaining failure of a product of at most l rows must use both the input mark and the tested mark.
verdict: holds with repairs named

Neither reader found a false step in Theorems 1 to 6 or in their proofs. Sentences around the theorems were wrong or said too much. Every repair is now written into the note, and two propositions were added. No reader has looked at the repaired text. So the status stays **draft**.

Both readers read the same uncommitted text. Its SHA-256 begins with fe92b54a42ec, and this job found the same value before it changed the note.

## The two verdicts

| report | reader | verdict | errors in a proof | findings |
|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 0 | 5, one of them important |
| b | Claude (claude-opus-5-6) | holds with repairs named | 0 | 7, two of them important |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no theorem. On one remark they pull in different directions. The note called a pattern for two rows "the smallest not excluded". Report b says that this is right once one line is added. Report a gives another pattern that occurs. Both are right: the pattern of report b uses four marks, and the one of report a uses five. The note now proves the first and shows the second.

Report a alone saw that "elementary" was false for fast-growing f. Report b alone saw the false "every witness".

## The repairs

The number in the report is in brackets. Section 10 of the note gives the same list.

1. **"Elementary" claimed for every computable f** (a1). False. The text now asks for primitive recursive f, with a primitive recursive rate in the sublinear case. The two counterexamples of report a are written out as Proposition 7: those variants are equivalent to P over PA and have no primitive recursive bound.
2. **"Every witness stays alive"** (b2). False. Now: every marked triple has such a witness.
3. **Theorem 5 needs a witness for F((r+1)k)** (a2, b1). The summaries dropped this condition. It is now stated in all three places.
4. **Base theory** (a3, b6). The missing words are added to Theorems 1 and 3(b).
5. **"Smallest configuration"** (a4, b3). Replaced by Proposition 8, which treats all patterns with at most four marks, and by the five-mark example.
6. **Rows that "die at t"** (b4). Weakened to what is known.
7. **The row 4 → 16 → 65536** (b5). Reworded: no test applies to it in its own table.
8. **"Next mark" in Theorem 4(b)** (b7). Defined, and the two places that use it are written out.
9. **Status words** (a5). Done.

One more correction was found by this job. The note inferred from 60 pairs of rows that no local law forbids the open reading. In all 60 some two marks are neighbors, while Theorem 6 is used for marks that are more than r apart. The sentence is now restricted.

Theorem 1 and the last sentence of Theorem 3(b) got extra hypotheses. No other statement of a theorem changed.

## What I checked again

This is not a third full reading. I followed Theorems 3 and 4 and the use of Theorem 2 once, and found no fault. I wrote the proofs of Propositions 7 and 8 and went through each case. The script has a new part. It looks at all pairs of triple rows in the classical tables of sizes 2^7 to 2^12 whose marks are at least 2 apart. It agrees with Proposition 8 and finds the example of report a. The whole script ran in 3.5 seconds, with the old lines unchanged.

## Not checked by anyone here

- Propositions 7 and 8, by a reader who did not write them.
- The construction of P, the walk criterion and the marks-only form. The note uses them as their sources state them.
- The witnessing theorem for primitive recursive arithmetic. It is a standard fact, taken on trust.
- Anything in Lean.

## Status

Unchanged: **draft**, for Theorems 1 to 6 and for Propositions 7 and 8.

- The [rules for reports](../README.md) ask that the readers' side look at the repairs before the status rises. This job made the repairs, so it cannot be that reader.
- What is left is small: Theorem 1, the last sentence of Theorem 3(b), Theorem 4(b), Propositions 7 and 8, and the changed sentences in §§1, 4, 5, 6 and 7.
- **Open:** whether V_r implies F, for any r ≥ 1. Also whether the test i ≤ x(b − 1) is as easy as P.
- The [ledger entry](../../ledger/2027-01-01-claude-research-f-partial-domain.md) asks the other vendor for a reading.
- The [page for F](../../principles/f.md) and the [topic page](../../results/f/README.md) have one line each on the note, with the status draft.
- [INDEX.md](../INDEX.md) does not list this summary, because its script reads only summaries that lie directly in `reviews/`.
- Nothing under `site/` was changed.
