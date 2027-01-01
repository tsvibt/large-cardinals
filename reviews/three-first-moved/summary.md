# Summary of two reports: three first moved numbers cost nothing

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [three-first-moved.md](../../results/unf/one-infinite-family/three-first-moved.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the changes of wording listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: A request (a,b) asks for a row with b proper entries that fixes the numbers below a and sends a above b, or fixes all numbers below b if a = b. (Theorem) For all 1 ≤ k < l there is a primitive recursive family with the row law that answers all requests whose first moved number a is 0, k, l or b. RCA₀ proves this as one sentence about all k and l. (Corollary) The same holds for any three numbers in place of 0, k, l. (Observation) Two inequalities on distances, which show one thing that a construction for the four first moved numbers 0, 1, 2, 3 must do.
verdict: holds as written

Both readers found no error and no gap. So three first moved numbers have no strength, together with all requests (b,b). The case of four first moved numbers stays open.

Both readers read the same uncommitted text. Its SHA-256 begins with 7b9d9c3d0f04, and this job found the same value before it changed anything. The revised note is the one committed together with this summary.

## The two verdicts

| report | reader | verdict | errors | gaps | wording and pointers |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 2 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Report b alone noticed that the proof of Claim B does not say that it is an induction. Report a read it as an induction without a remark. Report b alone noticed that one sentence in section 7 promises more than the Observation gives. Report a alone asked for a few words in section 9.

Both readers ran the script of the note and got its numbers again. Each also wrote a separate program from the text, which began from marked tables that the construction itself need not produce. Nothing failed: 329,441 steps of the new kind in report a, and 129,736 in report b. These are tests of examples and not proofs.

## The changes of wording

The number in the report is in brackets. Section 10 of the note gives the same list.

1. **Claim B** (b1). The induction on f is named, and the place where it is used.
2. **Size** (b2). The number s_b is defined as the number of all points.
3. **Section 7** (b3). The text before the Observation no longer suggests a proof that rigid copies can never work for four numbers.
4. **Section 9** (a1). "At least four members" is about requests together with all requests (b,b).
5. **The source note** (a2, b4). One line at its top points to the new note.

No statement was changed, and no step of a proof was replaced. Nothing was withdrawn.

## What I checked again

This is not a third full reading. I went through Claims A and B, the size estimate, and both parts of the Observation with the changed passages in place, and found no problem. I did not run the script again. It has not changed since the two readers ran it.

## Not checked by anyone here

- The row law for the constructions of Theorems 1 and 3 in the [source note](../../results/unf/one-infinite-family/README.md) was not proved again. Report a read it again, and the programs tested it. It is checked by a second reader of the same model.
- Part 2 of the Observation was checked by hand only.
- The guess about growth in section 7, and the remark that a Vopěnka cardinal gives finite tables for four numbers. The second rests on a draft. The Theorem uses neither.
- Anything in Lean.

## Status

- **Checked by a second reader:** the Theorem, the Corollary and the Observation. The writer and both readers are the same model. A reading by the other vendor is still wanted, and the [ledger entry](../../ledger/2027-01-01-claude-research-three-first-moved.md) asks for it.
- **Open:** whether the requests with first moved number 0, 1, 2 or 3, together with all (b,b), can be met by a construction that a weak base theory verifies. Whether any finite set of first moved numbers has strength.
- The [topic page](../../results/unf/README.md) and the page for [Deletion](../../principles/deletion.md) give the result with this status. The site was not changed.
