# Summary of two reports: 28 elements for four marks of F, at least 66 levels for five

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [small witnesses of F](../../results/f/small-witnesses/README.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the note nor the reports, but it made the changes listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: (1) Every finite table for F(4), or only for P(4), has at least 28 elements with e counted, and 28 is attained. (2) Among the subalgebras of the Laver tables A_3 to A_9 that satisfy F(4), the least size is 28 in A_5 to A_9, and there are none in A_3 and A_4. (3) Every table for F(5) with marks a<b<c<d<p has at least 16(d−a)+2, so at least 66, ordinary levels, and at least 89 elements. (4) In a table for F(5) with fewer than 257 ordinary levels, every row D at level d with D(D(d)) ordinary has D(d) < X(c), where X is a rule 2 row for a, b, d, p.
verdict: holds as written

No error and no gap was found. The proofs use nothing but the definitions. Claim (2) is a computation. Claims (3) and (4) are about tables of which no example is known here.

Both readers read the same uncommitted text. Its SHA-1 begins with 58e349418a6d and its SHA-256 with 1b756438f538. This job found both values before it changed anything.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Both derived the lemmas again, compared the 28 elements of Theorem 1 group by group, and recomputed every row of Theorem 2 and Proposition 3. Both reran the script and got the recorded output.

Each also listed all 4,852 subalgebras of A_5 that contain e. Both found five that satisfy F(4), with sizes 28, 29, 29, 30 and 31. Report b wrote its own program for A_5 to A_9 and got the same least sizes. It also confirmed by a search over integers that 66 levels allow only one choice of the distances in Theorem 2.

## The remarks, and what was done

None affects a proof. The number in the report is in brackets.

1. **A condition in Lemma 2(2) that always holds** (a1). Done: the lemma no longer assumes it, and proves it in two lines.
2. **Left distributivity of the Laver tables was used without a check** (a2). Done: the script now checks it on all triples for n ≤ 9.
3. **No source for the earlier bound 17** (a3, b1). Done: it is a bound for P with five marks, and both notes are linked.
4. **The picture at the end of §5** (a4). Done: each formula now has its range of levels. The remark now speaks of the six steps of Theorem 2 only.
5. **What is new in Theorem 1** (b2). Done in the header. The bound 28 is from the older note. The bound N+23 is new.
6. **A misleading column of sizes** (b3). Done. The script now also lists the whole class in A_3, A_4 and A_5, and agrees with both readers.
7. **65 or 66 in a comment of the script** (b4). Done: the comment gives the reason.

## What I checked again

I followed Lemma 3, Theorem 2, the case of equality, Proposition 3 and the table of rows D once, and found no fault. I did not compare the 28 elements of Theorem 1 pair by pair again. The changed script ran in 10 seconds without a failure. Apart from run time and memory, it prints the old lines and four new ones. A table with one changed entry fails the new test of distributivity, as it should.

## Not checked by anyone here

- Uniqueness of the 28-element table among all tables. The note does not claim it.
- By a second program: the numbers of tables in A_8 and A_9 that have no proper image (235 of 255, and 862 of 1026). Only the script of the note gives them.
- The remark that a hand search found no further forced row in §5. It is not a claim of proof.
- Anything in Lean.

## Status

Lemmas 1 to 4, Theorems 1 and 2, Proposition 3, the corollary and the computation go from draft to **checked by a second reader**. Both readers read the whole argument, neither wrote it, and both say "holds as written". After the readings one proof was changed: Lemma 2(2) got the two lines that remove its condition. Report a gives that argument.

- The readers left the status line alone. This job set it on the strength of their reports.
- Whether any table for F(5) exists, with 66 levels or more, is **open**. So is the question whether the bound can be raised to 257.
- A reading by the other vendor is still wanted, and the [ledger entry](../../ledger/2027-01-01-claude-research-f-small-witnesses.md) asks for it.
- The [page for F](../../principles/f.md) and the [topic page](../../results/f/README.md) have one line each on the result.
- The older note, [Four marks require exactly 28 elements](../../results/huge/overlapping-triples/2026-12-26-huge-elementary/README.md), keeps its own status. Only its bound 28 is proved again here.
- [INDEX.md](../INDEX.md) does not list this summary, because its script reads only summaries that lie directly in `reviews/`.
- Nothing under `site/` was changed.
