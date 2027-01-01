# Summary of two reports: Leftmost Paths and measurable cardinals, lower and upper bounds

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-lp-measurable-bounds-a.md), [report b](2026-12-31-claude-lp-measurable-bounds-b.md) and the two files they read, at commit d6163e714dbb. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated), for both files
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: T_d is ZFC with at least d measurable cardinals. R(T) says that every halting claim proved by T is true. For each fixed ordinary number d: (1) PA proves that L_(d+1)^+ implies R(T_d), for d ≥ 0. (2) PA proves that R(T_d) implies L_d, for d ≥ 1. (3) ZFC with d measurable cardinals and a Ramsey cardinal above them proves L_d^+, for d ≥ 1. So do d+1 measurable cardinals.
verdict: holds as written

For two grids, claim (1) says that L_2^+ gives R(ZFC with one measurable cardinal). No error and no gap stands. Eight minor points stand, all about wording. One finding is mistaken. Claims (2) and (3) assume two published theorems of Martin.

The files:

- **P**: [One-board-leftmost-paths.md](../results/measurable/grid-and-path-windows/One-board-leftmost-paths.md)
- **G**: [Grid-measurable-reflection.md](../results/measurable/grid-and-path-windows/Grid-measurable-reflection.md), an earlier draft whose sections 3 to 7 and 9 the proof uses

## The two verdicts

| report | reader | verdict | errors | gaps | minor | stated confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 6 | about 88 percent; 93 percent for the upper bounds alone |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 | about 88 percent |

Both readers and the writer of this summary are the same model. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. No finding is in both lists. Both readers read the whole argument for the claims: sections 1 to 6 of P, and the sections of G that it uses. Report b also read all of sections 7 and 8 of P. Report a read only the first reduction in section 7. None of that is part of the claims.

Both name the same place as the most compressed one: the certificate for the last test, in section 5 of P.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The dummy before the extra test: P, section 2, last paragraph on L_d^+** (a1). The list of tests for A needs a test that never succeeds at the limit position. Only then does the extra test sit at an odd place. P says "shifting" and leaves this to the reader. Section 9 of G says it. Repair: say it in P.
2. **Which list is too long: P, section 2, "Both lengths are below"** (a2). The sentence is true. But for L_d^+ the list for B has length ω²d + 1 and the list for A has length ω²d + 3. So Martin's Theorem 5.2.32 with d measurable cardinals does not cover L_d^+. P does not claim that it does. Repair: one sentence.
3. **The bounding principle on the cut: P, section 4** (a3). P lists what holds on the cut before arithmetic comprehension, and later uses an "enumeration bound". The reason is not given. Take the least witnesses in the model for the inputs below a. Each lies in the cut, and their maximum is one of them, so it lies in the cut too. Repair: add this line and name the base theory.
4. **A proviso that always holds: P, section 4** (a4). P restricts one assertion to competing branches whose finite initial segments have codes in the cut. By point 3 and closure under exponentiation, every coded total branch has this property. The proviso does no harm. Repair: optional.
5. **The certificate is described and not written out: P, section 5, "Legality of the final test"** (a5). Both readers checked that each listed part is arithmetic in the coded data and unique up to isomorphism. I agree that this is enough. Repair: a table with each component of the certificate and its check.
6. **Why the numerical tag stabilizes: P, section 6, item 1** (a6). Stabilization applies to values below the current point. A natural number is below it because every term of the last sequence is above ω, by section 5. The text does not recall this. For d = 0 there is no other block to supply it. Repair: recall it.
7. **The address of a tree node: P, section 3, "The tree test"** (b2). P calls the coding only "a fixed primitive coding". The membership bit of a node u, and the bits of its prefixes, must be read by time 4c(u) + 8. With an arbitrary coding they could arrive later, and then a true branch would be refused. Repair: say that the address of u is c(u). Then the bit is read at time c(u) + 3.
8. **Two facts left unsaid: P, section 5, "Why I cannot win" and "What a II strategy supplies"** (b3). The good points are good for all openings (h, b) at once. The suprema, the model and the auxiliary structure do not depend on (h, b). The lemma in section 3 of G has the first fact, since it leaves the opponent's other tracks free. The second is clear from the construction. Repair: one sentence.

## Points judged mistaken

- **"Virtual A" and "virtual B": P, section 7, the batch of boards** (b1). Report b says that the word names the wrong side, and that "physical" is needed. It reads "virtual B" as the side that plays B in the original board. But P uses the words for the two sides of the single board being built. The sentence "in role 1 virtual B supplies the original first bit" fixes this: that bit is read from y, which belongs to B of the single board. With this meaning all the sentences are right, and the argument is the one that report b gives. What remains is that P never defines the word. This part of P is outside the claims.

## What I checked again

I worked through these steps by hand. I did not write a third full report and ran no program.

- **P, section 2.** The places of the tests and the parity of the first failure, for both sides, in L_d and in L_d^+.
- **P, section 3.** The two clock paths with opposite answers cover every position from 3 on, and both precede every other path that the wrong side could keep alive. A first answer 0 at i would put i − 1 into two disjoint windows.
- **P, section 4.** An attacking path can be cut before its first illegal position without changing its part in the cut. The bounding principle is point 3 above.
- **P, section 5.** Suppose I wins. If b = 0, some adjacent pair increases, and starting there makes I lose. If b = 1, the selected map is strictly increasing on θ many points and its values there stay below f(θ), which is below θ. That is impossible. Suppose II wins. Any bad map, of any type, lets I choose h and b to beat II. Both steps need the selected map to stay the same when finitely many first terms change. It does, since the predicates see only tails and the limits are fixed.
- **P, section 6, item 2.** The set b_* need not belong to the model. The argument compares old elements only.

I found no error in them.

## Not checked by anyone here

- The proofs of Theorems 5.2.32 and 5.3.12 in [Martin's book draft](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf). Both readers compared the statements with the use made of them. I did not open the book.
- The certificate of point 5 as an explicit formula.
- Section 8 of G, and the theorem of G about its own games as a separate claim.
- No part was checked in Lean.

## Status

The status of claims (1), (2) and (3) goes from draft to **checked by a second reader**. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written". The conditions are these.

- Claims (2) and (3) assume Martin's two theorems.
- The argument uses sections 3 to 7 and 9 of G, which is a draft. Both readers read these sections as parts of this argument. The header of G stays as it is.

What stays as it was:

- The rest of P stays draft: the version in which Keeper chooses the side for each play (section 2), and the reductions in section 7. The measurable lower bound for the literal one-board grid game stays open.
- The forms without players, in the folder [arrows](../results/measurable/arrows/README.md), stay draft. They rest on further reductions that were not read here.

Where it is recorded: the header of P, the [principle page](../principles/lp-plus.md), the [list of principles](../principles/README.md), the definition pages [measurable](../definitions/measurable.md) and [two measurables and a Ramsey](../definitions/two-measurables-and-a-ramsey.md), the [topic page](../results/measurable/README.md), the [history table](../history/README.md), and a dated note in the [history entry](../history/lines/measurable-woodin-and-others.md). In `history/sources.tsv` and `site/data/source-map.json` the word for the whole file stays "draft", because P holds other claims too. Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits P can take the eight points from here.
