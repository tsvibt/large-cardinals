# Summary of two reports: Three Questions, Extremal Trees and Finite Pile are each equivalent to RW over PA

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-rw-equivalent-forms-a.md), [report b](2026-12-31-claude-rw-equivalent-forms-b.md) and the files they read, at commit 82e4558c5b5e. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated), for all files below
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: PA proves that the RW sentence is equivalent to each of three sentences: Three Questions (3Q), the main theorem on largest families of conflicting trees (ET), and the finite pile game (FP).
verdict: holds as written

No error and no gap stands. Four minor points stand. They concern citations and wording, not the truth of a step.

RW is the Replay Windows sentence. PA is Peano arithmetic. Each of the four sentences says "for all parameters there is a finite size that works". The equivalence is between whole sentences, and the sizes change along the way.

The files:

- **U**: [UNIFORM.md](../results/rw/three-questions/UNIFORM.md), three colors and three levels
- **M**: [MATRIX.md](../results/rw/three-questions/MATRIX.md), one column and four colors
- **T**: [QUESTIONS.md](../results/rw/three-questions/QUESTIONS.md), the three questions
- **E**: [conflicting-trees](../results/rw/conflicting-trees/README.md)
- **P**: [finite-pile](../results/rw/finite-pile/README.md)
- **C**: [choose-scale-last](../results/rw/choose-scale-last/README.md), the model for the proof in P
- **A**: [replay-windows-audit.md](../results/rw/replay-windows/replay-windows-audit.md), section 2, where RW is compared with its registration form Q

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 6 |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Both follow the same chain: RW to Q, then uniform offers, then the one-column game V₄, then 3Q, ET and FP, and back through three levels to RW. Two minor points are in both reports. The others are in one report only.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The source for RW and Q: U, "Proof outline and quantitative statement"** (a1, b1). U cites a Lean file for the equivalence of RW with Q. That file, `Simulation.lean`, proves it for the ordinary natural numbers. The [Lean page](../lean/README.md) says that the equivalence inside PA is not derived there. The claim here is about PA. A, section 2, gives the argument in PA. Both readers checked it, and so did two other readings, summarized [here](2026-12-31-claude-rw-below-laver-periods-summary.md).
   Repair: cite A, section 2, in that sentence.
2. **Why a projection length exists: P, "Reverse"** (a3, b4). P projects each set at "the largest admissible length below N". It does not say why there is one, or why all of them have the parity of the root. Both facts hold. The strategy wins from every position it reaches, so any finished continuation gives a scale that works for the root set and for the new set. Whether a set meets one or two classes modulo 2 then fixes the parity. C says this under "Back to the previous game", and P refers to C only in general.
   Repair: one sentence in P, or a link to that place in C.
3. **The cost of a registration: U, "Producing the registrations"** (b2). Each first visit to a prefix uses one round, and the play in that round may be a filler. U gives the total rd + r later, and its rules say that the registration comes at the start of a round. The reader has to put this together.
   Repair: one sentence.
4. **The lower bound on the three principle pages** (a5). The pages for [3Q](../principles/3q.md), [ET](../principles/et.md) and [FP](../principles/fp.md) take over the bound "Con(ZFC with one Woodin cardinal)" from RW. The [page for RW](../principles/rw.md#review-notes) names a gap in that bound. The three pages do not mention it. They do give its status as draft, which is right.
   Repair: a link to the review notes on the page for RW.

## Points judged mistaken, or narrower than reported

None of these is an objection to a proof. In each case the text already says what the finding asks for, or most of it.

- **a2** (U, moves after the first pair). U says "Ignore all unused tail moves" when it defines the table, and it speaks of "meaningful" and "relevant" moves later. So moves that are not read may differ.
- **a4** (E, section 4, the scale 2n). Only one direction is needed, as report a says itself. E, section 3, says that the last column can never win. The word "exactly" in section 4 is a little loose, but nothing depends on it.
- **b3** (T, the case k = 1). T states the comparison for k ≥ 2, and for the other direction it takes k ≥ max(d, r, 2). So it does show that k = 1 is not needed there.
- **b5** (P, the case d = 1). P says "using the budget for dimension two", and the budget is r(d + 1). This gives 3r.
- **b6** (E, "The existing reduction gives RW"). E cites sections 1 to 3 of M at the start of "Why this works", and the end of M names the last step in U. A link at the place itself would still help.

## What I checked again

I followed these steps by hand. I ran no script.

- **A, section 2.** The five-round jump, the bound on the slots, and the transfer of hits and misses between slots and target times.
- **U, first arrow.** The repair of a parent and a child with opposite sides, the four-round jump, and the count of blocks without a change of color set.
- **U, second arrow.** The table of sizes, the offsets of the two tracks, the refutation of Even, which bits are free and which are forced under Odd, and the inequality p + 1 ≤ j through a change of cut.
- **M.** The budget K − d + r(d + 1) ≤ K² − 4K for K = d + r + 8, the loss of one level for odd width, the staggered indices, the refutation of Even, and the three delays at odd columns t ≥ 5.
- **T.** The labelling by binary words and the translation q = 4 − h.
- **E, sections 1 to 4.** The count, exact covers, the search with k² expansions, and the family built from a counterstrategy.
- **P.** The split condition against offers of a fixed parity, the realization of the counts on the shorter board, and the agreement of representatives at the final scale.

They hold.

## Not checked by anyone here

- The bounds on RW. They have their own reports: [upper bound](2026-12-31-claude-rw-upper-woodin-summary.md), [lower bound](2026-12-31-claude-rw-lower-one-woodin-summary.md).
- Everything else in these files: the version without players in U; the sharpness results and the other rules in M; the one-function, checkerboard, linear algebra and involution forms in T; the stronger cover theorem and the search lower bound in E.
- The equivalence of the scale-last game itself with RW. It uses a [further note](../results/program/quantifier-tradeoffs/RW.md) that neither reader went through. The proof in P does not need it.
- The Lean builds and the scripts that come with the write-ups.

## What the result depends on

Only on results in this repository. RW ↔ Q over PA (A, section 2) is checked by a second reader. The other steps are in U, M, T, E and P and were read here. No published theorem is used.

## Status

The status of this claim goes from draft to **checked by a second reader**, with no further assumption. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written".

- The headers of T, E and P now name this claim with its own status. The headers of U and M name the steps of it that they hold. Every other claim in the five files stays draft. So does the separate entry for the size of a largest family on the page for ET, although section 1 of E was read as a step.
- The status is repeated on the pages for [3Q](../principles/3q.md), [ET](../principles/et.md), [FP](../principles/fp.md) and [RW](../principles/rw.md), in the [list of principles](../principles/README.md), on the [topic page](../results/rw/README.md), on the definition pages for [one](../definitions/woodin.md) and [infinitely many](../definitions/infinitely-many-woodins.md) Woodin cardinals, in the [criteria](../method/criteria.md), in the [history table](../history/README.md), and in dated notes in the [history entry](../history/lines/rw-unf.md).
- The bounds that 3Q, ET and FP take over from RW stay draft on their pages. No report here judged them.
- C keeps its status. So do the one-word entries for whole files in `history/sources.tsv` and `site/data/source-map.json`, because those files hold other claims too.
- Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits U or P can take points 1 to 3 from here.
