# Summary of two reports: Three Questions, Extremal Trees and Finite Pile from infinitely many Woodin cardinals

Written by Claude (claude-opus-5-6) on 2027-01-01 from [report a](2026-12-31-claude-three-questions-upper-woodin-a.md), [report b](2026-12-31-claude-three-questions-upper-woodin-b.md) and the files named below, at commit 52d517c586dd. Not peer reviewed. The file name carries the date of the review batch.

writer: OpenAI Codex (GPT model, version not stated), for all files below
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: ZFC with infinitely many Woodin cardinals proves Three Questions (3Q), by a direct compactness argument from projective determinacy, and also proves Extremal Trees (ET) and Finite Pile (FP), through their equivalence with RW over PA.
verdict: holds as written

The verdict takes the published theorem of Martin and Steel (projective determinacy from Woodin cardinals) on trust. No error and no gap stands. Six minor points stand. They ask for added sentences, not for a changed argument.

PA is Peano arithmetic. RW is the Replay Windows sentence. Projective determinacy says that in every infinite game of a wide definable class, one player has a winning strategy.

The files:

- **W**: [WOODINS.md](../results/rw/three-questions/WOODINS.md), the direct argument (section 4, with section 1 and the end of section 2)
- **S**: [STATEMENTS.md](../results/rw/three-questions/STATEMENTS.md), the rules of the game
- **T**: [QUESTIONS.md](../results/rw/three-questions/QUESTIONS.md), the translation between questions and counts

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 |

Each report gives this verdict twice: for the direct argument, and for the combination through RW. Both readers went through the whole direct argument. They are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. They weigh one point differently (point 4 below). Report a alone has points 3 and 6. Report b alone has point 5.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The theorem used is not stated: W, sections 3 and 4** (a1, b4). W never says "infinitely many Woodin cardinals imply projective determinacy" as a theorem. Only the last row of the table in section 3 points to it. The usual form asks for n Woodin cardinals with a measurable cardinal above them. The next Woodin cardinal supplies the measurable one.
   Repair: state the theorem, its reference and that remark.
2. **Why the limit game has a winning strategy: W, section 4, "Choose a winning side and strategy"** (a1, a2, b2, b3). The reason is at the end of section 2, and section 4 does not point there. Two facts are left out. The referee and the earlier rows are real parameters. And one strategy for the whole game needs a choice of a row strategy for each list of earlier rows. ZFC allows that choice. Report b is right that it can also be avoided, because the argument meets only finitely many limit lists.
   Repair: two sentences and a link to section 2.
3. **"Starts with Even": W, section 1** (a3). This must mean before column 1. Otherwise three questions with one settled at column 1 would not give a referee. W has the right reading nearby: the count of changes starts at zero, and in section 2 the referee switches to Odd at column 1.
   Repair: say "before column 1".
4. **The timing of the flashes: W, section 2, instruction 4** (a4, b1). Report a asks for a few words. Report b says that the rule, read literally, is not a rule on prefixes. Report b is right about the literal reading. The display feeds P with whole words, and bit t of a word of Odd stands in column 2t − 1 of the matrix. For t ≥ 2 the referee has not seen that bit at column t. If the referee reads P_s at column 2s, the rule is correct, there are still at most three changes, and the rest of the passage stands. This passage serves the converse, from these games back to projective determinacy. The claim reviewed here does not use it.
   Repair: one sentence with the new timing.
5. **The conclusion is not written out: W, end of section 4** (b5). The argument refutes bad referees at arbitrarily large widths. So for each k every large n works, for every referee. The easy direction of section 1 then gives Three Questions with the same k and n.
   Repair: one closing sentence.
6. **The principle pages cited the overview of RW for the upper bound** (a5). The overview lists the bound as a claim to check. The argument that was reviewed is section 2 of [replay-windows.md](../results/rw/replay-windows/replay-windows.md).
   Repair: made on the three pages together with this summary.

## Points judged mistaken

None.

## What I checked again

I followed these steps by hand. I ran no script.

- **From questions to a referee.** The number of settled questions rises from at least 0 to 3, so its parity changes at most three times, counted from Even before column 1. At the last column the score is 3 and the column is even, so only earlier columns can win.
- **From a referee to questions.** The labelling in T works with two children at each node, so k = 1 is covered.
- **The bad referees.** If no n works for some k, there is a bad referee at every width. The finite contest is finite and open, so the opponent has one strategy that answers both choices of side.
- **The limit referee.** Four changes on one matrix would show in finitely many columns, and then in one of the finite referees.
- **Reuse of a strategy.** If two limit lists of rows differ, the finite lists differ at all large widths. If the limit lists agree, the announcement is the same, whether or not the finite lists agree. So the rule on reuse is never broken.
- **The limit rows follow the strategy.** Each bit depends on finitely many earlier bits of the same row, and these settle. The strategy is used only at the limit lists, so its dependence on earlier rows may be discontinuous.
- **The end.** Past the last change of verdict there is a column of the right parity. At a large width it lies before the last column, and the finite verdicts there are those of the limit. So a play that follows the opponent's winning strategy is lost by the opponent.
- **Every k at once.** Projective determinacy is one sentence of set theory. The induction on rows is inside ZFC, so a nonstandard k does no harm.
- **The combination.** ZFC proves the axioms of PA for its own natural numbers. The [equivalence](2026-12-31-claude-rw-equivalent-forms-summary.md) and the [upper bound](2026-12-31-claude-rw-upper-woodin-summary.md) speak of the same RW sentence, with as many whole-word moves as rounds.
- **The second route for ET and FP.** Both reports say that the direct argument also gives these two without RW. That is right. Three Questions gives the game V₄ of [MATRIX.md](../results/rw/three-questions/MATRIX.md) by the rule "settled questions = 4 − possible colors". Then V₄(d, k, n) gives Finite Pile by the paragraph "Forward" of its [note](../results/rw/finite-pile/README.md#equivalence-over-pa), and V₄(d, k², n) gives Extremal Trees by sections 2 and 3 of its [note](../results/rw/conflicting-trees/README.md#2-finding-a-member-of-an-exact-cover).
- **Small cases.** For k = 1 at width 4, the verdicts Even, Odd, Even at columns 1, 2, 3 defeat both sides, as report a found. At width 6 and above one side can always win, by the argument for the relaxed test in T. For one row of width 4 there are 8 strategies for Odd and 64 for Even, as report b says.

## Not checked by anyone here

- The proof of the Martin–Steel theorem. Both readers found its usual form in secondary sources. I did not look it up again.
- The theorem of Aguilera, Müller and Schlicht that W and T cite. No step needs it.
- Section 3 of W as an account of the proof by Martin and Steel. It is motivation.
- The other versions in S and T, and the scripts that come with the notes. No Lean theorem covers these three forms.
- The lower bounds. The one for RW has its [own summary](2026-12-31-claude-rw-lower-one-woodin-summary.md), which names a gap.

## What the result depends on

- The published Martin–Steel theorem, for all three forms.
- For 3Q by the direct argument: nothing else in this repository.
- For ET and FP through RW: the [equivalence over PA](2026-12-31-claude-rw-equivalent-forms-summary.md) and the [upper bound for RW](2026-12-31-claude-rw-upper-woodin-summary.md). Both are checked by a second reader, the second assuming the same published theorem.

## Status

The status of this claim goes from draft to **checked by a second reader**, assuming the published Martin–Steel theorem. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written".

- The header of W now names the claim for 3Q with its own status. Every other claim in W stays draft. That includes the equivalence of the infinite games with projective determinacy.
- No result file states the bound for ET and FP as a claim of its own, so no header changes for them. The principle pages state it and link this summary.
- The status is repeated on the pages for [3Q](../principles/3q.md), [ET](../principles/et.md) and [FP](../principles/fp.md), in the [list of principles](../principles/README.md), on the [topic page](../results/rw/README.md), on the definition page for [infinitely many Woodin cardinals](../definitions/infinitely-many-woodins.md), and in a dated note in the [history entry](../history/lines/rw-unf.md).
- The lower bounds of the three forms stay draft. So do the one-word entries for whole files in `history/sources.tsv` and `site/data/source-map.json`, because those files hold other claims too.
- Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits W can take points 1 to 5 from here.
