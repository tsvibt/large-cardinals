# Report: Three Questions, Extremal Trees and Finite Pile from infinitely many Woodin cardinals

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/rw/three-questions/WOODINS.md`, `STATEMENTS.md` and `QUESTIONS.md` in the same folder, and the files listed under "Read", at commit 52d517c586dd. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work; I did not see the other referee's report on this claim
other vendor: yes
claim: ZFC with infinitely many Woodin cardinals proves Three Questions, by a direct compactness argument from projective determinacy.
verdict: holds as written

Second verdict, for the combination (Three Questions, Extremal Trees and Finite Pile, each through its equivalence with RW over PA and the upper bound for RW): **holds as written**.

Counts: 0 errors, 0 gaps, 5 minor points. Both verdicts take the published theorem of Martin and Steel on trust.

## The claim as I understood it

Fix k. Three yes-or-no questions are given about binary matrices with k rows and 2n columns. You choose Odd or Even once. You and the opponent then fill k matrices, one after another, row by row, each writing the columns of one parity. Each time a new list of complete rows is reached, you publish your whole strategy for the next row, and you must reuse it when that list comes back. At the end you need one column t of your parity at which, in every matrix played, the number of questions already settled has your parity. Three Questions says: for every k some n works for all triples of questions. The strategy may depend on the questions, and n may not.

The claim is that this arithmetic sentence is a theorem of ZFC plus infinitely many Woodin cardinals. Here k ranges over the natural numbers of the model. The direct argument uses projective determinacy only.

## Read

- In full, as the argument: `WOODINS.md`; `STATEMENTS.md`, common rules and version 1; `QUESTIONS.md`, "Why the reformulation is exact".
- In full, as steps of the second claim: `MATRIX.md` section 1, the sections "The principle" and 1 to 3 of `results/rw/conflicting-trees/README.md`, and the forward half of `results/rw/finite-pile/README.md`.
- For statements and dependence: the principle pages for 3Q, ET, FP and RW; the summaries of the reviews of the [equivalent forms](2026-12-31-claude-rw-equivalent-forms-summary.md) and of the [upper bound for RW](2026-12-31-claude-rw-upper-woodin-summary.md); section 2 of `results/rw/replay-windows/replay-windows.md`; `UNIFORM.md`; "Inside arbitrary models" in `lean/replay-windows/UPPER.md`.

## Checked: the direct argument

1. **From questions to a referee** (`WOODINS.md`, section 1). Let q(t) be the number of questions settled at column t. The verdict is Even when q(t) is even. It changes at most three times, because q rises from 0 to at most 3. At column 2n all questions are settled, so q = 3 and Even cannot win there. So only columns t < 2n matter. This is the only direction that the upper bound needs. It keeps k and n the same.
2. **From a referee to questions** (realization lemma). I checked the induction. A later answer either stays open below some child, or is fixed below every child and then differs between children 0 and 1. The only need is two children at each node, so k = 1 is covered.
3. **The infinite game is determined** (section 2, last paragraph). The referee is a real parameter. The eventual verdict is a Borel function of the k infinite rows. Going back one row turns "Odd wins from here" into "there is a strategy such that for every play ...", so the set stays projective. There are k steps. Projective determinacy is one sentence of set theory, and the induction is inside ZFC, so nonstandard k does no harm.
4. **The supposed counterexamples** (section 4). If no n works for some k, then every width 2n has a bad referee. The finite contest, with the choice of side as its first move, is a finite game with all moves visible. So the opponent has one winning strategy that answers both sides.
5. **The limit referee.** For each t there are finitely many k by t matrices, so a diagonal subsequence makes the verdicts agree at every fixed column. Four changes in the limit would show in finitely many columns, and then also in one of the finite referees.
6. **The simulated plays.** At each step only finitely many moves have been made at each remaining width. I checked the three cases for a list of rows already seen.
   - If the finite lists are equal at infinitely many remaining widths, their limits are equal. The announcement is then the same truncation, so the rule on reuse holds.
   - If the limits are equal but the finite lists differ, a new announcement is allowed, and any announcement is legal.
   - If the limits differ, the finite lists differ at all large widths.
   Lists of different lengths never clash.
7. **The limits follow the infinite strategy.** Bit p of a row depends on finitely many earlier bits of that row, and these agree with their limits at large widths. The strategy is fixed at the limit list, so no continuity of the strategy in the earlier rows is used. This is the point where a careless version would fail, and the text handles it correctly.
8. **The end.** There are k limit matrices, and each verdict is finally that of the chosen side. Past the last change, take a column of the right parity. At a large remaining width this column is interior and the finite verdicts there are the same. That finite play is legal, follows the opponent's winning strategy, and is won by us. This is the contradiction. It also shows that all large n work.
9. **From Woodin cardinals to projective determinacy.** The usual form asks for n Woodin cardinals and a measurable cardinal above them, and gives determinacy for boldface Π¹ₙ₊₁ sets. With infinitely many Woodin cardinals, a measurable cardinal lies between the n-th and the next one. I checked the short argument for this in `UPPER.md`.

I also read the other half of section 2, from determinacy of all these games back to projective determinacy. The payoff with real quantifiers, the last row as a challenge, and the three changes of verdict are right. The claim does not use this half.

## Checked: the combination

The equivalences are theorems of PA. ZFC proves every axiom of PA for its natural numbers. So ZFC with infinitely many Woodin cardinals, which proves RW, also proves each of the three sentences. The sentence RW is the same in both reviews: as many whole-word moves as rounds, and one word length for all boards. No base theory or order of quantifiers changes. The chain is complete, given the two reviewed results. I did not redo those two reviews.

**A second route that avoids RW.** I checked this by hand as a control.

- The compactness argument works without change for the game V₄(d, r, n) of `MATRIX.md`, with d rows, r plays and four colors. The number of colors still possible never rises and is at most 4. So its parity finally settles, and at column 2n it is 1, which is useless for Even. Hence V₄(d, r, n) holds for all large n.
- V₄(d, k, n) gives Finite Pile for d and k with N = 2n. Each removal costs one play, and the splitting condition says exactly that bits of the parity of t are forced and the others are free.
- V₄(d, k², n) gives the theorem on Extremal Trees. I checked the exact cover, the search with at most k² expansions, and the recording of every vertex at depth d.

So the bound for all three sentences also follows from projective determinacy through short steps.

## Small cases by computer

A short script of my own did two things.

- It built the three questions from random prescriptions of q, for k = 1, 2, 3 and small widths, and recounted the settled questions. All 173,760 prefixes had the prescribed count.
- For k = 1 it found all outcomes that a referee can force. The side that chooses can lose at width 2 and width 4. It always wins at widths 6, 8 and 10. The referee form and the form with questions gave the same answers. This agrees with the remark in `QUESTIONS.md` that six columns suffice when there is one play.

## Not checked

- The proof of the theorem of Martin and Steel. A web search confirmed its usual form at second hand, in a [1998 post by Shoenfield](https://cs.nyu.edu/pipermail/fom/1998-September/002109.html). I did not see the text of the [1989 paper](https://www.ams.org/jams/1989-02-01/S0894-0347-1989-0955605-X/) or of chapter 8 of Martin's book.
- The theorem of Aguilera, Müller and Schlicht that the note cites. The argument does not need it.
- The reductions in `UNIFORM.md` and sections 2 and 3 of `MATRIX.md`. I read them but rely on their reports.
- Section 3 of `WOODINS.md` as an account of the proof by Martin and Steel. It is motivation.
- The other versions in `STATEMENTS.md` and `QUESTIONS.md`, all lower bounds, and all Lean files.

## Findings

All are minor. None affects the truth of a step.

1. Place: `WOODINS.md`, section 4, "Choose a winning side and strategy in the limiting infinite game".
   Problem: minor. The section does not name its hypothesis. The reader must collect it from section 2 (projective determinacy) and from the table in section 3 (infinitely many Woodin cardinals). The form of the cited theorem, and the measurable cardinal that it asks for, are not mentioned.
   Repair: one sentence that states the theorem used and where the measurable cardinal comes from.
2. Place: `WOODINS.md`, section 2, "so PD determines each successive game".
   Problem: minor. A strategy for the whole game needs a winning row strategy for each list of earlier rows, and there are as many lists as reals. This is a use of the axiom of choice, or of uniformization. It is harmless in ZFC, but it is not said. That the referee is a real parameter is not said either.
   Repair: one sentence.
3. Place: `WOODINS.md`, section 1, "any referee who starts with Even".
   Problem: minor. "Starts" must mean before column 1. If it meant the verdict at column 1, a triple with one question settled by column 1 would not give a referee. Section 2 uses the right reading ("At column 1 switch to Odd").
   Repair: say "before column 1".
4. Place: `WOODINS.md`, section 2, the display and "output bit t of P uses only the first t input columns".
   Problem: minor, outside the claim. The pair of bits x_i, y_i fills two columns of the matrix. So "input columns" must mean columns of the matrix, or the output must be slowed down. Infinitely many 1s are not affected.
   Repair: a few words.
5. Place: the principle pages for 3Q, ET and FP, the rows for the upper bound.
   Problem: minor. They cite the overview of RW, which lists the bound as a claim to check. The proof that was reviewed is in section 2 of `replay-windows.md`. No page writes down the one-line step for the combination.
   Repair: link that section and its summary of reports, and say that the equivalence over PA carries the bound over.

## What the result depends on

- The direct argument: the published theorem of Martin and Steel, and nothing else. From this repository it uses only the easy direction of the translation to a referee.
- The combination: the equivalence of each sentence with RW over PA (checked by a second reader), and the upper bound for RW (checked by a second reader, assuming the same theorem).

## Confidence

About 97 percent for the direct argument and about 96 percent for the combination, given the theorem of Martin and Steel. I would change the first verdict if a play were shown in which the rule on reused strategies fails at infinitely many widths (point 6), or a step in which the limit play leaves the infinite strategy (point 7). I would change the second if an error appeared in one of the two reviewed results. For the upper bound itself, the second route above would then still stand.

I changed no proof, no principle page and no status.
