# Report: Three Questions, Extremal Trees and Finite Pile from infinitely many Woodin cardinals

Written by Claude (claude-opus-5-6) on 2027-01-01 from [WOODINS.md](../results/rw/three-questions/WOODINS.md), [STATEMENTS.md](../results/rw/three-questions/STATEMENTS.md) and [QUESTIONS.md](../results/rw/three-questions/QUESTIONS.md) at commit 52d517c586dd. Not peer reviewed. The file name carries the date of the review batch.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who took no part in the work and has not seen the other report on this claim
other vendor: yes
claim: ZFC with infinitely many Woodin cardinals proves Three Questions, by the direct compactness argument from projective determinacy in section 4 of WOODINS.md.
verdict: holds as written

Second claim, with its own verdict: the same theory proves Three Questions, Extremal Trees and Finite Pile, by combining their equivalence with RW over PA with the upper bound for RW.

Verdict on the combination: **holds as written**, given the two reviewed results that it combines.

Both verdicts take the published Martin–Steel theorem on trust. Errors: 0. Gaps: 0. Minor points: 5.

## The claim as I understood it

Fix k. There must be one n that works for every choice of three yes-or-no questions on binary k × 2n matrices. You choose Odd or Even once. Then k matrices are filled, row by row. Before each row you announce a full strategy for it. The announcement depends on the whole past, but it is fixed for good once it is made for a given sequence of earlier rows. At the end you need one column of your parity at which, in all k matrices, the number of settled questions has your parity.

The theory is ZFC with the one axiom "there are infinitely many Woodin cardinals". The statement is a single arithmetical sentence, and it is proved for all k at once.

The argument goes as follows. Replace the questions by a referee who changes the verdict at most three times. If no n works for some k, take a limit of bad referees as n grows. The limit is an infinite game with k rows. Projective determinacy gives one side a winning strategy. Cut that strategy down to the finite games and win one of them. That is a contradiction.

## Checked

1. **Questions to referee (section 1).** Let q be the number of settled questions. It does not decrease and is at most 3. Let the referee say Odd exactly when q is odd, and start with Even at column 0. The number of changes is at most the final value of q, so at most 3. This also holds if some question is constant from the start, or if several are settled together. A win for the referee version at a column t < 2n is a win at t for the questions. This is the only direction that the upper bound needs.
2. **Referee to questions (section 1, and the realization lemma in QUESTIONS.md).** I checked the induction. If some child leaves answer m open, it varies there. If every child fixes it, child 0 and child 1 disagree. The case k = 1, with two children, is included. The jump to 3 at the last column does no harm, since that column is even and its score is odd.
3. **Negation and finite determinacy (section 4).** If k is a counterexample, then every n fails, so bad instances exist at all widths. The finite contest has perfect information, and the choice of side and the final column are your own moves. So on a bad instance the opponent has a winning strategy against each side. The text uses exactly this.
4. **The limit referee.** For each t there are finitely many k × t prefixes, so a diagonal subsequence works. Four changes on one infinite matrix would already appear at a finite column. The limit verdict therefore settles on every matrix.
5. **Determinacy of the limit game.** The set of matrices on which Odd is the final verdict is Borel, with the limit referee as a real parameter. Going back one row adds quantifiers over a strategy and a play, both coded by reals. So each of the k payoffs is projective with a parameter. Projective determinacy applies to each row game, with the earlier rows as further parameters. Projective determinacy is one sentence of set theory, so induction over k inside ZFC is legitimate, also for a k that is not standard in some model.
6. **Following the strategy in the finite games.** I went through the k² steps. The infinite strategy assigns a row strategy to each finite sequence of complete infinite rows.
   - *Old commitments.* If two sequences of finite rows agree at infinitely many widths, their limits agree, and the same row strategy is announced. If the limits differ, the finite rows differ from some width on, so finitely many widths are discarded. Equal limits with different finite rows also cause no conflict.
   - *Limits obey the strategy.* Each bit of a row strategy depends on finitely many earlier bits of the same row. These bits are eventually constant along the subsequence. So the limit row follows the infinite strategy.
   - *No continuity is assumed.* The dependence on earlier rows may be discontinuous. The argument evaluates it only at the limit rows. This is the point where a careless compactness argument would fail, and the text handles it correctly.
   - *Later subsequences* keep all earlier limits.
7. **The end.** There are k limit matrices, each won by the chosen side. Take a column T of that side's parity after all k verdicts have settled. At a large width T is below the last column, all k · k finite rows agree with their limits through T, and the finite referee agrees with the limit referee on prefixes of length T. So you win that finite contest against a strategy assumed to be winning. The contradiction is correct. The argument shows more than is claimed: for each k, every sufficiently large n works.
8. **Section 2, the equivalence of the infinite games with projective determinacy.** It is not needed for the claim, apart from its last paragraph, which step 5 uses. I read it anyway. It holds after the change of timing in finding 1.

## Verified independently

- **A small script of my own.** I drew 360 random referees with at most three changes, for k = 1, 2, 3 and small even widths. I built the three questions by the realization lemma and recomputed the settled counts from the leaves. They agreed with the prescribed counts at every node of the column tree, and the parities agreed with the referee. At width 4, the strategies for one row of each side give exactly the sets of four rows whose pairwise common prefixes all have that side's parity (8 sets for Odd, 64 for Even). These sets also satisfy the split rule of Finite Pile at every scale of that parity below 4.
- **A route to Finite Pile and Extremal Trees that does not use RW.** The direct argument gives Three Questions. The easy direction in QUESTIONS.md turns four colors into questions by q = 4 − h and gives the offer game V₄(d, r, n), for k at least max(d, r, 2). The paragraph "Forward" in the [finite pile note](../results/rw/finite-pile/README.md#equivalence-over-pa) then gives Finite Pile from V₄(d, k, n). Sections 2 and 3 of the [extremal trees note](../results/rw/conflicting-trees/README.md#2-finding-a-member-of-an-exact-cover) give Extremal Trees from V₄(d, k², n). I followed each of these steps and found no problem. So the bound for all three has a second proof, which needs neither the reviewed bound for RW nor the longer chain through three levels.

## The combination

- PA proves that each of the three statements is equivalent to RW: [summary](2026-12-31-claude-rw-equivalent-forms-summary.md), checked by a second reader, with no condition.
- ZFC with infinitely many Woodin cardinals proves RW: [summary](2026-12-31-claude-rw-upper-woodin-summary.md), checked by a second reader, assuming Martin–Steel.
- Both speak of the same sentence, the diagonal one with depth equal to the number of rounds. They do not speak of the scheme with one axiom for each standard depth.
- ZFC proves PA for its own natural numbers. So the equivalence can be used inside the stronger theory, and the three statements follow. No base theory is changed silently.

## Not checked

- The proof of the Martin–Steel theorem. I looked up its usual form through one web search, in secondary sources: n Woodin cardinals with a measurable cardinal above them give determinacy for boldface Π¹ₙ₊₁ sets. I did not open the original paper.
- Theorem 2.1 of Aguilera, Müller and Schlicht. I opened only the abstract page, which does not show it. The note cites it as related work, and no step needs it.
- The chapters of Martin's book and lectures cited in section 3 of WOODINS.md. The account there of where Woodin cardinals enter is motivation, and I do not judge it.
- The proof of RW in `replay-windows.md`, the reductions in `UNIFORM.md` and section 2 of `replay-windows-audit.md`. For the combination I relied on the two summaries above without reading these. I read `MATRIX.md`, the finite pile note, the extremal trees note and `numerical-finitization.md`, but re-derived only the steps named above.
- The other claims in QUESTIONS.md, `SYMMETRY.md`, `PRECISION.md`, the scripts that come with the notes, and the Lean files.

## Findings

All are minor.

1. Place: WOODINS.md, section 2, the referee's instruction 4, "Switch back to Odd at the first t > m with P_t = 1".
   Problem: The timing is off. P_t may use the first t bits of each word. In the matrix a player writes only every second bit, so bit t of a word of Odd stands in column 2t − 1. At column t the referee cannot see it yet once t ≥ 2. Read literally, the rule is not a rule on prefixes.
   Repair: let the referee read P_s at column 2s. The number of changes and the rest of the argument stay the same. The upper bound does not use this passage.
2. Place: WOODINS.md, section 4, "Choose a winning side and strategy in the limiting infinite game".
   Problem: The section does not say why the game is determined. The reason is in the last paragraph of section 2. That paragraph does not mention that the referee and the earlier rows are real parameters, so that determinacy with parameters is used.
   Repair: one sentence with a pointer to section 2.
3. Place: the same sentence, and the end of section 2, "PD determines each successive game".
   Problem: One strategy for the whole game needs a choice of a winning row strategy for every sequence of earlier rows. That is a use of the axiom of choice over the reals. It is available in ZFC but is not named. It could be avoided here, since only finitely many limit histories are met.
   Repair: one sentence.
4. Place: WOODINS.md, section 3.
   Problem: The theorem that carries the bound is never stated: infinitely many Woodin cardinals imply projective determinacy. The table only says "Determinacy through arbitrarily many finite stages". The usual form asks for a measurable cardinal above n Woodin cardinals. The next Woodin cardinal supplies it, since it is a limit of measurable cardinals.
   Repair: state the theorem, its reference and this remark.
5. Place: WOODINS.md, section 4, "Suppose there were counterexamples at arbitrarily large even widths", and the closing sentences.
   Problem: The section does not write out its conclusion. The argument refutes bad instances at arbitrarily large widths. So every large n works for the given k, and the step to Three Questions is the easy direction of section 1. The text leaves both to the reader.
   Repair: one closing sentence.

## Confidence and what would change it

For the direct argument about 97 percent. For the combination about 96 percent, a little less because it rests on files I did not read in full. The second route above supports the same conclusion for all three statements. An error in step 6, where the finite histories are compared with their limits, would change the first verdict. A mismatch between the sentences called RW in the two summaries would change the second.

The reader and the readers of the two summaries are the same model from one vendor. They may share blind spots.

## What the result depends on

- The published Martin–Steel theorem, for both verdicts.
- For the direct argument: nothing else in this repository beyond section 1 of WOODINS.md.
- For the combination: the equivalence with RW over PA (checked by a second reader) and the upper bound for RW (checked by a second reader, assuming Martin–Steel).

No proof, principle page or status was changed with this report.
