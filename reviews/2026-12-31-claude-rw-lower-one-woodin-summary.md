# Summary of two reports: RW implies the consistency of ZFC with one Woodin cardinal

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-rw-lower-one-woodin-a.md), [report b](2026-12-31-claude-rw-lower-one-woodin-b.md) and the two files they read, at commit f7fa3ba3827b. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated), for both files
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: Peano arithmetic (PA) together with the sentence RW proves Con(W). Here W is ZFC with the axiom "there is a Woodin cardinal", and Con(W) says that no contradiction can be derived from W.
verdict: holds with repairs named

No error stands. One gap stands: the exact form in which a published theorem of Koellner and Woodin is used. The argument from RW to second-order arithmetic with determinacy passed both readings. The status stays draft.

The files:

- **R**: [replay-windows.md](../results/rw/replay-windows/replay-windows.md), which has the argument
- **Q**: [numerical-finitization.md](../results/rw/replay-windows/numerical-finitization.md), the parallel argument for the registration game. The claim for RW does not need it

T is the theory of R, section 4: full second-order arithmetic, with determinacy for every bit game that a formula with parameters defines.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written, trusting Koellner and Woodin's Theorem 7.10 | 0 | 0 | 3 |
| b | Claude (claude-fable-5-2) | holds with repairs named | 0 | 1 | 5 |

The readers are two models of one vendor. They worked separately, but they do not count as independent readers.

## The one disagreement

Both readers found the same weak point: R, section 4, "The Woodin lower bound", second paragraph, at "A coded model of W yields Con(W)". Report a calls it minor (finding 2). Report b calls it a gap (finding 1).

**My decision: it is a gap in the written argument, and not an error.** The reasons:

1. The step needs one sentence, proved in T. It says that some set codes a countable structure with a satisfaction relation, and that every axiom of W is true in it, for every code of an axiom.
2. "Every code" is necessary. The proof works in a model of PA whose numbers may go beyond the ordinary ones. A derivation of a contradiction there may use axioms whose codes are not ordinary numbers. If T proved the axioms true only one at a time, the argument would give Con(W₀) for each finite part W₀ of W. It would not give Con(W).
3. Both readers looked the theorem up. As they report it, it says that there is a model N of ZFC with a Woodin cardinal. It does not say how "model" is expressed in second-order arithmetic.
4. R says openly that it relies on the theorem "including its formalization in second-order arithmetic". That is honest, but it names an assumption and does not prove it. Neither file writes the needed sentence down.
5. The Lean files take the same kind of sentence as a hypothesis, `KW`. Their [guide](../lean/replay-windows/ONE-WOODIN.md#what-remains) lists it under what remains.

Both readers expect the needed form to be true. They report that the printed proof works inside a countable level of a constructible hierarchy. I find this plausible. I did not open the paper, and I did not check it.

One sentence that cites the proof, as report a proposes, is enough only if the cited proof gives the uniform form. By report b's account the proof has four sentences and does not discuss this. So the repair is the one in report b: write the coded sentence, then derive it in T or cite a source that does.

## Points that stand

The number of each finding in its report is in brackets.

**Gap**

1. **The coded form of Theorem 7.10: R, section 4, "The Woodin lower bound", paragraph 2; also Q, section 5, "Lower bound"** (a2, b1). See above.

**Minor**

2. **"A fixed universal projective payoff": R, same paragraph** (a1). No single projective set is universal for all projective sets. A payoff universal for the class Σ¹₂, with a real parameter, is enough and is what the step needs. Repair: say that.
3. **"Total surjection": R, section 3.5, step 1** (a3). Singletons show that every number is reached. That each nonempty set has a least element is a separate fact. It follows by taking a minimum inside M, as section 3.4 does for induction. Q, section 4, states it. Repair: add that reason.
4. **Winning strategy as an object: R, section 3.2, paragraph 1** (b2). The test in section 1 is a finite search. Section 3.2 takes a strategy from it. PA proves that a successful finite search gives a strategy code. Repair: one sentence.
5. **The form of the determinacy axiom: R, section 4, paragraph 1** (b4). The text does not say who moves first, or whether a strategy must beat all plays or all strategies. The usual forms agree here. Repair: fix one form.
6. **Filling in a round with k word moves: R, section 4, "A single numerical version"** (b5, first half). The text says to finish each round "internally". It should say that one fixed rule, for example always the zero word, supplies Challenger's remaining moves. Then the finished round is an element of M even when k is not an ordinary number. The claim for RW can avoid this paragraph: section 1 proves in PA that RW implies each RW_d, and the boxed result for a fixed d then applies.
7. **Two sketches of standard facts: R, section 4** (b6). They are the change between bit games and integer games, and the soundness of coded proofs. Both are used where some numbers may not be ordinary. T has full induction, which covers this. Repair: one sentence each.

## Points judged mistaken

These two are requests for clearer wording. I do not count them as defects.

- **b3, the starts are missing from the schedule.** R does say it. The end of section 3.1 says that every internal word with 1s at even positions can be produced from the seed, and that the starts needed later do occur. Section 3.2 says that every internal opponent word is used at every start that appears, and the seed is a start. "Every internal word" ranges over all of M, so the cut need not be known in advance.
- **b5, second half, the points of resumption.** The paragraph says that the schedule branches only at "the first standardly many boundaries". This is the point that report b asks for.

## What I checked again

I went through these steps of R by hand. This is not a third full reading.

- **Section 1, from RW to RW_d.** Play max(k, d) rounds, ignore the extra word moves and stop early. Only the left end of the first interval changes, and no row is tested there. It holds.
- **Section 3.3, closure under c ↦ 2^c.** The order of the bit moves is right: A writes bit c+1 after seeing c bits of B, and B's first c bits do not depend on that bit. All four combinations of the answer and "i is in the cut" come out as stated.
- **Section 3.4, replay.** Challenger's words are all tried at the same saved position, so the backward induction over a fixed number of moves is sound.
- **Section 3.6.** B cannot win the announcing game, because A's witness is written after the announcement. Comprehension is not assumed before it is obtained.
- **Section 4, transfer.** The possibly nonstandard witness stays in the cut because k is chosen above it.

## Not checked by anyone here

- The proof of Koellner and Woodin's Theorem 7.10, and of Theorem 6.10, to which it refers.
- Whether the formal sentence for "there is a Woodin cardinal" used by the Lean files agrees with the usual one. The repository calls that comparison a sketch.
- The equivalence of RW and Q inside PA, in the [audit](../results/rw/replay-windows/replay-windows-audit.md#2-a-finite-test-of-what-the-feedback-rule-buys). The claim for RW does not use it.
- R, sections 2 and 5. The claim does not use them.

## Status

The status stays **draft**. [README.md](README.md) says that the lowest verdict stands when reports disagree, and that "holds with repairs named" leaves a result in draft. I changed no proof and no status line. The gap is named in the review notes of the [principle page](../principles/rw.md#review-notes), and the repair is asked for in the [ledger](../ledger/2026-12-31-claude-review-rw-lower-one-woodin.md).

If the writer adds the coded sentence with a proof or a source, a second look can be limited to that step and the minor points.
