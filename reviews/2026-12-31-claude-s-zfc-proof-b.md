# Report: One public game is provable in ZFC

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/rw/replay-windows/one-game-investigation.md` and section 6.1 of `results/rw/replay-windows/replay-windows-audit.md`, repository at commit 955a9dd2d97b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not named in the source)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: ZFC proves, for all d ≥ 0 and k ≥ 1 at once, that some N > k satisfies S(d,k,N). So if ZFC is consistent, PA with this statement does not prove Con(ZFC). For each fixed d, second-order arithmetic with determinacy for projective sets defined without real parameters already proves the statement for that d.
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 3.

## The claim as I understood it

A board is one finite causal table G from d+2 words of length N to a word of length N. Keeper first fixes a side and one strategy for the bit game that produces x and y. In each of k rounds Challenger picks a compatible bit play, and the two sides then write d whole words in turn. Or Challenger goes back to a saved point just before a whole-word move. Each round adds an output row. Keeper then moves a cut upward, staying at most N. If Keeper is A, every row from an earlier round must have a 1 between the old and the new cut. If Keeper is B, no earlier row may have a 1 there. S(d,k,N) says that Keeper can finish on every board of length N. The claim is that a suitable N exists for every d and k, as one theorem of ZFC and not one theorem for each d.

## Checked

All of sections 1 to 4 of the investigation, line by line, and section 6.1 of the audit.

1. **The auxiliary game (section 2).** For a real w the sets arithmetical in w are listed by countably many formulas, and each listing map is Borel. So the real quantifiers become number quantifiers, and the payoff is Borel for each d. For variable d this is a recursion inside ZFC, so nothing is lost in uniformity. Moves come from a set of four symbols, which is within Martin's theorem. I checked the order of moves: A's simulated strategy needs only B's earlier pairs, and B's may also use the current pair of A.
2. **The fixed collection C (section 2).** The opponent's extra track is set to r, so r is computable from the play w. If the opponent's stream is in C, then w is arithmetical in r. Together these give equality of the two collections, for both sides. This is the key step and it is correct. The negated condition for B also comes out with its quantifiers over the same C.
3. **The infinite losing board (section 3).** A win at length N gives a win at length N+1 on any extension: play the old strategy on the truncated game, fill in new bits freely, keep the cuts. Distinct saved plays may become equal when truncated, but they stay distinct occurrences, which the rules allow. So losing boards are closed under truncation, and Kőnig's lemma applies.
4. **Bad histories (section 3).** By the same monotonicity, losing at arbitrarily large N is the same as losing at every legal N. So any legal Keeper move, including an infinite strategy or a cut, keeps a bad history bad. At a Challenger turn the sets E_N are nonempty, decreasing and clopen. Membership is decided by a finite search that reads only the first N bits. The leftmost path through the resulting tree is computable from one jump of the history joined with g, so it lies in C. Both the history and g are in C at every stage.
5. **The contradiction (section 4).** Keeper's witnesses are existential over C for either side, and Challenger's moves are in C by step 4. The residual assertion at a saved point depends only on the moves before it, so a replay does no harm. Only finitely many witnesses are chosen, so no choice principle is hidden. For A, each older row has 1s above any bound. For B, the previous cut already lies above all 1s of the older rows, and the free birth interval is exactly what the new row needs. After k rounds all tests are passed at every N at least the last cut, which contradicts badness.
6. **The consequence for Con(ZFC).** ZFC proves PA and the uniform statement about the natural numbers. If PA with the statement proved Con(ZFC), ZFC would prove its own consistency. Gödel's second theorem finishes. Correct.
7. **The fixed-d bound (audit, section 6.1).** If S fails for the given d, there is a least failing k. The leftmost infinite losing board is then arithmetically definable with no parameter, and also no number parameter. Substituting it gives a payoff defined by one projective formula without real parameters. Determinacy gives a strategy that wins against all reals. The argument of section 3 then runs with C replaced by all reals. Arithmetical comprehension gives the paths, and the invariant "there is a bad history of n moves with the right residual assertions" has fixed complexity, so the induction scheme covers it. This works for nonstandard k in a model as well.

Independent tests:

- By hand: every N that works is at least 2k, because k cuts must rise strictly from k. For k = 1 no row is ever tested, so N = 2 works. For k = 2 the only tested row is the first. The choice then reduces to one finite game about the bit at position 4, so N = 4 works for every d.
- By a small script of my own for d = 0: 60 random boards for each k = 1, 2, 3, with lengths up to 4 and an exact search. No board had a Keeper win that was lost at a greater length. For k = 1 all lengths 2 to 4 won. For k = 2, length 3 always lost and length 4 always won. For k = 3, length 4 always lost. This agrees with the hand results. The sample is small and does not test replays, which need d at least 1.

## Not checked

- Martin's Borel determinacy theorem is taken as published. I looked up its statement in an encyclopedia article (any set of moves, any Borel payoff), not in the paper.
- The attribution of the method to Goldberg, Kechris, Solovay, Koellner and Woodin in section 5 was not compared with those sources. The proof does not use them as steps.
- Sections 6.2 and 6.3 of the audit (lower bounds for the one-game version) and the rest of the audit's claims about RW are outside this claim. I read section 3.2 only for the compactness argument that section 6.1 uses.
- I did not read the earlier Replay Windows draft. The proof does not depend on it.
- Another report on this claim was present under a similar name. I did not open it.

## Findings

1. Place: audit, section 6.1, "the compactness argument of §3.2 for the saved moves and cuts".
   Problem: minor. Section 3.2 treats a different contest, in which Challenger keeps offering new tables and comprehension supplies Keeper's answers. The reader has to remove the registration step, and replace the comprehension step by the strategy from determinacy.
   Repair: refer to section 3 of the investigation, with C replaced by the collection of all reals, and state the induction formula.
2. Place: investigation, section 3, definition of "bad" and fact 1.
   Problem: minor. Fact 1 needs that a win at one large N remains a win at greater N for a partial history, not only for the empty one. The text says this for boards, and for histories only later, with "by the same padding argument".
   Repair: state the monotonicity once, for all partial histories, before fact 1.
3. Place: investigation, section 3, fact 2, "the finite menu and the entire history are coded in C".
   Problem: minor. The history includes Keeper's infinite strategy and Keeper's chosen witnesses. They are in C by the lemma and by the choice made in section 4, but section 3 is written before that choice is fixed.
   Repair: add to section 3 that every Keeper move, too, is taken from C.

## What the result depends on

Nothing else in this repository. Outside it: Martin's Borel determinacy theorem for the ZFC claim, and the stated determinacy scheme for the fixed-d claim.

## Confidence

About 97 percent for the ZFC theorem and its consequence, about 95 percent for the fixed-d bound. Two things would lower this. One is a position in which a win at length N fails to carry over to length N+1. The other is a Challenger move, needed to keep a history bad, that is not arithmetical in that history.
