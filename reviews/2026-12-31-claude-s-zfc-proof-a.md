# Report: One public game is provable in ZFC

Written by Claude (claude-opus-5-6) on 2026-12-31 (finished 23:16 local time) from `results/rw/replay-windows/one-game-investigation.md` and section 6.1 of `results/rw/replay-windows/replay-windows-audit.md`, as they stand at commit 955a9dd2d97b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: ZFC proves the one-public-game principle S uniformly in d and k, by Borel determinacy, so if ZFC is consistent then PA with S does not prove Con(ZFC). For each fixed d, second-order arithmetic with determinacy for projective sets defined without real parameters proves S for that d.
verdict: holds as written

## The claim as I understood it

Fix d and k. A board sends d+2 words of N bits to a word of N bits, and output bit n depends only on the first n bits of each input. Keeper sees the board and commits, once, to a side and to a strategy for that side in the bit game that produces x and y. In each of k rounds Challenger supplies a bit play that obeys the strategy, or reopens a saved play just before one of its whole-word moves. The whole words are then filled in by turns, A first. At the end of round j Keeper picks a cut larger than the last one. Every row from an earlier round must have a 1 between the two cuts (side A), or no 1 there (side B).

S says that for all d and k some N > k lets Keeper win on every board of length N. For given d, k and N this is a finite test, so S is a sentence of arithmetic.

There are three claims.

1. ZFC proves the single sentence "for all d and k there is such an N".
2. Hence PA with that sentence does not prove Con(ZFC), if ZFC is consistent.
3. For each standard d taken separately, full second-order arithmetic with the scheme of determinacy for projective games without real parameters proves "for all k there is such an N".

## What I read

- The principle page `principles/s.md`.
- All of `one-game-investigation.md`.
- All of the audit. I checked only the parts on which claim 3 rests: the definition of S_d at the start of section 6, section 6.1, and the compactness and induction paragraph in section 3.2.
- Sections 1 and 2 of `replay-windows.md`, for the fuller form of the same compactness proof. I also saw part of its section 3, which is not used here.

I read no earlier report on these files.

## Checked

**The reduction to one infinite board (section 3).**

- A win on a board of length N gives a win on every longer board that extends it. Keeper plays the short game on prefixes, pads its own moves, and keeps the cuts. Saved positions are tracked as occurrences, so two plays with equal truncations cause no confusion. The starting cut is k at every length, so it does not move.
- Hence losing boards are closed under restriction to shorter lengths above k. If no N works, there is a losing board at every length, and a finitely branching tree gives an infinite board all of whose truncations lose. This is the correct negation of "there is N > k".

**The lemma (section 2).**

- For a fixed arithmetic formula, the map from w to the set it defines is Borel. Only countably many formulas occur. So "there is z in C" becomes a countable union and "for all z in C" a countable intersection. The d quantifiers keep the payoff Borel, by induction on d inside ZFC. No single bound on the complexity of the formulas is needed.
- The payoff depends on the whole four-track play w, which the definition of a game allows. Each move has finitely many options. Borel determinacy applies.
- Order of moves: if A wins, the answer x_i uses only B's earlier pairs. If B wins, the current pair of A is already known. The secret track is the fixed real r, so the public answers depend on public moves only.
- On every play against a stream in C = A(r), the play w is computable from r and that stream, so w is in C. Also r is computable from w. Hence A(w) = A(r). Both inclusions are needed, and both are present. The payoff therefore speaks about the same C on all these plays. For side B the lemma gives the exact negation.
- The text does not claim that the strategy beats opponent streams outside C. The later argument never uses such streams.

**Keeping a history bad (section 3).**

- "Bad" is measured with all finite continuations allowed, while the infinite moves come from C. I looked for a mismatch here and found none. Keeper's step needs only that a chosen infinite move restricts to a legal finite move. Challenger's step needs only one infinite move in C.
- For Challenger, the sets E_N are nonempty by finite minimax, are decreasing by the padding argument, and depend only on the menu index and the first N bits. A least index and then a leftmost path through "can be extended into E_N for every N" lies in every E_N. This path is arithmetic in the history and the board, so it is in C. This is the one place where a collection closed only under computation would not do, as the text says.
- A move that only reopens a saved position can be followed by a move of either player. The argument covers both cases.

**The contradiction (section 4).**

- The quantifiers match the sides. A owns the odd words, which are existential in P_C. B owns the even words, which are existential in the negation. Challenger's words are all in C, so the universal assertions apply to them. This includes replays, where the saved position still satisfies the same residual assertion.
- Cuts for A: there are finitely many earlier rows, each with unboundedly many 1s. Cuts for B: before round j is closed, the last cut is past every 1 of rows 1 to j-1. The new cut is placed past row j, which is not tested in round j. The first round tests nothing. The order of choices is right.
- After k rounds the finished history wins at every length that covers the last cut. This contradicts badness.
- Case d = 0: there are no saved positions and the payoff does not mention C. The argument works directly.

**Consequence for PA.** If PA with S proved Con(ZFC), then ZFC would prove Con(ZFC), since ZFC proves PA's axioms about the natural numbers and proves S. By the second incompleteness theorem ZFC would be inconsistent. This uses S as one sentence, which the uniform proof supplies.

**Second-order arithmetic for fixed d (audit, section 6.1).**

- "This board of length N loses" and "it has losing extensions of every length" are arithmetic. So the leftmost infinite path exists and is definable. The least failing k, which may be nonstandard in a model, is defined by being least. So no real parameter and no number parameter remains.
- The payoff with real quantifiers over all reals is then one projective formula without parameters, for standard d. One instance of the scheme gives the side and the strategy.
- The rest is the argument above with all reals in place of C. Challenger's move again exists by arithmetic comprehension. Keeper's witness is taken one at a time. The induction statement is "there is a coded history of j rounds with the invariant". It has a fixed complexity for fixed d, so full induction handles a nonstandard k, and no choice axiom is used.

**A small computation of my own.** I ran a complete minimax, replay included, on 200 random boards: d = 0 and 1, k = 1 to 4, all lengths from k+1 to 2k+5. The outputs depended only on the first two bits of each input. A win at one length was never lost at a longer one. The least winning length was never below 2k. This tests the rule and the monotonicity step only, not the theorem. I also checked the example in section 1 by hand: N = 2k is enough there, and the clock requires it.

## Not checked

- Martin's Borel determinacy theorem, the second incompleteness theorem and weak König's lemma are taken from general knowledge as standard theorems. I did not look up the cited pages.
- The remarks on prior work in section 5, and the links there.
- All other claims in the audit: the equivalences in section 2, the one-bit game in section 3 as a result of its own, the comparison with LT, and the lower bounds in sections 6.2 and 6.3.
- No formal verification was made.

## Findings

Errors: none. Gaps: none. Minor points: 4. None of them affects the verdict.

1. Place: audit, section 6.1, "the compactness argument of section 3.2".
   Problem (minor): section 3.2 treats a different payoff, the one-bit game with question trees. It also leaves out that a common cut must be found for a list of rows whose length may be nonstandard.
   Repair: cite section 2 of `replay-windows.md` ("Uniformity, including the proof in second-order arithmetic"), which has the right payoff and states this step.
2. Place: one-game note, section 3, first paragraph.
   Problem (minor): that a win passes to longer boards is stated in two short sentences, but it is used three times: for the tree, for E_{N+1} contained in E_N, and for "every sufficiently large N".
   Repair: state it as a lemma for an arbitrary history whose cuts are at most N.
3. Place: one-game note, section 3, fact 1.
   Problem (minor): a cut that fails its test also counts as an extension of a bad history. The fact is then true for a trivial reason. The word "legal" leaves it unclear whether such cuts are included.
   Repair: say that a position with a failed test counts as lost.
4. Place: one-game note, opening theorem.
   Problem (minor): the step from the ZFC proof to "cannot imply Con(ZFC) over PA" is not written out.
   Repair: add one sentence naming the second incompleteness theorem.

## What the result depends on

- Claims 1 and 2 depend on no other result in this repository. They use Borel determinacy, a published theorem.
- Claim 3 uses the compactness and induction argument of section 2 of `replay-windows.md`. I read that passage here and found that it applies. I checked it directly and did not rely on its status.

## Confidence

About 97 percent for claims 1 and 2, and about 95 percent for claim 3. Two things would change this: a legal replay after which the residual assertion over C is not the one that was saved, or a Challenger choice whose losing set at length N depends on more than the first N bits. I looked for both and found neither.
