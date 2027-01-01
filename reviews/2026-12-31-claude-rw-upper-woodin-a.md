# Report: RW from infinitely many Woodin cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/rw/replay-windows/replay-windows.md` (sections 1 and 2), `results/rw/replay-windows/numerical-finitization.md` (sections 1 and 2) and `lean/replay-windows/UPPER.md` at commit 281dfd22b6dc. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), one of two separate readers of this claim; the other reader's report was not seen
other vendor: yes
claim: ZFC with infinitely many Woodin cardinals proves RW, the sentence "for every k ≥ 1 there is N > k such that Keeper wins the k-round contest with k whole-word moves and word length N on every board".
verdict: holds as written

Counts: 0 errors, 0 gaps, 5 minor points. The verdict takes the published theorem of Martin and Steel (projective determinacy from Woodin cardinals) on trust.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

## The claim as I understood it

Fix k. A board is a finite function of a start word, two public words and k later words, where output bit t depends only on the first t bits of each input. At every start Keeper commits to a side and to a strategy for that side's bits. Challenger may run any play against the committed strategy, or return to any saved position just before a whole-word move. Each output becomes a row, labelled by the side that was played, and also a new start. At the end of each round Keeper names a larger cut. Every row from an earlier round must have a 1 in the new window if its side was A, and no 1 if its side was B. RW says that one length N works for all boards at once. N may depend on k but not on the board. The claim is that this arithmetic sentence is a theorem of ZFC plus infinitely many Woodin cardinals. The k in it ranges over the ω of the model, which need not be standard.

## What was read

- In full: the principle page, the three files named above, `results/rw/replay-windows/README.md`, and `lean/replay-windows/steel/README.md`.
- In part: `replay-windows-audit.md`, section 2, and `lean-handoff.md`, sections 1 and 2. The direct proof of RW does not need either.
- Lean sources read line by line, not built: `Replay/Game.lean`, `Replay/Limit.lean`, `Replay/Projection.lean`, `Replay/Upper.lean`. Only the statements and short proofs in `Replay/WoodinUpper.lean`, `Replay/AmbientUpper.lean`, `steel/ReplaySteel.lean`, `steel/ReplaySteel/Sequence.lean` and `steel/ReplaySteel/Boards.lean` were looked at.

## Checked

1. **The infinite contest** (`replay-windows.md`, section 2, first three paragraphs).
   - For a fixed infinite board and start, the set of plays where the output has infinitely many 1s is Borel. Display (1) adds d real quantifiers, so the payoff is projective with the board and the start as real parameters.
   - The polarities are right. If A is chosen, Keeper moves at the existential quantifiers of (1). If B is chosen, Keeper moves at the existential quantifiers of its negation. So each saved position keeps a true remaining statement, also when Challenger returns to it, and also when the saved position is before one of Keeper's own moves.
   - Keeper's choice of cut works. It lies past the last 1 of every B row, including the newest, and past a further 1 of each older A row. The next window then contains no 1 of any B row, and the newest row is not inspected in its birth round.
2. **Success persists when N grows** (section 2, "Uniformity"). Keeper simulates the shorter contest. Challenger's words are cut to length N, and Keeper's words and strategies are extended. A play against the extended strategy cuts down to a play against the original one. By the prefix rule the first N output bits agree, and no cut exceeds N. Saved positions are matched by their index, so words that become equal after cutting cause no confusion.
3. **Badness** (position with no successful N).
   - Before a Keeper move: a success at some N after an infinite move gives a success at that N before it, using the move cut to length N. For a cut, N is at least the cut.
   - Before a Challenger move: for each N the set of infinite moves that leave failure at N is clopen, because it depends on finitely many bits. It is nonempty, because a finite move extends. It shrinks as N grows, by point 2. The moves form a compact space, since the list of starts and saved positions is finite and does not depend on N. So one move leaves failure at every N.
   - The same argument applied to the board gives one infinite board that is bad at every N, if no N works for all boards. This is where uniformity over boards comes from, and it is correct.
   - The order of quantifiers is not changed. Keeper's infinite moves may be discontinuous, and the proof never cuts a whole response function to a finite length. It cuts only single moves that were made.
4. **The contradiction.** Following the infinite prescription for k rounds keeps the position bad and passes every inspection. At the end all tests lie below some N, so that N succeeds. Only "for each j ≤ k there is a good and bad history of j rounds" is proved, by induction on j inside ZFC, so nonstandard k causes no problem.
5. **Uniform depth d = k.** In ZFC the iterated projections are defined by recursion on the number of whole-word moves, and projective determinacy is one sentence covering all levels. No truth predicate is needed. The diagonal case is therefore proved directly, without first passing through the separate sentences for each d.
6. **Use of Martin–Steel.** The form I know needs n Woodin cardinals with a measurable cardinal above them for determinacy at level n+1, with real parameters. A web search confirmed this form at second hand. With infinitely many Woodin cardinals take the first n and the next one. The argument in `UPPER.md` ("For a Woodin δ ...") correctly gives a measurable cardinal between them: for b < δ, strength for the set {b} forces j(b) = b and hence b below the critical point.
7. **Lean.** `Replay.RW` in `Game.lean` matches the statement in words: order of moves, resuming before any whole-word move, separate label and designation, the exempt newest row, the starting cut k, and a single N for all boards. `Replay.PD` is ordinary projective determinacy for bit games with real parameters. `Upper.lean` replaces the compactness argument by an ultrafilter limit, so it is a second proof of the finite step. I followed it and found no hidden hypothesis. A search of the two Lean packages found no `sorry` and no declared axiom.
8. **The swapped game in `UPPER.md`.** I checked both transfers of strategies by hand. Counting strategy and payoff pairs by hand gives 524,288 + 59,392 = 583,680, the number in the text.

**Small cases.** I wrote a separate solver for boards that read only the first bit of each input, and ran it on 920 random boards (d = 0 and 1 with k = 2 and 3; d = 2 with k = 2). Each row was eventually constant or periodic. On every board a winning N was found within the range tried (N at most 16, or 14 for d = 2), and every larger N in that range also won. Both small boards in section 1 behave as stated. On the second, at k = 4, Keeper loses at N = 5 to 8 and wins at N = 9 to 12, so the loss there is an effect of small size. I also checked by hand the constant-row criterion in section 2 and the examples in section 1 of `numerical-finitization.md`.

## Not checked

- The proof of the Martin–Steel theorem. I did not see its text, and the numbered theorems from Martin's book cited in `UPPER.md` (4.3.5, 4.3.6, 8.1.3, 8.2.8, 8.2.9) could not be read through the web tool. The paper proof needs only the end result, not these numbers.
- Any Lean build. The Lean status is what the source reports.
- The other Lean files, and the upstream formalization of projective determinacy that `steel/` uses. The verdict on the paper proof does not depend on them.
- The claims in the same files about second-order arithmetic for fixed d, all lower bounds, and the section on memory width.

## Findings

All are minor. None affects the truth of a step.

1. Place: `replay-windows.md`, section 2, last sentences before "Tests for an elementary or ZFC collapse" ("By Martin–Steel, a sequence of infinitely many Woodins suffices").
   Problem: minor. The theorem is cited without its exact form. The step from infinitely many Woodin cardinals to "n Woodin cardinals and a measurable above them" is not mentioned.
   Repair: state the form used, and add one sentence saying that each Woodin cardinal has measurable cardinals below it above any given smaller ordinal.
2. Place: `replay-windows.md`, section 2, paragraph with display (1) ("Determinacy gives a side and a bit strategy").
   Problem: minor. The text does not say here that the payoff is projective, nor that determinacy for games on integers gives determinacy for bit games. The first is only hinted at near the end of the section. The second is in `numerical-finitization.md`, section 2, and in section 4.
   Repair: one sentence for each.
3. Place: `numerical-finitization.md`, section 2 (the claim "for each standard d") and section 5, item "Upper bound".
   Problem: minor. The displayed claim covers only fixed standard depth, and the file is about Q, not RW. The single sentence with d = k gets two lines in section 5. A reader who uses this file alone must add the passage from Q to RW. That passage is the easy direction in `replay-windows-audit.md`, section 2.1, and `Replay.RW_of_Q` in Lean. I checked both.
   Repair: state the diagonal claim in ZFC as its own claim, and link the passage to RW.
4. Place: `replay-windows.md`, section 2, "Success persists as N increases".
   Problem: minor. Two facts are used without being said: the strategy for length N+1 must extend the one for length N, so that Challenger's plays cut down to legal plays; and the list of saved positions is the same at every length.
   Repair: add both to the sentence.
5. Place: `lean/replay-windows/UPPER.md`, the paragraph "The open target is still ..." and item 3 of "Next proof obligations".
   Problem: minor. The page says that the game argument inside a possibly nonstandard universe has not been formalized. `steel/README.md` reports that it since has been (`ReplaySteel.Internal.Finite.diagonal`), and that projective determinacy is a checked dependency. What remains open in Lean is the formal derivation of the arithmetic sentence. The paper proof does not need it.
   Repair: a dated note at the top of `UPPER.md` that points to `steel/README.md`.

## What the result depends on

- The published theorem of Martin and Steel, taken on trust.
- No other result in this repository. The equivalence of RW and Q is not needed for the direct proof.

## Confidence

About 97 percent that the paper proof is correct, given Martin–Steel. The finite step has two different proofs, by compactness and by an ultrafilter, and I followed both. These would change the verdict: a Challenger move whose set of options is not compact or changes with N, a board for which success at some N is lost at a larger N, or a difference between the rules in words and the rules used in the simulation of step 2.
