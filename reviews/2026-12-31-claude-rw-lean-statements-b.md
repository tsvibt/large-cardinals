# Report: Do the Lean theorems about RW say what the prose says?

Written by Claude (claude-opus-5-6) on 2026-12-31 from `principles/rw.md` and `lean/replay-windows/` at commit `281dfd22b6dc`. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: Lean files and guides by OpenAI Codex (GPT model, version not stated); `principles/rw.md` by Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work and did not read the other report on this claim
other vendor: yes for the Lean files and guides; no for the principle page, which the same model wrote
claim: The Lean theorems state (1) infinitely many Woodin cardinals in Mathlib's universe of sets imply RW, (2) RW is equivalent to the registration game Q, (3) if a coded theorem of Koellner and Woodin (KW) is assumed, PA derives Con(ZFC + one Woodin cardinal) from RW.
verdict: holds with repairs named

The verdict concerns what the statements say. That Lean accepts the proofs is **as reported** by the sources. Lean was not run here. The verdict does not cover the outside definition `IsWoodin`, which I could not read (finding 1).

## The claim as I understood it

1. `ReplaySteel.RW_of_infinitely_many_Woodins`: if the collection of elements of `ZFM.{u}` satisfying `IsWoodin` is infinite, then `Replay.RW`. Here `Replay.RW` is a statement about ordinary natural numbers.
2. `Replay.replay_equiv : RW ↔ Q`, and `Replay.fixed_equiv` for each fixed number of word moves. Both are theorems of Lean's logic about ordinary numbers, not derivations in PA.
3. `Replay.Refutation.Hilbert.W.lower (kw : KW) : PA.Derivable (.imp PA.feedback conW)`. `KW` is a hypothesis: the package's two-sorted theory derives one fixed sentence, "there is a coded model of these axioms". The conclusion is a derivation in PA from one closed arithmetic sentence `PA.feedback` to one closed arithmetic sentence `conW`.

## Checked

**RW and its rules** (`Replay/Game.lean`, against "The finite statement").

| rule in words | in Lean | agrees |
|---|---|---|
| output bit t depends on input bits 1 to t of every track | `Board`: entry j (from 0) takes words of length j+1 | yes |
| order x1, y1, x2, y2, ... | `obs`: A sees j opponent bits, B sees j+1 | yes |
| a strategy for bit moves, permanent for the occurrence | `Policy`, stored inside a `Ticket`. It reads only the opponent's bits; its own earlier bits are determined by them | yes |
| d whole-word moves, A first, Keeper on the designated side | `register` starts with `turn = true`; `Tail` has "exists" when `turn = side`, otherwise "for all" | yes |
| resume before any word move, on replays as well | `Tail` saves the current job before each move; `Play` lets Challenger take any saved job | yes |
| live if the start's side was A | `Row.side` is the side of the job just played | yes |
| the output becomes a new start with its own designation | `Feedback`: a new `p`, independent of the row's side | yes |
| inspect only rows born earlier, in (old cut, new cut] | `Check R a b` uses the old `R`; positions a to b-1 counted from 0 are a+1 to b counted from 1 | yes |
| first cut k, seed never scored, N > k, k ≥ 1, d = k | `RWin`, `RW` | yes |

Lean chooses the new designation before the new cut. No Challenger move lies between them, so the order does not matter. Lean also asks for a designation after the last round. Keeper can always supply one, so this is harmless. "Keeper has a strategy" is written as backward induction, which is the same thing for a finite game.

**Q** (`Win`, `Q`): a table chosen after the history, an immediate designation, play on old or new registrations or a saved job, the same scoring, no feedback. It matches the quoted rules. The quantifiers over k and N are those of RW.

**Projective determinacy** (`Replay/Projection.lean`). `PD` speaks of bit games with A first. Its class starts from cylinder sets with arbitrary parameters, closed under complement and countable union, and then adds complements and projections along a whole bit sequence. This is the boldface projective class on pairs of bit sequences, in a normal form. I checked that lists of varying length do not let in anything larger: a projection adds exactly one track, so at each stage only one length matters. `Replay.RW_of_PD` says what the page says.

**Model version of the upper bound** (`steel/ReplaySteel/Boards.lean`, with the definitions in `Finite`, `Columns`, `Policy`, `Windows`, `Minimax`). `BoardWin` quantifies over all sets of the model as boards. Side 0 is A, and A moves at even word positions. "Keeper wins" means that the position lies in no internal set of losing positions closed under the rules. This is the right internal form of backward induction when k may be nonstandard. The cut, window and seed conventions agree with `Game.lean`.

**The lower bound.**

- `Derivable` (`PASound.lean`) is a tableau calculus with its own rules. Its stated soundness and completeness theorems (`PA.Derivable.sound`, `PA.complete`) tie it to truth in models of the usual successor, addition, multiplication and order axioms with full induction in the pure language. So for closed pure sentences it means "PA proves".
- `PA.feedback_standard` says that `PA.feedback` is true in the ordinary numbers exactly when `RW` holds. `W.conW_standard` says the same for `conW` and "there is no refutation from the textbook calculus plus the axioms".
- The set axioms in `RefZermelo.lean` and `RefSeparation.lean` are Extensionality, Empty Set, Pairing, Union, Power Set, Infinity, Foundation, Choice for disjoint families, Separation and Collection with parameters. I read each formula. This is an axiomatization of ZFC.
- The Woodin sentence (`WWoodin.lean`, `WRank.lean`, `WEmbed.lean`) says what the guide displays. For each A there is one κ, chosen before the strength α and before the height θ. The set embedding fixes every ordinal below κ, has α ∈ j(κ), so its first moved ordinal is κ, and agrees with A on V_α. The elementarity test is sound and, in real ZFC, complete for set embeddings.
- The usual definition gives this sentence: restrict the class embedding to V_θ. The converse is the guide's paper sketch. I did not check it in detail.
- `Theory` (`Reflection.lean`, `Schemata.lean`, `Determinacy.lean`) has comprehension, induction and determinacy for every formula with parameters. The strategy coding has A reading strictly earlier bits and B also the current one. The tracks are given to the payoff in the order A, B on both sides.
- `KW` is a visible argument of `W.lower`. The page, the guide and `lean/README.md` all say so.

**Small cases by hand.**

- The prose example with k=3, N=6, d=1 wins under the Lean rules with cuts 4, 5, 6: starts beginning with 0 give live rows of ones, starts beginning with 1 give quiet rows of zeros.
- On the board that outputs a single 1 at position 5, with k=3 and N=6, the cuts must be 4, 5, 6. The first row is then inspected once with a 1 and once without, so Keeper loses. Lean's `Tests.obstruction` in `Examples.lean` claims the same.
- At k=N the first cut cannot be made, so Keeper loses. This agrees with the condition N > k.

**Cited theorem looked up.** [Koellner and Woodin, *Large Cardinals from Determinacy*](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf), Theorem 7.10, page 186. It assumes second-order arithmetic with boldface Δ¹₂ determinacy, and gives for each real x a model of ZFC with a Woodin cardinal that contains x. The guide reports it correctly. The next proof there remarks that choice is not part of this arithmetic, and the package's theory has no choice scheme either. The package's theory assumes determinacy for all formulas, which is more than the theorem needs. The step from this theorem to the exact sentence `hasModel` is not in the literature in that form. It is the content of the hypothesis, as the guide says.

## Not checked

- Any proof term, and any build. I relied on the stated equivalences (`win_iff`, `feedback_standard`, `conW_standard`, `PA.complete`) as reported.
- `IsWoodin`, `IsZFC`, `ZFM`, `omega`, `IsLimWoodin` and the other names from the packages SetModel and DerivedModel. They are not in the repository, and I did not fetch them.
- The numerical encoding of positions (`UniformTail`, `UniformFormula`, `ArithmeticAtoms`, `ArithmeticBase`) was not decoded line by line. `RelayVariable.lean` and `RelayFormula.lean` were read.
- The paper comparison of rank embeddings with class embeddings, beyond its easy direction.
- `WInternal`, `WCollection` and the tower files. `W.KWmodels`, the second form of the input, was read only as a statement.

## Findings

Errors: 0. Gaps: 1. Minor: 5.

1. **Gap.** Place: `principles/rw.md`, "Status and bounds", rows 2 and 4 of the table, with the entry "Woodin cardinal" under "Words used"; `steel/ReplaySteel.lean`, `RW_of_infinitely_many_Woodins`; `steel/ReplaySteel/Sequence.lean`, `WoodinSequence`.
   Problem: the hypothesis rests on `SetModel.IsWoodin`, which is outside the repository. The page defines "Woodin cardinal" by embeddings of the whole universe. By the Steel guide's own account ("What remains for target U", item 2) the formal definition is another one: it assumes inaccessibility, uses embeddings whose domain lies below δ, and compares only the image of the part of A below the critical rank. So the repository does not justify reading the row with the page's definition. The direction that matters is "usual Woodin implies `IsWoodin`". If that failed, the theorem would be weaker than the prose. Taking the guide's description at face value, this direction looks right on paper. A Woodin cardinal is inaccessible. If j witnesses strength λ for A, then j(A ∩ V_κ) = j(A) ∩ V_{j(κ)}, and j(κ) > λ, so j(A ∩ V_κ) agrees with A below λ; one then restricts j to a rank below δ. But a description is not the definition.
   Repair: quote the definitions of `IsWoodin`, `IsZFC` and `ZFM` from the pinned commit, with their license respected, and add a short proof that the usual definition implies `IsWoodin`.

2. **Minor.** Place: `principles/rw.md`, the paragraph below the table, "Lean also does not prove that its form of the Woodin sentence ...".
   Problem: it warns only about the rank-segment sentence of the lower bound. Three definitions are in play: the page's, the rank-segment one, and the upstream one. A reader will take the upper-bound rows to use the page's. `lean/README.md`, under "Not proved", does say that the definitions are not proved to agree.
   Repair: extend the sentence to the upper-bound rows.

3. **Minor.** Place: `principles/rw.md`, row "The same lower bound, if a coded form ...".
   Problem: "the same" hides two choices of coding. The PA premise is `PA.feedback`, which says that a numerical certificate exists for each board. The page describes RW by a primitive recursive backward induction. Lean proves the two equal over the ordinary numbers only, not inside PA. The conclusion is consistency for one proof coding (Gödel's remainder coding) and for the rank-segment sentence. The guide `ONE-WOODIN.md` says this about the conclusion. The package `README.md`, "First unresolved implications", says it about the premise. The page says neither.
   Repair: write "PA derives, from one closed sentence coding RW, one closed sentence coding the consistency of ZFC with a rank-segment Woodin cardinal. Agreement with other codings is checked only over the ordinary numbers."

4. **Minor.** Place: `principles/rw.md`, "An equivalent description", first bullet.
   Problem: it says "Lean-checked" without "reported by the source". The caveat comes only two sections later.
   Repair: add the words there.

5. **Minor.** Place: `principles/rw.md`, table row 4, "a Woodin sequence".
   Problem: the term is not explained. In Lean it is a single set of the model, a strictly increasing function on the model's own ω with Woodin values. In a model with nonstandard numbers this is more than having infinitely many Woodin cardinals seen from outside.
   Repair: one sentence with this definition.

6. **Minor.** Place: `principles/rw.md`, "Simulation cost", "The Lean proof uses 8k+2 rounds in all".
   Problem: `fixed_equiv` uses a budget of max(d, 8k+2). The figure is right when d ≤ 8k+2, so on the diagonal, but not for every fixed d.
   Repair: add "on the diagonal".

## What the result depends on

- The Lean packages `replay` and `replaySteel`: Lean-checked as reported by the sources, not yet built in this repository.
- The outside packages SetModel and DerivedModel, at the commits pinned in `steel/lake-manifest.json`. They supply determinacy from Woodin cardinals and the definitions in finding 1.
- For (3), the hypothesis `KW`, which is not proved in Lean. Its source is the published theorem named above.
- The comparison of rank-segment embeddings with the usual definition in `ONE-WOODIN.md`: a draft on paper.

## Confidence

About 95% that the statements about RW, Q, PD and the PA implication say what the prose says, apart from the wording points above. About 90% that the upper-bound hypothesis is also faithful; this is lower only because its definition was not read. Reading `IsWoodin` at the pinned commit would settle that and could raise the verdict. A failed build, or a mismatch in that definition, would lower it.
