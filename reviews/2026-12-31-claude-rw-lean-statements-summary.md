# Summary of two reports: do the Lean theorems about RW say what the prose says?

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-rw-lean-statements-a.md), [report b](2026-12-31-claude-rw-lean-statements-b.md), `principles/rw.md` and the files under `lean/replay-windows/` that they discuss, at commit f7fa3ba3827b. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated) for the Lean files and guides; Claude (claude-opus-5-6) for the principle page
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes for the Lean files and guides; no for the principle page
claim: the theorems `ReplaySteel.RW_of_infinitely_many_Woodins`, `Replay.replay_equiv` and `Replay.Refutation.Hilbert.W.lower`, read with their definitions, say what the principle page and the guides say in words
verdict: holds with repairs named

No error stands. The one reported gap does not stand as a gap. What is left of it is a minor point. Seven minor points stand, all about wording on the [principle page](../principles/rw.md). No Lean statement needs a change.

The verdict is about what the statements say. Nobody here ran Lean. That the proofs are accepted is reported by the source.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 0 | 0 | 5 |
| b | Claude (claude-opus-5-6) | holds with repairs named | 0 | 1 | 5 |

Both readers, and the writer of this summary, are the same model. They worked separately, but they may share blind spots. They do not count as independent readers.

## The one disagreement: what `IsWoodin` means

The upper bound assumes infinitely many sets that satisfy `SetModel.IsWoodin`. This definition lies in an outside package. Report b could not read it, and calls that a gap (b1). Report a read it at the pinned commit through a fetch tool, restates it, and finds no gap.

**My decision: not a gap.** Report b names the direction that matters: a Woodin cardinal in the page's sense must satisfy `IsWoodin`. Otherwise the theorem would be weaker than the words. With the definition as report a restates it, this direction has a short proof.

*The definition, after report a.* δ is inaccessible. For every A ⊆ V_δ there is κ < δ such that for every l < δ there are an ordinal θ < δ of cardinality above κ, a transitive set N and an elementary j from V_θ to N. The first ordinal that j moves is κ. Also l < j(κ), V_l ⊆ N, and j(A ∩ V_κ) ∩ V_l = A ∩ V_l.

*The proof.* Let δ be Woodin in the page's sense.

1. Woodin cardinals are inaccessible. This is standard.
2. Given A, take the κ of the page's definition. It works for all λ, so it does not depend on l.
3. Given l < δ, choose λ with κ < λ < δ and l ≤ λ. Take the page's embedding j from V to M for this λ.
4. Put θ = κ⁺, the next cardinal. It is below δ. Put N = j(V_θ). Then N is transitive, and j restricted to V_θ is elementary into N.
5. V_l ⊆ V_λ ⊆ M, and l ≤ λ < j(κ) < j(θ). So V_l ⊆ N.
6. j(A ∩ V_κ) is the part of j(A) of rank below j(κ). Since l < j(κ), it agrees with j(A) on V_l, and so with A.

The argument uses only ZFC, so it also covers the version inside a model.

Two limits remain. I did not read the outside file: the proof is about the text that report a gives. The Steel guide describes the definition in the same way, under "What remains for target U", item 2. And the converse direction is only outlined in report a. The upper bound does not need it.

## Points that stand, all minor

The number of each finding in its report is in brackets. Places are in `principles/rw.md`.

1. **Two sentences, one coding: table row "The same lower bound, if a coded form ..."** (a1, b3). "The same" points to the row above it, about PA with RW. Lean proves a PA derivation between two particular closed sentences, `PA.feedback` and `conW`. `feedback_standard` and `conW_standard` link them to RW and to consistency over the ordinary numbers only. The package guide says so under "First unresolved implications". The page does not. Both readers rank this among the wording points, and report a calls it the most serious one. I agree. Repair: "PA derives, from one closed sentence coding RW, one closed sentence coding the consistency of ZFC with a Woodin cardinal in a form with rank segments. Agreement with other codings is checked only over the ordinary numbers."
2. **Three forms of "Woodin cardinal": the two upper-bound rows and the paragraph under the table** (a2, b1, b2). The page warns only about the form in the lower bound. Repair: say that the upper bound uses `SetModel.IsWoodin`, describe it in one sentence, and link the argument above. Say that Lean does not compare the three forms.
3. **What `KW` asserts: the same row as point 1** (a3). `KW` says that the package's own calculus derives the closed sentence `hasModel`. The published theorem of Koellner and Woodin is not stated in that form. [ONE-WOODIN.md](../lean/replay-windows/ONE-WOODIN.md#what-the-black-box-supplies) says this. Repair: one sentence on the page. This is the same missing step as the gap in the [summary on the paper proof](2026-12-31-claude-rw-lower-one-woodin-summary.md).
4. **The class of arithmetic statements: rows on `replay_reflection` and `feedback_transfer`** (a4). The part after "for all, there exists" must be an `ArForm`. I checked the definition in [Bounded.lean](../lean/replay-windows/Replay/Bounded.lean): equations and inequalities, "not", "and", and existence below a bound. Repair: add "where the rest of the statement has only bounded quantifiers".
5. **"Woodin sequence": row on `ReplaySteel.Internal.Finite.diagonal`** (a5, b5). The term is not explained. By [Sequence.lean](../lean/replay-windows/steel/ReplaySteel/Sequence.lean) it is one set of the model: a strictly increasing function on the model's own ω whose values satisfy `IsWoodin`. Also, this row uses a second definition of the game, `ReplaySteel.Internal.Finite.RW`. I searched the package and found no theorem that compares it with `Replay.RW`. Both readers matched the two by reading. Repair: one sentence for each fact.
6. **A missing "reported by the source": "An equivalent description", first bullet** (b4). `AGENTS.md`, rule 33, asks for these words wherever a page repeats such a status. The sentence that covers the table comes later. Repair: add the words.
7. **The count 8k+2: "Simulation cost"** (b6). In [Simulation.lean](../lean/replay-windows/Replay/Simulation.lean), `fixed_equiv` uses the larger of d and 8k+2 rounds. For d = k this is 8k+2. Repair: add "when d = k", or give the maximum.

## Points judged mistaken

Only the label "gap" in b1, for the reason above. Its request to quote or describe the definition stands as part of point 2.

## What I checked again

This is not a third full reading. I read these files against the words.

- **`Game.lean`, all definitions.** They agree with the quoted rules: what each side sees, the saved positions, the side of a row, older rows only, the first cut, N > k and d = k. Lean chooses the new designation before the cut. Challenger does not move in between, so this is harmless, as both readers say.
- **`ReplaySteel.lean`.** The infinite set of `IsWoodin` elements is the only hypothesis. The conclusion is `Replay.RW` itself.
- **`WLower.lean`.** `KW` is a visible argument of `lower`. The conclusion is a derivation in PA.
- **`WWoodin.lean`.** One κ serves every strength and every height, as the guide says. A finite κ is impossible: j would fix it, and the strength α lies above κ and inside j(κ).
- **`RelayLower.lean` and `RelaySentence.lean`.** The budget is also the number of word moves, and k > 0 and N > k are there.

## Not checked by anyone here

- Any build, and the proof terms.
- The outside packages, beyond the definitions that report a saw through a fetch tool.
- All the helper formulas behind `PA.feedback` at numbers that are not ordinary. Report a names them. Both readers rely on `feedback_standard`, which speaks about the ordinary numbers.
- Whether the published theorem of Koellner and Woodin yields `KW`.
- The converse comparison of the rank-segment sentence with the usual definition, in `ONE-WOODIN.md`. It is a sketch on paper.

## Status

No status changed. [README.md](README.md) allows "checked by a second reader" only after the verdict "holds as written". Neither report gives it. The theorems stay **Lean-checked, reported by the source**, and `W.lower` stays conditional on `KW`.

The repairs are asked for in the [ledger](../ledger/2026-12-31-claude-review-rw-lean-statements.md) and named in the [review notes](../principles/rw.md#review-notes) of the page. I did not make them, so the text that was read is still the text on the page.
