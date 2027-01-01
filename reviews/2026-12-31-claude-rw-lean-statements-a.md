# Report: Do the Lean theorems about RW say what the prose says?

Written by Claude (claude-opus-5-6) on 2026-12-31 from `principles/rw.md` and the Lean statements under `lean/replay-windows/` at commit 281dfd22b6dc. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not named) wrote the Lean files and guides; Claude (claude-opus-5-6) wrote the principle page
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work
other vendor: yes for the Lean files and guides; no for the principle page, which the same model wrote
claim: the theorems `ReplaySteel.RW_of_infinitely_many_Woodins`, `Replay.replay_equiv` and `Replay.Refutation.Hilbert.W.lower`, read with their definitions, say what the principle page and the guides say in words
verdict: holds with repairs named

Errors: 0. Gaps: 0. Minor points: 5. All repairs are to wording. No Lean statement needs to change.

## The claim as I understand it

1. **Upper bound.** If infinitely many elements of Mathlib's type of sets satisfy `IsWoodin`, then for every ordinary k ≥ 1 there is an ordinary n > k such that Keeper wins the k-round game with k whole-word moves on every causal board of length n.
2. **Equivalence.** Over the ordinary numbers, that statement holds exactly when the same holds for the registration game Q, where Challenger supplies a new table each round and outputs are not fed back.
3. **Conditional lower bound.** Assume `KW`: the package's own two-sorted calculus proves a fixed sentence, "there is a coded model of ZFC with a Woodin cardinal". Then PA derives an implication between two fixed closed arithmetic sentences. The first is `PA.feedback`, which codes RW. The second is `conW`, which says that no number codes a refutation of ZFC plus the package's Woodin sentence.

Lean was not rebuilt here. That these theorems have accepted proofs is as reported by the sources. This report is about what they state.

## Checked

**The game (`Replay/Game.lean`), clause by clause against the quoted rules.**

| rule in words | Lean | agrees |
|---|---|---|
| equal input prefixes give equal output prefixes | `Board`: output bit j (from 0) is a function of the first j+1 bits of every input | yes |
| bits in the order x1, y1, x2, y2, ... | `obs`: A sees j opponent bits before its bit j, B sees j+1 | yes |
| Keeper fixes a side and a strategy for each start | `∃ p : Policy n`, stored in the book as a `register` ticket | yes |
| Challenger picks any start and any compatible bit play | `Play`: for every ticket in the book and every opponent word | yes |
| A moves first on whole words, then they alternate | `register` sets `turn := true`; `next` flips it; Keeper moves exactly when `turn = side` | yes |
| resume before any whole-word move, also one reached on a replay | `Tail` saves the current job before each move; `Play` lets Challenger take any saved job | yes |
| the row is live if the side was A, quiet if B | `Job.row` keeps the old side; the new designation is separate | yes |
| the output becomes a new start | `register (sectionAt F r.word) p` is added to the book | yes |
| a new cut with t(j-1) < t(j) ≤ N, older rows only | `Check R a b` uses `R` before the new row is added; the window is `a ≤ j < b` from 0, which is the half-open window of the text | yes |
| first start 0^N, first cut k, k rounds | `RWin d k n` starts `Feedback F k k` from `zero n` with no row | yes |
| for all k ≥ 1 there is N > k, for all boards, with d = k | `RW` and `RWin k k n` | yes |

The last round also asks for a designation that is never used. A policy always exists, so this changes nothing. For d = 0 nothing can be resumed, in both versions.

**Registration.** `Win` puts `∀ P` before `∃ p` in each round, after the history. The new table is playable at once, and no output enters the book. This is the game Q of the page. `replay_equiv` is `RW ↔ Q` with no hypothesis. `fixed_equiv` is the version for each d.

**Projective determinacy (`Replay/Projection.lean`).** `Projective` is built from Borel sets of pairs of bit sequences with finitely many further sequences, closed under complement and projection. Parameters are allowed. `Determines` says that exactly the named side wins, with the same bit timing as above. `PD` is the usual statement for bit games. `RW_of_PD` has `PD` as its only hypothesis.

**Upper bound (`steel/ReplaySteel.lean`).** The only hypothesis is the infinite set of `IsWoodin` elements. The conclusion is literally `Replay.RW` from the parent package. The outside definitions are not in this repository. I looked them up at the commit pinned in `steel/lake-manifest.json`:

- `ZFM` is a wrapper around `ZFSet`, with its membership relation. So "Mathlib's universe of sets" is right.
- `IsWoodin δ` says: δ is inaccessible, and for every A ⊆ V_δ there is κ < δ such that for every l < δ there are θ < δ of cardinality above κ, a transitive N and an elementary j from V_θ to N. The critical point of j is κ, l < j(κ), V_l ⊆ N, and j(A ∩ V_κ) ∩ V_l = A ∩ V_l.

This agrees with the usual notion by a standard argument that I checked only in outline. An embedding of the universe restricts to V_θ, and j(A) and j(A ∩ V_κ) agree below j(κ). In the other direction the extender derived from j, taken at a slightly larger l, gives an embedding of the universe. Woodin cardinals are inaccessible, so that clause adds nothing. The quantifier order (one κ for all l) is the right one.

**Internal version (`Boards.lean`, `Sequence.lean`, and the definitions in `Finite.lean`, `Policy.lean`, `Columns.lean`, `Windows.lean`).** `WoodinSequence f` is a strictly increasing function on the model's own ω with Woodin values. Words are subsets of n, and side 0 is A. `Wins` means "in no coded closed set of losing positions". The stated recursion equations `win_step`, `tail_zero` and `tail_step` give the same moves as `Game.lean`, with the same windows. `RW V` ranges over all of the model's numbers k ≠ 0 and all its boards, as the page says.

**Lower bound (`WLower.lean` and the definitions below it).**

- `W.lower : KW → PA.Derivable (.imp PA.feedback conW)`. `KW` is a visible hypothesis. I found no `axiom` declaration and no `sorry` in the package.
- `PA.Derivable` uses the basic laws of arithmetic, logical rules and the induction rule for formulas in zero, successor, addition, multiplication, order and equality only. This is PA.
- `PA.feedback` translates `∀ K > 0 ∃ N > K, win K K N`. I followed `win`, `valid`, `step`, `tail`, `check` and `finish` in `RelayVariable.lean`. The board is quantified first. The first section is read at zero, the first cut is K, the old side gives the polarity, and the new output selects the next section. `feedback_standard` states that this sentence is true in the ordinary numbers exactly when `RW` holds.
- `conW_standard` states that `conW` is true exactly when no finite proof of falsity exists from `theory`. That is a textbook first-order calculus with equality, the eight fixed axioms, and Separation and Collection for all formulas with parameters, plus the Woodin sentence. `models_iff` states what the models of these axioms are. This is ZFC.
- `Woodin` in `WWoodin.lean` is as `ONE-WOODIN.md` describes: κ is chosen before the strength α and the height θ > δ, the witness has domain V_θ, and j(κ) > α. A finite κ is excluded, because it would be fixed by j. `Elementary` asks for a set of matched predicates closed under the logical operations, which forces preservation of every formula.
- `hasModel_standard` states that the coded-model sentence, read in the ordinary numbers, says that some relation on ℕ satisfies these axioms and has a Woodin cardinal.

**Other rows of the page.** `replay_consistent`, `replay_reflection` and `feedback_transfer` say what the table says, subject to finding 4.

**Small cases, with my own script.** For words of length 1 and 2, the best result with `Policy` and `reply` equals direct alternation of bits, for both sides (316 payoffs). For 0 to 3 whole-word moves on a one-bit alphabet, `Tail` with saved jobs equals literal play and resumption from saved prefixes (800 random cases). The two window conventions agree for all words of length up to 6.

## Not checked

- No Lean build ran. I read statements and definitions, not proof terms, except where a proof helped to read a definition.
- The outside packages SetModel and DerivedModel: I saw the definitions of `IsWoodin`, `IsElemEmb`, `IsCrit` and `ZFM` as quoted by a fetch tool, not in my own copy of the files. I took `IsInacc`, the satisfaction predicate `Sat`, the individual `IsZFC` axioms and `DerivedModel.PD` on trust. The last one does not occur in the statement of the main upper bound.
- Koellner and Woodin, Theorem 7.10: I tried to open the source and could not read it. Whether the published theorem yields `KW` is not judged here.
- The helper formulas behind `win` (`marked`, `ticket`, `row`, `saved`, `rep`, `add`, `output`, `closed`), and the formulas that define powers, digits and keys in PA. I relied on the names and on `feedback_standard`.
- Of the long guide `lean/replay-windows/README.md` I read selected passages only.
- I did not read the other reports on RW in this folder.

## Findings

1. **Minor.** Place: `principles/rw.md`, table row "The same lower bound, if a coded form ...".
   Problem: "the same" points to the row above, "PA with RW proves Con(ZFC with one Woodin cardinal)". The Lean theorem is about one particular arithmetic sentence for RW, built from coded certificates of play, and one particular coding of proofs. Agreement with RW and with ordinary consistency is stated only over the ordinary numbers (`feedback_standard`, `conW_standard`). PA is not shown to prove that `PA.feedback` is equivalent to the direct formalization of the primitive recursive test. The package guide says this under "Arithmetic encoding", and `ONE-WOODIN.md` says it for the proof coding. The page does not. This matters because equivalence over the ordinary numbers does not carry over to PA. The sentence chosen does follow the rules, so it is a fair formalization.
   Repair: say "PA derives the implication from the arithmetic sentence `PA.feedback`, which codes RW, to `conW`. Their agreement with other codings is proved over the ordinary numbers, not inside PA."
2. **Minor.** Place: `principles/rw.md`, the upper-bound row and the paragraph after the table.
   Problem: three forms of "Woodin cardinal" are in play. They are the one in "Words used", the outside `IsWoodin` of the upper bound, and the rank-segment sentence of the lower bound. The page warns only about the last one. `lean/README.md` and the Steel guide warn about both Lean forms.
   Repair: add that the upper bound uses `SetModel.IsWoodin` from an outside package, describe it in one sentence, and say that no Lean proof compares it with the other two.
3. **Minor.** Place: the same row, and "a coded form of the Koellner–Woodin theorem".
   Problem: `KW` is not a transcription of the published theorem. It says that the package's calculus, which has comprehension, induction and determinacy for every formula with set parameters, proves the closed sentence `hasModel`. A reader could take it for a theorem already in print. `ONE-WOODIN.md` does say that the application to this calculus and this coding is external.
   Repair: on the page, say what `KW` asserts, and that its derivation from the published theorem has not been written out in Lean.
4. **Minor.** Place: the rows on `replay_reflection` and `feedback_transfer`.
   Problem: "the 'for all, there exists' statements of arithmetic" leaves out that the part after the two quantifiers must be a formula with bounded quantifiers (`ArForm`). Without that, the class would be much larger.
   Repair: add "with a bounded matrix, that is, a mechanically checkable condition".
5. **Minor.** Place: the row on `ReplaySteel.Internal.Finite.diagonal`.
   Problem: "Woodin sequence" is not explained. The sequence must be one element of the model, defined on the model's own ω. A model with Woodin cardinals at each standard index need not have one. Also, the internal `RW V` is a second, separate definition of the game. I matched it with `Replay.RW` by reading; I saw no Lean theorem that compares them, not even for a model with the ordinary numbers.
   Repair: add both facts in one sentence.

The single most serious point is finding 1. It limits what "PA derives ... from RW" means, and the principle page is silent on it.

## What the result depends on

- `Replay.RW_of_PD`, `Replay.replay_equiv`, `PA.feedback_standard` and `conW_standard`: Lean-checked, reported by the source, not rebuilt here.
- `DerivedModel.pd_of_isLimWoodin`, in an outside package: used in the proof of the upper bound, not part of its statement, not inspected.
- `KW`: an unproved hypothesis. It has no status as a result in this repository.

## Confidence

About 95% that the Lean statements of RW, Q and the three main theorems mean what this report says. About 90% that `PA.feedback` has no slip that matters at nonstandard numbers, since I did not open every helper formula. These would change the verdict: a build that fails or reports an extra axiom; a difference between the fetched text of `IsWoodin` and the pinned file; or a helper formula in `win` that is right on ordinary numbers only.
