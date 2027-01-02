# Lean formalizations: what is checked, and what is not

Written by Claude (claude-opus-5-6) on 2026-12-31 from the Lean packages in this folder, their guides, and survey notes on the project's private working repository. Not peer reviewed.

Updated by Codex (GPT-6) on 2027-01-02 from the Lean sources at `98842fc4` and their build records. Not peer reviewed.

Lean is a proof assistant. Its kernel checks the formal steps of a proof. The three packages here cover **Full-Domain Triples (F)**, **Replay Windows (RW)**, **Greedy Words (GW)**, the **fourth-mark variant of A Family of Arrows**, **Expression Colors (FC)**, **Deletion (D)** and **Unique Normal Forms (UNF)**. OpenAI Codex wrote the proofs under the direction of Tsvi Benson-Tilsen. The additions of January 2027 use GPT-6. The earlier sources do not specify the model.

Start with [the finite reductions](#finite-reductions) and [the earlier results](#four-results-and-their-limits). Each large-cardinal implication needs its stated assumptions. A finite reduction can leave the step from a large cardinal open.

| package | folder | about | Lean files | lines |
|---|---|---|---|---|
| `cardinals` | [cardinals/](cardinals/README.md) | F, Greedy Words, fourth-mark Arrows, Expression Colors and Deletion to UNF | 1,176 | 130,138 |
| `replay` | [replay-windows/](replay-windows/README.md) | RW, Replay Windows | 255 | 35,241 |
| `replaySteel` | [replay-windows/steel/](replay-windows/steel/README.md) | RW from infinitely many Woodin cardinals | 74 | 8,079 |

## Build state

These three lines are the reference for the build state. Change them when a later build changes the result.

CI: `cardinals`: Build at 98842fc4 passed on 2027-01-02, including the focused checks for the new modules. No separate kernel replay in this run.

CI: `replay`: Build at 98842fc4 passed on 2027-01-02. No separate kernel replay in this run.

CI: `replaySteel`: Build at 98842fc4 passed on 2027-01-02, including axiom reports and kernel replay.

The [three jobs at 98842fc4](https://github.com/tsvibt/large-cardinals/actions/runs/53288790227) built the packages with their pinned dependencies. The Steel job also ran kernel replay. No human has reviewed the Lean statements. See the [build record](CI.md) for earlier runs and limits.

## Finite reductions

The following results are **Lean-checked** at `98842fc4` over ordinary natural numbers. Neither a derivation in PA nor an independent comparison of these new Lean statements with the prose is claimed.

### Expression Colors

[`fc_iff_f`](cardinals/Cardinals/ExpressionColors/Reduction.lean) proves that [Expression Colors](../principles/fc.md) for all mark counts is equivalent to Full-Domain Triples for all mark counts. A single palette and marked colors must work through every finite stage. The coloring at each stage can change. A table gives a global coloring with as many marks. For a table with k marks, k ≥ 3, [`bounded_reduction`](cardinals/Cardinals/ExpressionColors/Forward.lean) needs k+1 marks and gives a size bound. Four marks also suffice for the smaller targets. The proof uses a quotient by agreement in every one-hole context. [`finite_cutoff`](cardinals/EXPRESSION-COLORS.md) supplies an existential cutoff for a fixed palette size and enumeration.

### Deletion and Unique Normal Forms

[`D_to_UNF` and `D_to_strong`](cardinals/Cardinals/Deletion/Reduction.lean) derive [Unique Normal Forms](../principles/unf.md) from [Deletion](../principles/deletion.md). For any positive n, a surviving index after 2n−1 rounds gives a system with exactly n roots. Each round starts from the same preceding set of survivors for all the requests. The minimum N allowing two rounds is [exactly ten](cardinals/Cardinals/Deletion/Sharp.lean) by `Family.twoRounds_iff`. [`infinite_to_UNF`](cardinals/DELETION.md) starts with a family on all natural numbers obeying the deletion law and the first-round supply condition at each positive index. Obtaining such a family from a large cardinal and deriving the supercompact reflection bound remain separate problems in Lean.

## Four results and their limits

The named results are **Lean-checked** at `98842fc4`. These are summaries of the hypotheses in the Lean files. They have no second-reader report. The map retains the original large-cardinal landmarks.

### Greedy Words

For every positive number of intervals, [`numbered_iff`](cardinals/Cardinals/GreedyWords/Number.lean) proves that whenever a finite witness exists, one exists on a numbered alphabet within [an explicit size bound](cardinals/GREEDY-WORDS.md#restriction-and-the-bound). The proof keeps the first earlier word responsible for each rejection. No large-cardinal assumption enters the bound.

[`SequenceEmbeddings.numbered`](cardinals/Cardinals/GreedyWords/Size.lean) also constructs such a witness from a well-ordered alphabet with the required intervals, size estimates and embeddings preserving predicates on finite sequences. [`gw_of_vopenka` and `numbered_of_vopenka`](cardinals/Cardinals/GreedyWords/Vopenka.lean) now supply both conclusions from an increasing sequence of m Vopěnka cardinals for m positive intervals. At each cardinal the [family hypothesis](cardinals/Cardinals/GreedyWords/Families.lean) requires inaccessibility and an elementary embedding between two distinct members of any family of that size of distinct structures in a common countable language on sets of lower rank. `Vopenka.extendibility` derives the needed direction of the [rank characterization](cardinals/GW-CARDINALS.md). This is an implication in Lean. A formal derivation inside ZFC with those axioms and the reverse consistency bound remain open.

### Fourth-mark Arrows

In [the fourth-mark problem](../results/woodin/partial-swaps/singular.md#1-the-finite-problem), advancing arrows in distinct rows have to agree on a parity test at their fourth marks. In a full family of conflicting diagrams the [adaptive search](cardinals/Cardinals/FourthMark/Search.lean) needs at most k² individual queries. [`A4_of_header_games`](cardinals/Cardinals/FourthMark/HeaderGame.lean) deduces the principle from determinacy of the specified games on finite prefix tests. A player wins according to the earliest successful four-mark header. The [formalization](cardinals/FOURTH-MARK.md) includes the common cut and simultaneous projection. [`A4_of_ambiguous_determinacy`](cardinals/Cardinals/FourthMark/DifferenceGame.lean) reduces the principle to determinacy of all alternating bit games whose payoff and complement both lie at [level ω³ · k + 1 of the coanalytic difference hierarchy](cardinals/FOURTH-DIFFERENCE.md), for each k ≥ 4. At a single such k, `uniform_height_of_ambiguous` needs only that level and gives one passing-height bound across all rich families in all sufficiently large dimensions. Deriving determinacy from the measurable hypotheses and proving the reflection equivalence remain open in Lean.

### Full-Domain Triples

[`StageUnion.f_implies_reflection`](cardinals/Cardinals/Triples/StageBounds.lean) is one derivation in PA from F of arithmetic reflection for [ZFC with all finite diagonal stages](cardinals/STAGE-BOUNDS.md). Proofs in the theory can use any finite selection of stage axioms. The derivation works with internal proof codes, using the project's partial truth predicate. Strict increase in consistency strength remains open.

The separate [direct translation](cardinals/UNIFORM-MATRIX.md) proves [`matrix_imp_qf`](cardinals/Cardinals/Triples/UniformOmegaComparison.lean) for internally quantifier-free matrices with one free argument, including nonstandard codes, for the given presented theory extending Zermelo. [`UniformWidth.forward`](cardinals/Cardinals/Triples/UniformWidthForward.lean) now proves the [forward comparison](cardinals/UNIFORM-WIDTH.md) in PA for prenex existential sentences with bounded matrices. It converts provability in the given set theory of the direct translation into provability there of the fixed assertion applied to the code. It needs the specified axiom presentation and inclusion of Zermelo set theory. No soundness assumption enters. The proof handles nonstandard codes by allowing the number of variable slots to grow under binders. The reverse comparison and conversion to prenex form are separate.

### Replay Windows

[`internal_feedback`](replay-windows/steel/ReplaySteel/OmegaSentence.lean) covers the [internal arithmetic](replay-windows/steel/OMEGA-PA.md) of a small ZFC model with a Woodin sequence. [`woodin` and `feedback_of_replay`](replay-windows/steel/ReplaySteel/WoodinTransfer.lean) give the needed direction of the Woodin comparison and satisfaction of `PA.feedback` in any nonempty small model of Replay’s `W.omegaAxioms`, on its own naturals. Neither external well-foundedness nor standard naturals are assumed.

[`ReplaySteel.Interpret.derivation`](replay-windows/steel/ReplaySteel/Derivation.lean) proves that a [finite derivation](replay-windows/steel/DERIVATION.md) of the translated arithmetic sentence exists in Replay’s calculus for ZFC with one increasing sequence of Woodin cardinals indexed by its own ω. It uses the rank-segment definition. The proof passes through completeness and needs no model-existence hypothesis. `proof_tape` proves that there is a sequence of lines passing the Boolean tests and ending at the specified code. It does not print that sequence.

### Additions at 80e9d4c

**Lean-checked** at `80e9d4c`. The following audit counts and focused replay details come from the original builds.

- [Second diagonal for F](cardinals/MAHLO.md#second-diagonal). In [ConstructSecond](cardinals/Cardinals/Triples/ConstructSecond.lean), `second_model_of_triples` and `second_satisfiable_of_triples` start from F alone. In [SecondInternal](cardinals/Cardinals/Triples/SecondInternal.lean), `f_implies_secondReflection` is one PA derivation for the new theory using the same partial truth convention. The external result `second_reflection_of_triples` follows via `secondReflection_iff`. Revision `92ea665` passed the full audit of 16,676 declarations and replay of 89 focused modules according to the [source](cardinals/MAHLO.md#second-diagonal-checks).
- [Numerical feedback for RW](replay-windows/steel/README.md#numerical-feedback-on-the-models-omega). In a small ZFC model, [Ledger](replay-windows/steel/ReplaySteel/Ledger.lean) gives `board_numbers` from a board win at positive k below n and `book_horizons` from a Woodin sequence. [SavedNumber](replay-windows/steel/ReplaySteel/SavedNumber.lean) gives `saved_step` for a winning nonterminal tail with the required tables, state and side agreement. The later proof below covers saved histories. Revision `60a98f1` passed 156 axiom reports and replay of 40 modules according to the source.

The Lean files and pins in that import match the reported revisions byte for byte, allowing for the previously renamed audit.

### Earlier source reports

- `cardinals`: full build with warnings as errors, examples, and an axiom audit of 16,579 declarations passed. The script `check.sh` did not run to its end, because the download of Mathlib's compiled files failed. Its remaining steps were run by hand. The kernel re-checked 82 of the 989 library modules in the final state. The other modules are reported as re-checked at earlier stages, not all together.
- `replay`: build, examples, 874 axiom reports, and a kernel re-check of all 253 library modules passed.
- `replaySteel`: 86 axiom reports and a kernel re-check of all 21 library modules passed.

## The two principles in brief

The original packages cover F and RW. The later reductions have [their own section](#finite-reductions) and the other two principles have [summaries](#four-results-and-their-limits).

**F** asks, for every n, for a finite table with one operation. The operation is left distributive: x(yz) = (xy)(xz). It must have n marked elements in increasing order, and for every three marks some row must visit them in turn. When a fourth, higher mark is given, such a row must also keep every label below the third mark under the fourth. The exact rules are in [cardinals/TRIPLES.md](cardinals/TRIPLES.md#the-finite-question), and the Lean definition is `Table.IsF` in [Basic.lean](cardinals/Cardinals/Triples/Basic.lean). **Q** in this package is a stronger version, with exponent four in place of three.

**RW** is about a finite game between Challenger and Keeper on strings of bits. It says that for every budget k ≥ 1 there is a horizon n > k at which Keeper wins on every board. The rules are in [the finite question](../results/rw/replay-windows/README.md#the-finite-question), and the Lean definition is in [Game.lean](replay-windows/Replay/Game.lean). **Q** in this package is a different statement from the Q above: new tables are registered in each round instead of fed back.

For the other two statements see [Greedy Words](../principles/gw.md#finite-statement) and [fourth-mark Arrows](../results/woodin/partial-swaps/singular.md#1-the-finite-problem). Their focused checks are `bash check-greedy-words.sh` and `bash check-fourth-mark.sh` from `lean/cardinals`. Both accept `--replay`.

## Words used in the tables

- **PA** is Peano arithmetic. **IΣ₁** is a weak part of PA. **Z** is Zermelo set theory, **ZF** adds Replacement, **ZFC** adds Choice.
- **Σ₁ reflection for T**: whenever T proves that some number passes a mechanical test, such a number exists. In set theories the numbers are the elements of ω. In the theorems of `cardinals` inside PA, Lean uses a close variant: T proves "partial truth holds of the code x", and then partial truth holds of x. Lean proves that the two forms agree over the ordinary numbers. That they agree inside PA for all codes at once is [checked by a second reader on paper for prenex sentences](../reviews/fc-to-f-in-pa/summary.md) and remains unformalized ([REFLECTION.md](cardinals/REFLECTION.md#the-choice-of-proof-predicate), [review](../reviews/2026-12-31-claude-f-lean-statements-summary.md)).
- "PA proves that F implies X" is a formal derivation in PA. "F implies X" without PA is a theorem of Lean's own logic, which is stronger than PA.
- **Conditional**: the theorem takes an unproved statement as a hypothesis. The "assumes" column names it.
- **Mahlo**, **measurable**, **Woodin** and **2-huge** are large cardinal notions, in increasing order of strength. Each package uses its own formal version.

## Package `cardinals` (principle F)

### Versions

| what | pinned to | file |
|---|---|---|
| Lean | v4.37.1 | [lean-toolchain](cardinals/lean-toolchain) |
| Mathlib | v4.37.1, commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` | [lakefile.toml](cardinals/lakefile.toml), [lake-manifest.json](cardinals/lake-manifest.json) |
| Foundation (github.com/FormalizedFormalLogic/Foundation) | commit `b06643305a1cda8dd449c35a9fc52301b16970ca` | the same two files |
| 13 inherited packages | one commit each | `lake-manifest.json` |

### How to build

**Do not use plain `lake build`.** It is reported to run out of memory in Foundation. The script [reflection-lake.sh](cardinals/reflection-lake.sh) makes a private copy of the pinned Foundation, changes two proof lines in it and no statement, and then calls Lake.

```bash
cd lean/cardinals
bash check.sh
```

[check.sh](cardinals/check.sh) fetches Mathlib's compiled files, builds with warnings as errors, and runs the examples and the axiom audit. It needs Git, curl and network access. On x86-64 Linux without Lean it downloads Lean 4.37.1 and verifies its digest. Elsewhere, install the version in `lean-toolchain` first. Set `LEAN_NUM_THREADS` to limit memory use.

To build only, once the dependencies are there:

```bash
bash reflection-lake.sh build Cardinals
```

To let the kernel re-check one group of modules, run a focused script after `check.sh`, for example:

```bash
bash check-mahlo.sh --replay
```

The [package guide](cardinals/README.md#run-it) lists the other focused scripts. `bash check.sh --replay` re-checks everything in one process and may need much memory.

### Main theorems

Status of every row: Lean-checked at `98842fc4` ([build record](#build-state)). Names are inside the namespace `Cardinals.Triples` unless the note under the table says otherwise. F is a hypothesis wherever the statement says "F implies".

| file | theorem | in plain words | assumes |
|---|---|---|---|
| [Standard.lean](cardinals/Cardinals/Triples/Standard.lean) | `F_iff`, `Q_iff` | The arithmetic sentences F and Q are true exactly when the finite tables exist for every n. | nothing |
| [Statements.lean](cardinals/Cardinals/Triples/Statements.lean) | `q_implies_f_isigma1` | IΣ₁ proves that Q implies F. | nothing |
| [TwoHuge.lean](cardinals/Cardinals/Triples/TwoHuge.lean) | `twoHuge_proves_Q`, `twoHuge_proves_F` | ZFC plus one measure of 2-huge type proves Q and F. | nothing; the measure is an axiom of the theory |
| [TwoHuge.lean](cardinals/Cardinals/Triples/TwoHuge.lean) | `zfc_H2_implies_F` | ZFC proves that such a measure implies F. | nothing |
| [TwoHuge.lean](cardinals/Cardinals/Triples/TwoHuge.lean) | `finite_tables_of_twoHuge` | The finite tables really exist for every n. | a ZFC model with standard natural numbers and such a measure |
| [OneColumn.lean](cardinals/Cardinals/Triples/OneColumn.lean) | `OneColumn.f_implies_c` | PA proves that F implies the simpler one-column principle C. | nothing |
| [SepProof.lean](cardinals/Cardinals/Triples/SepProof.lean) | `f_implies_con_z` | PA proves that F implies the consistency of Z. | nothing |
| [InnerConsistency.lean](cardinals/Cardinals/Triples/InnerConsistency.lean) | `f_implies_con_zf` | PA proves that F implies the consistency of ZF. | nothing |
| [WireLower.lean](cardinals/Cardinals/Triples/WireLower.lean) | `f_implies_z_reflection` | PA proves that F implies Σ₁ reflection for Z. | nothing |
| [InnerLower.lean](cardinals/Cardinals/Triples/InnerLower.lean) | `f_implies_zf_reflection` | PA proves that F implies Σ₁ reflection for ZF. | nothing |
| [InnerPair.lean](cardinals/Cardinals/Triples/InnerPair.lean) | `elementary_pair_of_triples` | One ZF model embeds elementarily and properly in another, and the image is a set there. | F |
| [HigherScheme.lean](cardinals/Cardinals/Triples/HigherScheme.lean) | `f_implies_higher_fragment` | For each fixed finite list of axioms from a scheme about iterated power sets, PA proves that F implies Σ₁ reflection for ZF with that list. | nothing |
| [HigherScheme.lean](cardinals/Cardinals/Triples/HigherScheme.lean) | `higher_scheme_of_triples` | The same for the whole scheme, outside PA. | F |
| [ConstructZFC.lean](cardinals/Cardinals/Triples/ConstructZFC.lean) | `Construct.inner_zfc` | Every ZF model has a definable transitive inner class that satisfies ZFC. | a ZF model |
| [ConstructLower.lean](cardinals/Cardinals/Triples/ConstructLower.lean) | `zfc_reflection_of_triples`, `mahlo_reflection_of_triples` | Σ₁ reflection for ZFC, and for ZFC with arbitrarily large Mahlo cardinals. | F |
| [ConstructStrong.lean](cardinals/Cardinals/Triples/ConstructStrong.lean) | `diagonal_reflection_of_triples`, `diagonal_model_of_triples` | Σ₁ reflection for ZFC with an unbounded diagonal Mahlo iteration, and a model of that theory. | F |
| [ConstructFinite.lean](cardinals/Cardinals/Triples/ConstructFinite.lean) | `f_implies_finite_diagonal_test` | A version in PA for each fixed finite part of that theory. | nothing |
| [ConstructEnumeration.lean](cardinals/Cardinals/Triples/ConstructEnumeration.lean) | `f_implies_diagonalReflection` | A single theorem of PA: F implies Σ₁ reflection for the whole diagonal Mahlo theory, covering nonstandard proof codes. | nothing |
| [ConstructInternal.lean](cardinals/Cardinals/Triples/ConstructInternal.lean) | `diagonalReflection_iff` | Over the ordinary numbers, that reflection sentence means what it should. | nothing |
| [Peano.lean](cardinals/Cardinals/Peano.lean) | `Cardinals.Omega.transfer` | Every theorem of PA becomes a theorem of ZFC about ω. | nothing |
| [Inaccessible.lean](cardinals/Cardinals/Inaccessible.lean) | `Cardinals.RankMap.consequences` | The critical point is strongly inaccessible and measurable, and passes every stage of an iterated ineffability test. | an elementary self-embedding of a rank segment |

The full name of `f_implies_con_z` has the longer prefix `Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Matrix`. The diagonal Mahlo iteration is defined in [MAHLO.md](cardinals/MAHLO.md#what-the-diagonal-assertion-says). The models obtained may have nonstandard numbers and ill-founded ordinals.

### Not proved

- **F itself**: open. No Lean theorem says whether ZFC proves F. But if ZFC is consistent it does not: PA proves that F implies the consistency of ZF, so ZFC would prove its own consistency. See the remark on `f_implies_con_zf` on [the page for F](../principles/f.md#known-problems-refutations-retractions).
- **The gap.** The upper bound is near 2-huge and the lower bound near Mahlo. No lower bound near huge cardinals is proved: open. No strict separation in consistency strength is claimed either.
- **F implies reflection for iterated ineffability**: open, the main target. Lean has the implication only from an unproved hypothesis, `Rise.Interprets` in [RiseReflection.lean](cardinals/Cardinals/Triples/RiseReflection.lean). Earlier forms of that hypothesis are also unproved: `ReadsSeeds`, `BuildsComparisons`, `InterpretsSelection`, `InterpretsNames`, `InterpretsTrials`, `InterpretsBounded`.
- **Two unproved hypotheses that are no longer needed**: `Rise.Builds` in [FreeLower.lean](cardinals/Cardinals/Triples/FreeLower.lean) and `ImageSupply` in [ReplLower.lean](cardinals/Cardinals/Triples/ReplLower.lean). They belong to other routes to Z and ZF.
- **C implies reflection for ZF**: a draft on paper, in [ONE-PAIR.md](cardinals/ONE-PAIR.md). Not in Lean.

These hypotheses are definitions of statements, not axioms. A theorem that needs one takes it as an argument. Two others are now proved: `LocalTreeComparison` by `local_tree_comparison` in `TwoHuge.lean`, and `EnumerationClosure` by `enumerationClosure` in `ConstructEnumeration.lean`. Some guides in the package describe earlier stages and still call proved results open. [HANDOFF.md](cardinals/HANDOFF.md) gives the latest state.

## Package `replay` (principle RW)

### Versions

| what | pinned to | file |
|---|---|---|
| Lean | v4.37.1 | [lean-toolchain](replay-windows/lean-toolchain) |
| Mathlib | v4.37.1, commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` | [lakefile.toml](replay-windows/lakefile.toml), [lake-manifest.json](replay-windows/lake-manifest.json) |
| 8 inherited packages | one commit each | `lake-manifest.json` |

### How to build

This package needs no wrapper. Install Lean 4.37.1 and Python 3 first: the script does not fetch them.

```bash
cd lean/replay-windows
lake exe cache get Mathlib.Order.Filter.Ultrafilter.Basic Mathlib.Data.Fintype.BigOperators Mathlib.Algebra.Order.Ring.Defs Mathlib.Data.Nat.Pairing Mathlib.Order.WellFounded
bash check.sh --replay
```

The second line downloads only the compiled Mathlib files that are needed. [check.sh](replay-windows/check.sh) builds with warnings as errors, runs the examples and compares every axiom report with the allowed list. With `--replay` the kernel re-checks all modules. To build only: `lake build Replay`.

### Main theorems

Status of every row: Lean-checked at `98842fc4` ([build record](#build-state)). A conditional row is checked only as an implication from its hypothesis. In the table, `W.` stands for `Replay.Refutation.Hilbert.W.` and `PA.` for `Replay.Host.PA.`. The other names are inside `Replay`.

"The calculus" is the package's two-sorted theory of numbers and sets of numbers. It has comprehension, induction and determinacy of bit games. [The package guide](replay-windows/README.md#the-deductive-system) defines it.

| file | theorem | in plain words | assumes |
|---|---|---|---|
| [Simulation.lean](replay-windows/Replay/Simulation.lean) | `replay_equiv` | RW and the registration form Q are equivalent over the ordinary numbers. | nothing |
| [Upper.lean](replay-windows/Replay/Upper.lean) | `RW_of_PD`, `Q_of_PD` | RW and Q hold. | projective determinacy: in every infinite game of a wide definable class, one player has a winning strategy |
| [Clock.lean](replay-windows/Replay/Clock.lean) | `q_growth` | Winning horizons for the registration game are at least as large as a tower of exponentials. | a winning horizon, k ≥ 2 |
| [Reflection.lean](replay-windows/Replay/Reflection.lean) | `replay_consistent` | The calculus is consistent. | RW |
| [Reflection.lean](replay-windows/Replay/Reflection.lean) | `replay_reflection` | Every "for all a there is b" statement of arithmetic that the calculus proves is true. | RW |
| [Domination.lean](replay-windows/Replay/Domination.lean) | `least_dominates` | The least winning horizon eventually exceeds every function that the calculus proves total. | RW |
| [RelayLower.lean](replay-windows/Replay/RelayLower.lean) | `PA.feedback_transfer` | One closed arithmetic sentence is true exactly when RW holds. From it PA derives every such "for all, there is" theorem of the calculus. | nothing |
| [RelayLower.lean](replay-windows/Replay/RelayLower.lean) | `PA.feedbackOften_lower` | The same derivations need Keeper to win only for arbitrarily large budgets, not for all. | nothing |
| [WLower.lean](replay-windows/Replay/WLower.lean) | `W.lower` | **Conditional.** PA derives: the RW sentence implies the consistency of ZFC plus one Woodin cardinal, in a form using rank segments. | `W.KW` |
| [WSemantic.lean](replay-windows/Replay/WSemantic.lean) | `W.one_woodin` | **Conditional.** The same conclusion, and RW gives a countable model of that theory. | `W.KWmodels` |
| [WCountermodel.lean](replay-windows/Replay/WCountermodel.lean) | `W.model_of_RW` | **Conditional.** RW gives a countable model of that theory. | that the calculus has the existence of a coded model as a consequence |
| [MeasuredUpper.lean](replay-windows/Replay/MeasuredUpper.lean) | `W.one_woodin_first_pair` | The RW statement holds at the fixed depths 1 and 2. | a full, well-founded model of ZFC plus one Woodin cardinal |
| [WBoundedUpper.lean](replay-windows/Replay/WBoundedUpper.lean) | `W.omega_bounded_upper` | **Conditional.** RW and Q hold, by an argument with towers of measures. | `W.BoundedDiagrams`, and a full, well-founded model with infinitely many Woodin cardinals |

**The one-Woodin lower bound is conditional.** `W.KW` and `W.KWmodels` are two forms of a theorem of Koellner and Woodin about coded models. This package assumes it and does not prove it. An axiom report does not show this, because the theorem enters as a hypothesis.

### Not proved

- **RW itself**: open. Whether ZFC proves RW is also open here. If ZFC is consistent and the hypothesis `W.KW` holds, `W.lower` rules it out for the arithmetic sentence.
- **RW strictly weaker than the Laver table principle**: not in Lean. A paper proof is checked by a second reader, under [stated assumptions](../principles/rw.md#status-and-bounds).
- **The Koellner and Woodin input** `W.KW` / `W.KWmodels`: assumed, not proved in Lean.
- **The tower route at all depths**: `W.BoundedDiagrams` and the related hypothesis `W.TrackFlip` are unproved. The missing part is a theory of iteration trees. See [ITERATION.md](replay-windows/ITERATION.md).
- **Full equivalence of the Woodin definitions** remains open. See the [one-way transfer](#replay-windows).
- **RW and Q equivalent inside PA**: not derived in Lean. `replay_equiv` is a theorem about the ordinary numbers. A [paper proof](../results/rw/replay-windows/replay-windows-audit.md) inside PA is checked by a second reader ([report](../reviews/2026-12-31-claude-rw-below-laver-periods-summary.md)).

## Package `replaySteel` (RW from infinitely many Woodin cardinals)

### Versions

| what | pinned to | file |
|---|---|---|
| Lean | **v4.37.0-rc1**, not the version of the other two | [lean-toolchain](replay-windows/steel/lean-toolchain) |
| DerivedModel (github.com/vltanh/lean4-steel2009) | commit `ccfb972cc40da8130a08e8a6a4b03bd5ccec3346` | [lakefile.toml](replay-windows/steel/lakefile.toml), [lake-manifest.json](replay-windows/steel/lake-manifest.json) |
| SetModel (github.com/vltanh/lean4-set-model), inherited | commit `97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296` | `lake-manifest.json` |
| Mathlib, inherited | v4.37.0-rc1, commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` | `lake-manifest.json` |
| 8 further inherited packages | one commit each | `lake-manifest.json` |

DerivedModel and SetModel are work by others. The package guide names The-Anh Vu-Le as maintainer of the formalization of Steel's derived model theorem. That formalization supplies projective determinacy from Woodin cardinals. Its code is downloaded at build time and is not copied here.

### How to build

Install Lean 4.37.0-rc1 and Python 3 first.

```bash
cd lean/replay-windows/steel
bash prepare.sh
lake exe cache get
bash check.sh
```

- **Use the script, not plain `lake build`.** The root file does not import [Arithmetic.lean](replay-windows/steel/ReplaySteel/Arithmetic.lean), so a plain build skips it. [check.sh](replay-windows/steel/check.sh) builds it separately, and always runs the kernel re-check.
- **Keep `steel/` inside `replay-windows/`.** It compiles the parent's `Replay` files itself, under its own Lean version.
- The full Mathlib download is large. The [package guide](replay-windows/steel/README.md#reproduction) gives a smaller one.

### Main theorems

Status of every row: Lean-checked at `98842fc4` ([build record](#build-state)). Names are inside `ReplaySteel`.

| file | theorem | in plain words | assumes |
|---|---|---|---|
| [ReplaySteel.lean](replay-windows/steel/ReplaySteel.lean) | `RW_of_infinitely_many_Woodins`, `Q_of_infinitely_many_Woodins` | RW and Q hold. | infinitely many Woodin cardinals in Mathlib's universe of sets |
| [Arithmetic.lean](replay-windows/steel/ReplaySteel/Arithmetic.lean) | `feedback_of_infinitely_many_Woodins` | The arithmetic sentence coding RW is true in the ordinary numbers. | the same |
| [Derivation.lean](replay-windows/steel/ReplaySteel/Derivation.lean) | `Interpret.derivation`, `Interpret.textbook`, `Interpret.proof_tape` | A derivation exists in each presentation and a proof tape passes the line tests. | none beyond the axioms of the theory inside the proof predicate |
| [Boards.lean](replay-windows/steel/ReplaySteel/Boards.lean) | `Internal.Finite.board_horizons`, `Internal.Finite.diagonal` | Inside the model, winning horizons exist for all of the model's own numbers and boards, including nonstandard ones. | a ZFC model with an increasing sequence of Woodin cardinals indexed by its ω |

### Not proved

- **The converse Woodin comparison** is open. The [rank witnesses](replay-windows/steel/WOODIN-TRANSFER.md) suffice in the direction needed above.

## `sorry` and axioms

`sorry` is Lean's placeholder for a missing proof. An `axiom` declaration adds an unproved assumption to the logic. I searched every imported `.lean` file with grep and looked at each hit. I then counted again after removing comments and quoted text.

| package | `sorry` | `axiom` declarations | the word "axiom" in comments or messages |
|---|---|---|---|
| `cardinals` | **0** | **0** | 104 uses in 60 files |
| `replay` | **0** | **0** | 33 uses in 25 files |
| `replaySteel` | **0** | **0** | 1 use in 1 file |

- In `cardinals`, 70 of the 104 uses are in messages printed by the 35 audit files. The other 34 are in comments.
- Three comment lines begin with the word "axiom", so a simple search may list them: [AssignmentSchemes.lean](cardinals/Cardinals/Triples/AssignmentSchemes.lean) line 9, [RefFinite.lean](replay-windows/Replay/RefFinite.lean) line 74 and [RefSetTheory.lean](replay-windows/Replay/RefSetTheory.lean) line 10.
- `admit` is another placeholder in Lean. In `cardinals` it occurs in code only as the name of project theorems. It also occurs as an English word in comments.
- `native_decide`, `unsafe`, `implemented_by` and `extern`, which can bypass the kernel or hide code from it, do not occur. `opaque` occurs only as an English word in comments.
- The audit files list the axioms behind the theorems. They allow only Lean's three usual ones: `propext`, `Classical.choice` and `Quot.sound`. Their results are reported by the sources. The earlier audits ran and passed in the [build of 2027-01-01](CI.md#the-build-of-1-january-2027); what they printed was not read for this page.

These counts concern this repository's files, not the downloaded dependencies. They also cannot show a hypothesis such as `W.KW`. For that, read the "assumes" columns.

## Doubts to keep in mind

- **Do the definitions say what the words say?** Lean checks proofs, not meanings. For each of F and RW, two AI readers (Claude models, not independent of each other) compared main theorems and their definitions with the words. They read no proofs and ran no build.
  - [F](../reviews/2026-12-31-claude-f-lean-statements-summary.md): `twoHuge_proves_F`, `zfc_H2_implies_F`, `f_implies_zf_reflection` and `f_implies_diagonalReflection`, with the definitions of F, of the measure of 2-huge type and of the diagonal Mahlo theory. Combined verdict: holds with repairs named. No error. The later paper comparison of the two forms of Σ₁ reflection is recorded [on the F page](../principles/f.md#review-notes).
  - [RW](../reviews/2026-12-31-claude-rw-lean-statements-summary.md): `RW_of_infinitely_many_Woodins`, `replay_equiv` and `W.lower`, with the game and the Woodin definitions. Combined verdict: holds with repairs named. The [seven wording repairs](../principles/rw.md#corrections-by-the-second-reader) include this caution. The later transfer proves one direction between the two Lean definitions. Their equivalence and the comparison to class embeddings are still open in Lean.
  - The other theorems on this page have not been compared by a second reader here. The definitions inside outside libraries were mostly taken on trust.
- The plain-words columns were written from the theorem statements and the guides. The proofs were not read for this page.

## Where the files came from

See the [Cardinals](cardinals/PROVENANCE.md) and [Steel](replay-windows/steel/PROVENANCE.md) tables for the 2 January sources and the changes to module names. The additions at `80e9d4c` come from revision `b259a59b2348` of the project’s private working repository. The original `cardinals` package was imported from the branch `cardinals/lean-f-closure-20261230-results`, commit `d4b5b5c90974`, of the project's private working repository. The other two came from `cardinals/lean-rw-binary-20261230-results`, commit `c8560b2b198d`. The contents of every `.lean` file are identical to the source. One file was renamed: `steel/FeedbackAudit.lean` is now [ArithmeticAudit.lean](replay-windows/steel/ArithmeticAudit.lean), and `steel/check.sh` was adapted to that name. Some guides and scripts were edited at import, as their headers say. Each folder has a `PROVENANCE.md`.
