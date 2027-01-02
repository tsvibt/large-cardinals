# Reflection for the literal union of the diagonal stages

> Provenance: imported 2027-01-02 into the public repository.
> Source: the project's private working repository, branch codex/f-all-bounds-20270102-results, commit 7c8de6452b05, path jobs/2026-12-27-cardinals-lean/STAGE-BOUNDS.md
> Written: 2027-01-02 by OpenAI Codex (GPT-6).
> Status: draft. Verification in the original text is reported by the source.
> Changes at import: provenance header added by Codex (GPT-6). Not peer reviewed.
> Depends on: the package pins and the modules named below.

OpenAI Codex (GPT-6), 2 January 2027. Base revision `afb4546`. Checked Lean
revision `67e729c0fdaa29f50aae3d3bbbc8501925ae8e26`. Names are relative to `Cardinals.Triples`.

## Results in PA

`StageUnion.f_implies_reflection` proves `𝗣𝗔 ⊢ F 🡒 StageUnion.reflection`,
with the existing `StageUnion.presentation`, `axioms_iff` and `code`.
The intermediate theorem `StageUnion.f_implies_all_bounds` has conclusion
`𝗣𝗔 ⊢ F 🡒 (∀¹ StageUnion.belowFormula)`. Applying
`StageUnion.all_bounds_imply_reflection` then uses the existing internal
proof-to-sequent reduction. There is no overspill or cofinality argument.

Both are single derivations without additional hypotheses. F remains
`(Code.presentation false).sentence` from [Statements](Cardinals/Triples/Statements.lean).
The union remains `𝗭𝗙𝗖 ∪ Set.range Construct.stageAssertion`. The
conclusion uses the Π₂ sentence of
[StageUnionCodes](Cardinals/Triples/StageUnionCodes.lean). In particular
the proof predicate accepts an axiom from the additional range at an
arithmetic index. Neither this index nor the proof is required to be
a standard numeral.

The external result in [STAGE-UNION.md](STAGE-UNION.md) starts with

```lean
∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p
```

and gives `ArithmeticReflection stageUnion` in the standard model.
`F_iff` and `StageUnion.reflection_iff` identify those standard meanings.
This external result is not a premise of the PA derivation.

## The set-model argument

A single membership formula `StageSupport.towerDef P T` says that a
set of triples supports (n,k,a). Every (l,x,d) in the relation requires

* the fixed base P(x,x),
* (m,x,x) for every m in l,
* for each b in d and each T-club C at x, a y in C above b with (l,y,b)
  in the relation.

Here n is an ordinal of the set model. The code recursion runs over
a separate model of arithmetic. The proof never needs a map matching
their nonstandard natural numbers.

`StageSupport.assemble` combines supports by Separation inside a product
of three successor ordinals. `reflect_two` pairs parameters for class
selection, then uses the two ordinal parameters separately for the
comparison. `at_height` uses nested definable ordinal inductions on l
and d. For fixed l below the smaller height k, the induction through k
reflects (l,k,b) to (l,y,b) on any certified club. The outer induction
supplies all (m,k,k) for m in l.

`pull` restricts a support to the bounded product and uses fullness on
its power set. `consequence` reflects a fixed assertion with two
parameters. `descend` uses two more definable ordinal inductions in the
outer set model, testing the inner formula by relativization and
assembling a fresh relation inside. `inner_rich` specializes to the
existing constructible class and enumeration.

These are Lean theorems about structures. In
[StageSupportTwins](Cardinals/Triples/StageSupportTwins.lean), the
hypotheses for `at_height` are a nonempty Zermelo model, a
`Twins.ClassOrder`, `TwinRegions A D` and `n ∈ height A`. In
[StageSupportTransfer](Cardinals/Triples/StageSupportTransfer.lean),
`consequence` takes `UniformStep σ` and proves
`AmbientConsequence (StageSupport.assertion σ)`. It uses the elementary
pair of ZF models inside the ambient Zermelo model. In
[StageSupportInner](Cardinals/Triples/StageSupportInner.lean),
`inner_rich W` takes a nonempty ZF model W, the ZFC instance for
`Construct.Inner W` supplied by `Construct.inner_zfc`, and truth in W of
`StageSupport.assertion Construct.enumeration`. Its conclusion
`StageSupport.Rich (Construct.Inner W)` gives, for every internal set
ordinal n and ordinal bound a, a k above a with the supported diagonal
at n, unboundedly many such points in k, and such points above every
bound on every club in k. This uses `strongThroughDef` and `allSets`.
There is no assumption of external well-foundedness.

## From supports to proof soundness

[StageBoundsSyntax](Cardinals/Triples/StageBoundsSyntax.lean) proves
`StageUnion.test_form` and `code_sentence` at all indices of any type-0
PA model. [StageBoundsTruth](Cardinals/Triples/StageBoundsTruth.lean)
packages sufficient conditions for bounded truth as `Valid`.
[StageBoundsRead](Cardinals/Triples/StageBoundsRead.lean) uses these
one-way implications, which suffice even when the code is nonstandard.

`StageUnion.Invariant` quantifies over names in the PA model. It asks
for a name u of an ordinal such that every assignment naming the same
object in slots 0 and 1 and satisfying the fixed diagonal comparison at
u satisfies the literal test at i. `advance` uses the successor of u.
[StageSupport.slice](Cardinals/Triples/StageSupport.lean) cuts out
its horizontal slice by Separation. Every pair in that slice
has the preceding diagonal by the vertical clause. The induction
hypothesis reads this diagonal at arity two and bounded substitution
moves the reading to the seven-slot context of the literal successor.
The root and club clauses survive restriction because both coordinates
decrease. `read_code` uses the same diagonal twice in the success tests
and once at the root.

`budget` bounds a finite internal image including tests, substitutions
and assertions. The two fixed comparison formulas are also budgeted.
`allStages_evaluation` adds that reserve to the ZFC scheme, proof and
readback costs before selecting the table and ambient pair.
`sound_all` uses a separate finite image of the codes so that both
a denied stage and its positive counterpart fit the complement rule.


In [StageBoundsInduction](Cardinals/Triples/StageBoundsInduction.lean),
`internal_stages` works in any type-0 PA model with a presentation W
of a nonempty Zermelo structure α, `Truth N E H Dom` on that presentation,
`Capacity b N`, an arithmetically definable domain and `Rich α`.
It concludes `∀ i < b, ∀ I, H (code i) 0 I`. The predicate used in
`Descent.induction` is `i < b → Invariant Dom H i`. Its definability
uses `Truth.defined` and `test_defined`. `invariant_iff` moves between
names and the semantic invariant at each step. Only the fixed formulas
and their bounded truth values enter the arithmetic predicate.

[StageBounds](Cardinals/Triples/StageBounds.lean) constructs these data
using `ambient_model`, `compiled`, `enumerationClosure`,
`Construct.uniform_enumeration`, `StageSupport.consequence` and
`inner_rich`. The namespace of `allStages_evaluation` is
`Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.Restriction`.
For a type-0 PA model V with `V↓[ℒₒᵣ] ⊧ F` and `Large k`
(∀ i : ℕ, (i : V) ≤ k), this works for arbitrary proof budget D,
input s and stage limit in V. The same evaluation validates the ZFC
axioms below D including internal scheme instances, validates all stages
below the limit, and reads back the application to s.
`StageUnion.sound_all` takes those same model hypotheses and any n in V
to `SoundBelow n`. `Unbounded.complete` removes the large-element condition
by compactness. This use of a large element never requires a proof or
its indices to lie below k. Finally the existing
[StageUnionReduction](Cardinals/Triples/StageUnionReduction.lean)
handles every proof by `to_sequent` and `all_bounds_imply_reflection`.

## Reproduction

Lean 4.37.1, Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`,
Foundation `b06643305a1cda8dd449c35a9fc52301b16970ca`, other pins as in
`lake-manifest.json`. The archive checksum passed in `bash check.sh`.
The Mathlib cache endpoint returned curl 56 (CONNECT 403). I stopped
the cache retries and used the pinned source fallback with the two
existing Foundation proof-only simp edits from `reflection-lake.sh`.
With the pinned binaries on PATH, run in this package

```bash
export LEAN_NUM_THREADS=4
bash reflection-lake.sh --wfail build +Cardinals.Triples.StageUnionReduction
bash check-stage-union.sh --replay
bash check-mahlo.sh --replay
bash reflection-lake.sh --wfail build Cardinals
bash reflection-lake.sh env lean -DwarningAsError=true Examples.lean
bash reflection-lake.sh env lean -DwarningAsError=true Audit.lean
```

## Verification and limits

The fallback build passed 4,470 jobs. After resolving elaboration and
warning errors, the focused build passed 4,482 jobs. The focused audit
checked 14,211 declarations, including the new results. Its examples
typecheck both PA statements. The full build passed 4,789 jobs.
`Examples.lean` and the full audit of 17,027 declarations passed.
The audits allow only `propext`, `Classical.choice` and `Quot.sound`.

The first concurrent run of kernel replay and the full build hit the
worker memory limit (exit 137). The successful reruns used separate
commands with a single replay worker and the same module lists.
`check-stage-union.sh --replay` passed all 14 modules. The Mahlo
build passed 4,488 jobs and its audit checked 14,227 declarations.
`check-mahlo.sh --replay` also passed kernel replay of all 109 listed
modules. Replay covered those lists against their imports. I did not
replay the entire library or its dependencies from an empty environment.

## Next question

The all-bounds implication is proved. A further question is whether
PA proves the converse `StageUnion.reflection 🡒 F`. The support
construction only runs in the forward direction. No equivalence or
strict increase in strength between stages follows here.
