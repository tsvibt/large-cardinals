> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/HANDOFF.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked at a170965d for the named Lean results. Changes at import: later material added on 2027-01-01 by Codex (GPT-6) from commit b259a59b2348 at the same path, with build notes shortened. Earlier edits included 1 link remapped, 1 link to unpublished material reduced to text, 3 private links removed, 1 source folder path rewritten, remarks on build runs and branches restated or cut. Not peer reviewed.

# F lower bound in Lean · Current state and open steps

**Second diagonal (Lean-checked).** Added by Codex (GPT-6) on 2027-01-01 from revision `b259a59b2348`. The public build passed at `80e9d4c`. Not peer reviewed.

The [package README](README.md) explains the setup and the statements.

[ConstructSecond](Cardinals/Triples/ConstructSecond.lean) gives `second_model_of_triples` and `second_satisfiable_of_triples`. [SecondInternal](Cardinals/Triples/SecondInternal.lean) proves `second_reflection_of_triples` and the single derivation `f_implies_secondReflection : 𝗣𝗔 ⊢ F 🡒 secondReflection`. See [the second diagonal](MAHLO.md#second-diagonal) for dependencies, the exact internal recursion, the comparison with the old bound and checks.

**Uniform PA theorem.** [ConstructEnumeration](Cardinals/Triples/ConstructEnumeration.lean) proves `enumerationClosure : EnumerationClosure` and `f_implies_diagonalReflection : 𝗣𝗔 ⊢ F 🡒 diagonalReflection`. It applies the original [ConstructInternal](Cardinals/Triples/ConstructInternal.lean) reduction. The sentence concerns arbitrary internal proof codes for the literal diagonal theory. [ConstructFinite](Cardinals/Triples/ConstructFinite.lean) separately treats each externally fixed finite subtheory. See [the PA boundary](MAHLO.md#the-exact-pa-boundary).

**External diagonal checkpoint.** [ConstructStrong.lean](Cardinals/Triples/ConstructStrong.lean) proves `diagonal_reflection_of_triples` and `diagonal_model_of_triples`. The [proof guide](MAHLO.md) spells out the unbounded diagonal Mahlo assertion, the model construction and the extent of the PA formalization. [ConstructLower.lean](Cardinals/Triples/ConstructLower.lean) gives `mahlo_reflection_of_triples` for ZFC with arbitrarily large Mahlo cardinals. [ConstructZFC.lean](Cardinals/Triples/ConstructZFC.lean) builds the transitive inner ZFC class without assuming Choice in the ambient model.

**Higher reflection checkpoint.** [HigherScheme.lean](Cardinals/Triples/HigherScheme.lean) proves `higher_scheme_of_triples` for the entire external theory and `f_implies_higher_fragment` in PA for each fixed finite extension of ZF by axioms of that theory. The [proof guide](HIGHER-REFLECTION.md) defines the scheme and separates the two quantifier orders. [HigherModel.lean](Cardinals/Triples/HigherModel.lean) gives one elementary Vκ in a ZF model W realizing all standard higher-order tests. [AmbientLower.lean](Cardinals/Triples/AmbientLower.lean) gives two indiscernible heights in the surrounding Zermelo model Q and a criterion for adding further consequences to the arithmetic bound.

**ZF checkpoint.** [InnerLower.lean](Cardinals/Triples/InnerLower.lean) proves `Cardinals.Triples.f_implies_zf_reflection : 𝗣𝗔 ⊢ F 🡒 zfReflection`. The corollary `zf_reflection_of_triples` derives arithmetic Σ₁ soundness of ZF under the ω interpretation directly from the finite tables. [InnerConsistency.lean](Cardinals/Triples/InnerConsistency.lean) gives a separate bounded soundness proof of consistency. See the [proof guide](ZF-REFLECTION.md) for the precise scope, construction and checks.

**Elementary pair.** [InnerPair.lean](Cardinals/Triples/InnerPair.lean) proves `elementary_pair_of_triples`. The finite statement gives a proper elementary embedding of one ZF model into another with transitive, subset-closed range coded by a set in the target. Use `Bottom.elementary_regions` to retain the underlying selected predicate, both markers and agreement for internally coded semisentences at a nonstandard bound. See [the construction](ZF-REFLECTION.md#a-proper-elementary-pair).

**Set theory.** Start with [the BST quotient](POWER.md). Compile set formulas uniformly before choosing the quotient. [Matrix.separation_in_model](Cardinals/Triples/SepLower.lean) separates all unary matrices within an arbitrary internal bound, with parameters. [Matrix.axioms_in_model](Cardinals/Triples/SepAxioms.lean) covers the exact axiom class including closure. [Matrix.sound_in_model](Cardinals/Triples/SepProof.lean) handles all internal Z proofs up to a given bound. These results are under `Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile`.

**Arithmetic.** [Numerals and trial readings](NUMERALS.md) identifies the least inductive row with the quotient's ω and embeds the whole source as an initial arithmetic segment. One additional raw Separation instance gives [a common binary relation](Cardinals/Triples/WireRelation.lean). [Induction in the quotient](Cardinals/Triples/WireInduction.lean) proves that trial readings preserve the pair codes before we have transfer for addition or multiplication. [The sections](Cardinals/Triples/WireSection.lean) of the ternary query are then definable from the common relation. This supplies the premise of [lower_of_sections](Cardinals/Triples/NumCriterion.lean), including for witnesses outside the initial segment.

F itself is unchanged. The records, trial arrays and selection procedure are tools in the proof. [One fresh pair, §5](ONE-PAIR.md#5-extracting-truth-inside-pa) gives the proposed argument.

## Earlier results used by the construction

| Lean result | What it supplies | Scope |
| --- | --- | --- |
| [`CutTruth.selected_in_model`](Cardinals/Triples/CutTruthModel.lean) and [`equality_in_model`](Cardinals/Triples/CutTruthQuotient.lean) | One definable selection, both signs for every subformula and assignment, and equality on least representatives when a symbol denotes equality | An externally finite numerical formula. The selection can depend on the formula. See [CUT-TRUTH.md](CUT-TRUTH.md) for the adaptation from Hu. |
| [`ledger_in_model`](Cardinals/Triples/RetainInitial.lean) | One coded list of current parameter tuples and record labels with common readings | Internally finite histories in the arithmetic and predecessor language. Lengths and formula depths can be nonstandard. |
| [`extend_in_model`](Cardinals/Triples/RetainModel.lean) and [`read_added`](Cardinals/Triples/RetainRead.lean) | Choose a further formula and qualified tuple after realizing the history. Read the new record on any two earlier outputs. | The compiled signs imply the appropriate answers. This leaves sign completeness open. |
| [`decide_and_extend`](Cardinals/Triples/RetainBind.lean) | Carry an additional test and the old record list through a bound command decision and installation. The rejection or a witness still works at the new column. | A local construction in a trial with sufficient future length. |
| [`open_decision`](Cardinals/Triples/RetainOpen.lean) | One side works for arbitrarily large height and residual length demands. [`result_iff`](Cardinals/Triples/RetainOutcome.lean) identifies that side with existence of a usable witness at installation. | Fix a legal request, reference rules and a family of rank tests first. The trial and any witness can vary with the demands. |

The record theorems above are under `Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder`. Numerical selection is under `Cardinals.Triples.Selection.CutTruth`.

[RETAIN.md](RETAIN.md) describes the earlier single-decision result. The new [block calculation](Cardinals/Triples/NamedRoom.lean) includes the extra edge needed to put arbitrary witness labels in range.

## The union of the stages

Updated by Codex (GPT-6) on 2027-01-02. The [iteration](STAGE-UNION.md) now extends through all finite stages. A [single proof in PA](STAGE-BOUNDS.md) derives reflection for their union from F. The [separate comparison of truth predicates](UNIFORM-MATRIX.md) remains open for general bounded quantifiers. The earlier account below predates this work. New Lean results are Lean-checked at `a170965d`. Not peer reviewed.

## Where to continue

[InnerProof](Cardinals/Triples/InnerProof.lean) closes the internal satisfaction and scheme gap from [the represented relations](REPLACEMENT.md#represented-schemes). [InnerModel](Cardinals/Triples/InnerModel.lean) gives ZF in the smaller region and Z in the ambient quotient. [InnerApplication](Cardinals/Triples/InnerApplication.lean) transfers the arithmetic assertion back to that quotient. The [older Z argument](Z-REFLECTION.md) then supplies readback into the original PA model.

**Internalizing the new bound.** Keep `Construct.pa_reflection` for ZF with `Construct.premise` and `Construct.Interpreted.transfer` for external reflection. The new route uses neither external set-theoretic completeness on the input derivation nor a standardness assumption on it. Start with `internal_model` under `Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.Restriction`. For arbitrary proof and input bounds it constructs the guarded satisfaction predicate and gives arithmetic readback independently of closure. [ConstructProof](Cardinals/Triples/ConstructProof.lean) checks the axiom split and internal derivations given the two semantic schemes. [ConstructClosureTest](Cardinals/Triples/ConstructClosureTest.lean) reduces both schemes to `ListedSets.cuts` by covering the ambient image and selecting from the cover.

**Selection argument.** Start with [ConstructInduction](Cardinals/Triples/ConstructInduction.lean). It selects on valid nested pairs and uses a dummy tail to recover unary cuts. [ConstructPackedTruth](Cardinals/Triples/ConstructPackedTruth.lean) compiles a witness test over these pairs. [ConstructCollect](Cardinals/Triples/ConstructCollect.lean) uses first enumeration indices to bound witnesses. [ConstructEnumeration](Cardinals/Triples/ConstructEnumeration.lean) supplies the budget and combines the two results for both quantifier polarities. The new modules are in both audits through their imports.

**Increasing the bound.** Both transfers for the second diagonal are done. To iterate again, first generalize `AmbientPair.transfer_second` in [SecondTransfer](Cardinals/Triples/SecondTransfer.lean) to any pair of definable base tests whose diagonal truth descends on ordinals along the ambient map. The top of each bounded rectangle then supplies the ordinal hypothesis at every supported pair. The inner analogue should supply ordinality and transfer of the base at every pair in [SecondInner](Cardinals/Triples/SecondInner.lean). External well-foundedness, iterated ineffability and the huge-cardinal target remain open.

**Other approaches.** [Bottom.lower_of_images](Cardinals/Triples/ReplLower.lean) still has the separate `ImageSupply` premise about *all* ambient good names. The alternative [Z and ZF route](Cardinals/Triples/FreeLower.lean) uses `Rise.Builds false` and `Rise.Builds true`, respectively. The [iterated ineffability route](Cardinals/Triples/RiseReflection.lean) uses `Rise.Interprets`. These conditions are outside the new ZF proof and remain unproved.

## Reproduce the checks

See the [second diagonal checks](MAHLO.md#second-diagonal-checks) for the new work.

**Checks of the final sources, as the source reports them.** The Lean 4.37.1 build passed. The focused audit checked 13,779 declarations and kernel replay passed all 82 focused modules. The full build passed 4,735 jobs, the examples passed and the full audit checked 16,579 declarations. `check.sh` itself did not run to the end, because the download of Mathlib's compiled files failed. The dependencies were compiled from source and the remaining steps were run directly. See [the commands](MAHLO.md#checks).

From the repository root, run

```bash
cd lean/cardinals
LEAN_NUM_THREADS=3 bash check.sh
bash check-inner.sh --replay
bash check-higher.sh --replay
bash check-mahlo.sh --replay
bash check-numerals.sh --replay
bash check-wire.sh --replay
bash check-replacement.sh --replay
bash check-selection.sh --replay
bash check-sep.sh --replay
bash check-power.sh --replay
bash check-clauses.sh --replay
bash check-raw.sh --replay
bash check-named.sh --replay
bash check-retain.sh --replay
bash check-cut-truth.sh --replay
```

The first command after changing directory sets up the pinned dependencies, builds the whole project and runs the examples and audit. The other commands replay the Mahlo, higher reflection, Separation, consistency, set-model, bounded satisfaction, selection, name, record and numerical proofs. Keep [the wrapper](reflection-lake.sh) and [the manifest](lake-manifest.json). See [setup](README.md#run-it) for the toolchain and cache.

For the older record proofs, the source reports a separate build run. All 41 modules in the focused check passed kernel replay. The full build and examples passed with warnings treated as errors. The full audit checked 11,638 declarations and allowed only `propext`, `Classical.choice` and `Quot.sound`.
