> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/MAHLO.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked at a170965d for the named Lean results. Changes at import: later material added on 2027-01-01 by Codex (GPT-6) from commit b259a59b2348 at the same path, with build notes shortened. Earlier edits included shortening the account of build runs and branches. Not peer reviewed.

# Full-Domain Triples imply arithmetic soundness for a Mahlo iteration

**Second diagonal (Lean-checked).** Added by Codex (GPT-6) on 2027-01-01 from revision `b259a59b2348`. The public build passed at `80e9d4c`. Not peer reviewed.

The only premise of the lower bound is the original finite statement F.
In the namespace `Cardinals.Triples` this is

```lean
∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p
```

[ConstructLower](Cardinals/Triples/ConstructLower.lean) and
[ConstructStrong](Cardinals/Triples/ConstructStrong.lean) give the following results.

| Theorem under F | Conclusion |
| --- | --- |
| `zfc_reflection_of_triples` | Arithmetic Σ₁ soundness of ZFC |
| `mahlo_reflection_of_triples` | The same for ZFC with arbitrarily large Mahlo cardinals |
| `diagonal_reflection_of_triples` | The same for ZFC with the diagonal assertion below |
| `mahlo_satisfiable_of_triples` and `diagonal_satisfiable_of_triples` | First-order satisfiability for the respective theories |
| `diagonal_model_of_triples` | A ZFC model with the diagonal assertion expanded into its quantifiers |

Here arithmetic Σ₁ soundness of T means that for every arithmetic Σ₁
sentence σ, if T proves the project's ω-translation of σ then σ holds in
the standard natural numbers. The models in the satisfiability statements
may be externally ill-founded. The soundness proof includes a separate
argument about arithmetic, since satisfiability alone would be insufficient.

The [uniform PA theorem](#the-exact-pa-boundary) in
[ConstructEnumeration](Cardinals/Triples/ConstructEnumeration.lean)
also derives the single sentence `diagonalReflection` from F within PA.

## The union of the stages

Updated by Codex (GPT-6) on 2027-01-02. The [iteration](STAGE-UNION.md) now extends through all finite stages. A [single proof in PA](STAGE-BOUNDS.md) derives reflection for their union from F. The [separate comparison of truth predicates](UNIFORM-MATRIX.md) remains open for general bounded quantifiers. The earlier account below predates this work. New Lean results are Lean-checked at `a170965d`. Not peer reviewed.

## Second diagonal

Status: Lean-checked at a170965d. The finite hypothesis is unchanged. The first iteration D is defined [below](#what-the-diagonal-assertion-says).

Write E(x,a) for `Construct.SecondThrough x a`. For ordinal arguments
[unfold_secondThrough](Cardinals/Triples/SecondThrough.lean) proves

> E(x,a) iff D(x,x) and for every b in a and every club C in x
> there is y in C with b in y and E(y,b).

Thus E(x,0) is D(x,x). Even at a limit the earlier tests demand a hit
above the index. `Construct.secondAssertion` requires arbitrarily large
κ with E(κ,κ), unboundedly many y below κ with E(y,y), and such y
above every bound on every club in κ. `Construct.strong_of_second`
recovers the old assertion by projecting the base at every witness.
This proves implication. Strict consistency strength remains open.

* [SecondTower](Cardinals/Triples/SecondTower.lean) defines supports for
  a binary formula evaluated on its diagonal and a unary club filter.
  `Iteration.unfold_through` uses Separation on a rectangle.
  `Iteration.reflect_iteration` uses internal Foundation on failing
  indices. `TwinRegions.second_height`, `unbounded_second` and
  `club_second` specialize to the old certified iteration.
* [SecondTransfer](Cardinals/Triples/SecondTransfer.lean) pulls supports
  back from Q to W, invoking the first diagonal transfer at each pair.
  [SecondReflection.consequence](Cardinals/Triples/SecondReflection.lean)
  uses elementarity to make the heights unbounded for any uniform step.
* [InnerClub.secondThrough](Cardinals/Triples/SecondInner.lean) separates
  the failing indices in W using relativized satisfaction and uses
  `InnerClub.strongDiagonal` for the base. The inner class reconstructs
  its own supports. Its club filter is the tautology x = x.
  Neither transfer assumes external well-foundedness.
* [ConstructSecond](Cardinals/Triples/ConstructSecond.lean) specializes
  to the existing uniform enumeration. `second_model_of_triples` gives
  the expanded ZFC model and `second_satisfiable_of_triples` gives
  satisfiability of `secondTheory = insert secondAssertion 𝗭𝗙𝗖`.
* [SecondInternal](Cardinals/Triples/SecondInternal.lean) proves
  `f_implies_secondReflection : 𝗣𝗔 ⊢ F 🡒 secondReflection`. In
  `second_internal_model` the original premise for `enumerationClosure`
  and the new `secondPremise` follow separately from the same pair.
  `second_proof_budget` handles the new singleton axiom alongside
  the internal ZFC schemes. This covers nonstandard proof codes.
  `secondReflection_iff` identifies the standard meaning, yielding
  the external arithmetic Σ₁ soundness theorem `second_reflection_of_triples`.

## What the diagonal assertion says

In the target model, write D(κ, α) for
[`Construct.StrongThrough κ α`](Cardinals/Triples/SequenceStrong.lean).
For ordinals κ and α, `unfold_strongThrough` proves the following equivalence.

> D(κ, α) holds exactly when κ is strongly inaccessible and, for every
> β < α and every club C in κ, there is a γ in C above β with D(γ, β).

For example, the zeroth stage is strong inaccessibility. The next stage
requires that every club meet the strongly inaccessible cardinals.
The definition uses a **set of pairs** containing (κ, α). Every pair in
the set must satisfy the inaccessibility test and have all the required
earlier hits in that same set. For the reverse implication of the equivalence,
Separation on κ × α assembles the earlier pairs. This gives a single
first-order formula even when the ordinals are externally ill-founded.

[`Construct.strongAssertion`](Cardinals/Triples/SequenceStrongAssertion.lean)
requires arbitrarily large κ such that

1. D(κ, κ) holds.
2. Unboundedly many γ below κ satisfy D(γ, γ).
3. Every club in κ contains unboundedly many γ satisfying D(γ, γ).

The last clause includes every club of the target ZFC model. In particular,
`StrongSuccess.mahlo` gives [the ordinary Mahlo property used here](Cardinals/Triples/SequenceReflectionMahlo.lean).
The result gives no claim of a strict separation in consistency strength.

## How the proof covers all clubs

The [earlier class order argument](HIGHER-REFLECTION.md) works in a
Zermelo model Q containing two indiscernible domains. The larger represents
a ZF model W and the smaller represents an elementary rank level of W.
The argument can exclude a short cofinal map by taking the least one
in a suitable parameter-free class order. It also applies to clubs that
miss a specified family of points. The difficulty is that restricting
these tests to a definable class could discard the relevant maps and clubs.

The new argument builds a ZFC universe inside W whose **entire domain**
is covered by that order in Q. It needs no identification with Gödel's L.

### 1. Define an order in Q using partial runs

[Runs](Cardinals/Triples/OrdinalRun.lean) are ordinal-indexed graphs.
At each position a fixed formula computes the output from the earlier
graph. Two successful runs agree on their common length by considering
the first possible disagreement. In W, [Replacement](Cardinals/Triples/OrdinalRunTotal.lean)
gives runs of every ordinal length. In Q it suffices to order outputs
of successful runs by first occurrence. Each earlier portion is covered
by a set-sized well-order from one run, as proved in
[SequenceOrder](Cardinals/Triples/SequenceOrder.lean).

A [uniform step](Cardinals/Triples/SequenceReflection.lean) is functional
in Zermelo theory and preserved forward along the relevant inclusions.
This lets us transport successful computations from W to Q. The
[comparison of supports](Cardinals/Triples/SequenceTransferSupport.lean)
uses subset closure for a bounded rectangle. The
[ambient argument](Cardinals/Triples/SequenceReflectionAmbient.lean)
then proves a [single sentence](Cardinals/Triples/SequenceReflection.lean)
in W. Arbitrarily high κ satisfy the diagonal club tests restricted to
enumerated objects. At each such κ the sentence also requires κ to be an uncountable
cardinal and a limit ordinal, with no injection from κ into any X in Vκ and no surjection
from any such X onto κ, with these size tests taken in all of W.

### 2. Enumerate a class with enough closure

[Catalogue](Cardinals/Triples/Catalogue.lean) chooses the lexicographically
first request (a, b, c, d) with a below the current length and b, c, d
below a whose output has yet to appear. The request operates on the prefix
of length a. If none is pending, the next output is the current range,
which is fresh by Foundation. [Exhaustion](Cardinals/Triples/CatalogueClosure.lean)
uses Replacement in W. If a request were permanently skipped, all later
outputs would come from a set of earlier requests, yet the positions of
listed members of any set are bounded and the enumeration never repeats.

The [program](Cardinals/Triples/ConstructProgram.lean) can return ordinals,
prefix graphs, their ranges and the results of
[16 operations](Cardinals/Triples/ConstructUniverse.lean) on earlier outputs.
[Closure](Cardinals/Triples/ConstructClosure.lean) gives every ordinal and
a useful covering fact. For any set B there is a listed history with listed
range containing every listed member of B.

### 3. Verify ZFC inside the class

[Transitivity](Cardinals/Triples/ConstructClass.lean) follows from hereditary
closure of the operations. To form the internal power set of x, cover the
listed members of the ambient power set of x and retain just the subsets.
For [Choice](Cardinals/Triples/ConstructWorldChoice.lean), use the first
index of a suitable element in a covering graph.

[Selection](Cardinals/Triples/ConstructSelection.lean) handles arbitrary
standard formulas with parameters. Track variable values by graphs on a
set of assignments. Atomic tests filter these graphs and differences
implement Boolean operations. For an existential quantifier, first
[bound the least witnesses](Cardinals/Triples/ConstructBound.lean) in a
single listed set, then form a product, select and project. The same
bounding idea yields [Replacement](Cardinals/Triples/ConstructWorldSchemes.lean).
Thus [`Construct.inner_zfc`](Cardinals/Triples/ConstructZFC.lean) works in
any first-order model of ZF.

### 4. Recover the iteration and the arithmetic

Every inner map and every inner club is listed. The exclusions for short
unbounded maps and injections into small power sets yield strong
inaccessibility using Choice inside the class. An ambient supporting
relation for the iteration could still be missing from the class.
[SequenceStrongTransfer](Cardinals/Triples/SequenceStrongTransfer.lean)
relativizes the inner condition and takes the least failing index in the
ambient model. At that index the inner model can assemble its own support
from the earlier successes, contradicting failure.

## The exact PA boundary

Let P be `Construct.premise`, the single sentence in step 1 for the
specific enumeration in step 2. Lean proves

```lean
Construct.pa_reflection : 𝗣𝗔 ⊢ F 🡒 extensionReflection {Construct.premise}
```

This covers all proof codes of ZF + P internal to a model of PA, including
nonstandard ones. The [arithmetic comparison](Cardinals/Triples/ConstructArithmetic.lean)
identifies the inner and ambient interpretations of arithmetic, including
their possibly nonstandard natural numbers. `Construct.Interpreted.transfer`
then uses first-order completeness in Lean to transfer each given arithmetic
derivation from the target theory to ZF + P. This yields the external
soundness theorems above.

### Interpretation on internal codes

[ConstructInternal](Cardinals/Triples/ConstructInternal.lean) defines
`diagonalReflection` using the project's existing syntax and proof tests
for the literal `diagonalTheory = insert Construct.strongAssertion 𝗭𝗙𝗖`.
`diagonalReflection_iff` proves its standard meaning. The checked reduction is

```lean
diagonal_of_enumerationClosure (closure : EnumerationClosure) :
    𝗣𝗔 ⊢ F 🡒 diagonalReflection
```

[ConstructEnumeration](Cardinals/Triples/ConstructEnumeration.lean) proves
the selection hypothesis in Lean and applies that reduction.

```lean
enumerationClosure : EnumerationClosure
f_implies_diagonalReflection : 𝗣𝗔 ⊢ F 🡒 diagonalReflection
```

This is one PA theorem for all internal proofs from the literal diagonal
theory, including nonstandard instances of both schemes. F, PA and the
definition of the target sentence are unchanged. The reduction uses
`Unbounded.complete` for PA as in the earlier ZF argument. It bypasses
`Interpreted.transfer` and the external completeness argument for the
set-theoretic derivation.

The following lemmas are under
`Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.Restriction`.
The construction interprets proof codes by satisfaction in the model
obtained from F. It does not compute a new ZF proof code.

* **Uniformity.** In each model of PA + F with a number above every
  standard numeral, `internal_model` accepts arbitrary internal bounds D
  on proofs, s on reserved inputs and L on formula costs. It chooses N ≥ L,
  one translation table T and a parent interpretation with budget B.
  An extra cost `reserve N T` may be requested before choosing the model.
  Elementarity transfers the fixed premise to the smaller ZF model.
  Its enumerated class satisfies the entire standard diagonal theory.
* **Formulas.** [ConstructGuard](Cardinals/Triples/ConstructGuard.lean)
  proves `truth`. It retains the atomic readings on names, guards both
  quantifiers by the fixed enumeration formula and proves all clauses
  of bounded compositional satisfaction simultaneously. `guard_read`
  handles padding even at nonstandard binder depths. `compiled` specializes
  this to the actual class and proves that its name domain is definable.
* **Arithmetic.** [ConstructNumerals](Cardinals/Triples/ConstructNumerals.lean)
  proves `numeral` by induction in the PA model using transitivity.
  [ConstructReadback](Cardinals/Triples/ConstructReadback.lean) proves
  `readback` through the two inclusions of interpreted arithmetic and the
  existing trial traces. For each n ≤ s whose application fits, satisfaction
  of that application gives partial Σ₁ truth at n in the source. This part
  of `internal_model` is independent of enumeration closure.
* **Schemes and proofs.** [ConstructInstances](Cardinals/Triples/ConstructInstances.lean)
  proves `cut_set` and `image_set` in the parent using its internal schemes.
  A test on the output variable excludes spurious values outside the class.
  [ConstructClosureTest](Cardinals/Triples/ConstructClosureTest.lean)
  proves `schemes`. Cover the ambient image by a listed set using
  `Construct.cover`, then apply unary selection with `imageCode` and the
  original input set in the first free slot. Thus the same unary closure
  suffices for both schemes. [ConstructProof](Cardinals/Triples/ConstructProof.lean)
  proves `proof_budget`, including the cost of reopening universal closures,
  validation of the fixed axioms, Choice and the diagonal assertion, and
  the existing internal proof rules. With `ListedSets`, the single table
  in `internal_model` validates every proof through D.

### Selection on internal assignments

[ConstructStacks](Cardinals/Triples/ConstructStacks.lean) uses two arithmetic
arrays A and p. For i < n, the object named by p[i] is the ordered pair
of A[i] and p[i+1]. A[i+n] names the original parameter I[i] for every
i. Entries of A must be listed. Entries of p need only be ambient names.
The input is p[0]. For a listed set X, require the selection equation
only on valid inputs in X. This leaves malformed stacks unconstrained.

Start with the identity graph on X. PA induction on i up to n takes
successive second projections to track p[i]. The first projection then
tracks A[i] for i < n. At larger addresses use a constant graph for the
listed parameter. A fixed parent formula tests membership of a pair in
a graph. Thus existence of the tracking graph can be expressed on names
in PA, even though the proof of the induction step uses set operations.

[ConstructProject](Cardinals/Triples/ConstructProject.lean) restricts a
selected relation to the product of a witness bound and X before taking
its projection. For each valid input, every pair with a member of the
bound is again valid by transitivity and the stack push lemma.
[ConstructInduction](Cardinals/Triples/ConstructInduction.lean) uses
strong induction on the internal formula code. Both failure of a universal
and success of an existential use the same projection argument. For the
unary case, pair each element of X with a single dummy tail from I and
take the domain of the selected relation. Exactness on ambient names
identifies this set with the parent cut.

#### Bounding witnesses

[ConstructPack](Cardinals/Triples/ConstructPack.lean) builds a history
of n wrappers around the translated body. With m heads already read,
the remaining formula receives the stack tail, the prospective witness,
the m heads in order and the unchanged free block. A wrapper checks a
pair and rearranges its two components by substitution. The innermost
formula ignores the final dummy tail.
[ConstructDecode](Cardinals/Triples/ConstructDecode.lean) uses exchange
of equivalent names for uniqueness of the decoded components.
[ConstructPackedTruth](Cardinals/Triples/ConstructPackedTruth.lean)
uses PA induction on the history to obtain a binary matrix for the stack
and witness. The induction quantifies over arithmetic assignments matching
the prefix and the free block, including at nonstandard lengths.

For a binary parent matrix, [ConstructLeast](Cardinals/Triples/ConstructLeast.lean)
tests whether the value at enumeration index i is a witness for x.
[ConstructCollect](Cardinals/Triples/ConstructCollect.lean) separates the
successful inputs. Given any hit at i, separate the successful indices
in the successor of i. Foundation gives a least hit, unique by ordinal
trichotomy. Parent replacement collects the least indices. Apply the
standard bound lemma to the fixed enumeration relation on this set of
indices. Functionality at each index ensures the listed bound contains
the required witnesses. This argument needs no external well-foundedness.

[ConstructEnumeration](Cardinals/Triples/ConstructEnumeration.lean)
bounds the history codes for all depths through N and translated codes
through T by arithmetic bounded collection. Each intermediate code is at
most its history code. A second bound covers first-index tests on both
the final binary matrix and its denial. Include room for the two standard
stack tests. These costs depend only on N and T, before the parent,
parameters or any witness sets are chosen.

### Fixed finite theories

[ConstructFinite](Cardinals/Triples/ConstructFinite.lean) proves
`f_implies_finite_diagonal_test` unconditionally for each externally
fixed finite U ⊆ diagonalTheory. PA proves F implies the test for all
internal proofs from that U of the applied partial-truth formula. The
proof uses the same interpretation and readback. Finiteness recovers
a standard sentence at each axiom. U need not contain Zermelo theory,
so the theorem makes no assumption of an equivalence with all direct
arithmetic translations over U. It gives a family of PA proofs indexed
by U. The uniform theorem above validates nonstandard scheme matrices
separately by arithmetic induction.

## Checks

With the [pinned setup](README.md#run-it), run

```bash
LEAN_NUM_THREADS=3 bash check.sh
bash check-mahlo.sh --replay
```

### Second diagonal checks

At revision `92ea665` the source reports a successful Lean 4.37.1 build from pinned sources after the binary cache was unavailable. The focused check (`bash check-mahlo.sh --replay`) audited 13,876 declarations and replayed 89 modules. The full build through `reflection-lake.sh`, examples and audit of 16,676 declarations passed. The source reports only `propext`, `Classical.choice` and `Quot.sound` in the new reports. Only the focused modules went through kernel replay.

### Final sources

This subsection covers the earlier first diagonal.

The source reports that the final Lean sources passed on Lean 4.37.1.
`check.sh` itself did not run to the end, because the download of
Mathlib's compiled files failed. The dependencies were compiled from the
pinned sources with the unchanged manifest and wrapper. The following
commands then all passed.

```bash
export LEAN_NUM_THREADS=4
bash check-mahlo.sh --replay
bash reflection-lake.sh --wfail build Cardinals
bash reflection-lake.sh env lean -DwarningAsError=true Examples.lean
bash reflection-lake.sh env lean -DwarningAsError=true Audit.lean
```

The focused build passed 4,434 jobs. MahloAudit checked 13,779 project
declarations and leanchecker replayed all 82 focused modules, including
ConstructEnumeration. The full build passed 4,735 jobs. The examples
passed and Audit checked 16,579 project declarations. Both audits report
only `propext`, `Classical.choice` and `Quot.sound` for `enumerationClosure`
and `f_implies_diagonalReflection`. Independent kernel replay covered the
focused list only.

### Earlier stage

At the stage before the uniform PA theorem the same commands passed.
MahloAudit checked 13,637 project declarations, and the kernel replayed
the 73 focused modules of that stage. The full build completed 4,717 jobs
and [Audit.lean](Audit.lean) checked 16,437 project declarations.
