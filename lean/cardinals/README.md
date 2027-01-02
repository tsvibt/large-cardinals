> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/README.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked at a170965d for the earlier proofs. See the update for the latest additions. Changes at import: 2 links remapped, 2 links to unpublished material reduced to text, 1 source folder path rewritten, remarks on build runs and branches restated or cut. Not peer reviewed.

# Lean foundations for the large cardinals project

Updated by Codex (GPT-6) on 2027-01-02 from the Lean sources at `98842fc4` and their build records. Not peer reviewed.

**Finite reductions (Lean-checked at `98842fc4`).** See [Expression Colors](EXPRESSION-COLORS.md) and [Deletion](DELETION.md). The independent checks are `bash check-expression-colors.sh` and `bash check-deletion.sh`. The [forward comparison](UNIFORM-WIDTH.md) uses `bash check-uniform-width.sh`.

**Further results (Lean-checked at `d76841c3`).** [Vopěnka families](GW-CARDINALS.md) supply the embeddings for Greedy Words. [Fourth-mark games](FOURTH-DIFFERENCE.md) have a difference bound for both payoffs. Run `bash check-gw-cardinals.sh` and `bash check-fourth-difference.sh`. Each accepts `--replay`.

**New proofs (Lean-checked at `a170965d`).** For Full-Domain Triples see the [stage union](STAGE-BOUNDS.md) and [direct translation](UNIFORM-MATRIX.md). The two independent developments have their own entry points and focused scripts.

- [Greedy Words](GREEDY-WORDS.md) gives the explicit alphabet bound and a conditional construction. Import `Cardinals.GreedyWords.Size` and `Cardinals.GreedyWords.ListScan`. Run `bash check-greedy-words.sh`.
- [Fourth-mark Arrows](FOURTH-MARK.md) gives the finite search and the reduction to determinacy. Import `Cardinals.FourthMark.HeaderGame`. Run `bash check-fourth-mark.sh`.

Use `import Cardinals` to work with numerical witness problems, proofs in PA and ZFC, arithmetic reflection, rank embeddings and iterated ineffability. Start with [Examples.lean](Examples.lean) for a complete small example, and see the [project criteria](../../method/criteria.md) for what the project looks for.

**Mahlo reflection from F.** [ConstructStrong.lean](Cardinals/Triples/ConstructStrong.lean) proves arithmetic Σ₁ soundness and satisfiability of ZFC with [an unbounded diagonal Mahlo iteration](MAHLO.md) from F. [ConstructLower.lean](Cardinals/Triples/ConstructLower.lean) gives the ordinary Mahlo and ZFC consequences. The proof constructs a transitive inner ZFC class in any ZF model. PA proves reflection under F for ZF with one additional enumeration sentence. The external transfer to the ZFC theories uses completeness. [ConstructEnumeration.lean](Cardinals/Triples/ConstructEnumeration.lean) also proves the single PA theorem `f_implies_diagonalReflection : 𝗣𝗔 ⊢ F 🡒 diagonalReflection` by interpreting internal proofs directly.

**Higher reflection from F.** [HigherScheme.lean](Cardinals/Triples/HigherScheme.lean) proves arithmetic Σ₁ soundness from F for ZF extended by a [scheme of reflection over iterated power sets](HIGHER-REFLECTION.md). For each fixed finite list of added axioms, PA proves that F implies uniform arithmetic Σ₁ reflection for ZF with those axioms. [HigherModel.lean](Cardinals/Triples/HigherModel.lean) constructs a single elementary rank level realizing the higher-order Collection and reflection properties simultaneously for all standard queries.

**ZF reflection from F.** [Uniform Σ₁ reflection for ZF](ZF-REFLECTION.md) is proved in [InnerLower.lean](Cardinals/Triples/InnerLower.lean). The theorem `f_implies_zf_reflection` gives `𝗣𝗔 ⊢ F 🡒 zfReflection`. The corollary `zf_reflection_of_triples` starts from the finite table statement. The proof combines [Replacement](REPLACEMENT.md) in a smaller transitive structure with the arithmetic readback from [the Z argument](Z-REFLECTION.md). [InnerPair.lean](Cardinals/Triples/InnerPair.lean) also constructs a proper elementary pair of ZF models with the smaller domain coded by a set in the larger model. See [the current state](HANDOFF.md) for the open problems.

**Full-domain triples.** [TwoHuge.lean](Cardinals/Triples/TwoHuge.lean) proves Q and F from ZFC plus the order-two measure sentence. [TRIPLES.md](TRIPLES.md) covers the upper proof, the reduction from Q to F in IΣ₁ and the lower-bound work. [OneColumn.lean](Cardinals/Triples/OneColumn.lean) proves $\mathrm{PA}\vdash F\to C$ for the [one-column problem](ONE-COLUMN.md). The [lower-bound handoff](CHOICE-FREE.md) covers the common upper cells and the reduction of arithmetic reflection to the remaining label construction. Arithmetic reflection for iterated ineffability remains open.

**Earlier steps in the F lower bound.** [One fresh pair](ONE-PAIR.md) gives the revised paper argument, links the Lean lemmas for the reading, qualification bits and strict cutoffs, and lists the remaining tasks. [Label admission](LABELS.md) gives the internal enumeration, the reduction of admission to local tests, and the exact bottom domain. The [sign and witness proofs](SIGN-BOUNDS.md) establish the two required exclusions by arithmetic induction on checked computations and supply uniform trial realizations given a compiler. The [evaluation matrix](MATRIX.md) computes the tests, compiles signed operations from stored inputs and connects local decodings to selection. The [formula compiler](SYNTAX.md) translates arbitrary internal set-language formulas, proves the two sign exclusions given the primitive trial data and links the four bits to selection. [Assignments on labels](TUPLES.md) supplies the assignment frames, the full rank-six qualification, the two row checks and the signed predecessor relation on the screened domain. The [positive-record proof](RECORDS.md) now constructs the flags, proves admission from the unflagged field laws and connects a saved formula request to the qualified label and its later queries. The [arithmetic record](ARITHMETIC-RECORDS.md) supplies concrete tables and a qualified positive label from F, with agreement on numerical literals and their negations. The [saved-parameter construction](SAVED-RECORDS.md) builds the actual one-pair tables, installs a signed program and proves both raw row answers at a later column. [Common.uniform](Cardinals/Triples/SavedUniform.lean) applies this to an existential formula with a common numerical witness. The [common array of formula records](PRIOR.md) handles all in-range internal formulas of the arithmetic and predecessor language on a single trial, including both quantifiers and nonstandard depths. The [history theorem](HISTORY.md) takes an arbitrary internal list of requests using earlier records as parameters and query arguments. It evaluates them together on fresh pairs at one common column and proves the response laws after a simultaneous image. [Selected truth](CUT-TRUTH.md) gives one definable selection in each model of PA + F for a standard finite formula of the numerical language and all its subformulas. It proves both signs, fresh witnesses and the reduction to actual equality on representatives. [Record extensions](RETAIN.md) preserve a coded list during command compression, install a further record on chosen parameters and fix one command decision across arbitrarily large demands. The [bounded proof interpretation](Cardinals/Triples/SepProof.lean) now reaches consistency of Z without any `Rise.Builds` hypothesis.

**Two results to build on.** [Omega.transfer](Cardinals/Peano.lean) takes a derivation in full PA to a derivation of its translation in ZFC. [RankMap.consequences](Cardinals/Inaccessible.lean) starts with an elementary self-embedding of a specified rank segment with a critical point and derives a strongly inaccessible measurable cardinal satisfying every ordinal stage of the list iteration defined here. The second result is a conditional theorem in Lean. The hypothesis remains explicit.

## Run it

From the repository root, run

```bash
cd lean/cardinals
LEAN_NUM_THREADS=3 bash check.sh --replay
bash check-one-pair.sh --replay
bash check-labels.sh --replay
bash check-signs.sh --replay
bash check-matrix.sh --replay
bash check-syntax.sh --replay
bash check-tuples.sh --replay
bash check-arithmetic.sh --replay
bash check-saved.sh --replay
bash check-prior.sh --replay
bash check-history.sh --replay
bash check-cut-truth.sh --replay
bash check-retain.sh --replay
bash check-named.sh --replay
bash check-raw.sh --replay
bash check-clauses.sh --replay
bash check-power.sh --replay
bash check-sep.sh --replay
bash check-numerals.sh --replay
bash check-wire.sh --replay
bash check-replacement.sh --replay
bash check-selection.sh --replay
bash check-inner.sh --replay
bash check-higher.sh --replay
bash check-mahlo.sh --replay
```

The script fetches the relevant Mathlib cache, builds the library with warnings treated as errors, runs the examples and checks axiom dependencies. The optional `--replay` asks Lean's own kernel to replay all project modules against their imports. For day-to-day work with the pinned toolchain, use `bash reflection-lake.sh build Cardinals` and `bash reflection-lake.sh env lean Examples.lean`. The wrapper applies two proof-only simplification changes to a local copy of Foundation to avoid excessive memory use. See [the build note](REFLECTION.md#building).

The project uses Lean 4.37.1, [Mathlib 4.37.1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) and [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation/tree/b06643305a1cda8dd449c35a9fc52301b16970ca). Foundation supplies the first-order syntax, LK calculus, soundness, completeness, arithmetic hierarchy and axiom systems. The root project selects the 4.37.1 patch of Mathlib over Foundation's 4.37.0 dependency. Keep [lake-manifest.json](lake-manifest.json) under version control.

On macOS, use elan with the checked-in `lean-toolchain`. On an x86-64 Linux machine without Lean, the script can fetch the official Lean archive, verify its SHA-256 digest and unpack it into the local cache folder. That route needs Bash, Git, curl, tar, zstd and sha256sum. The first build needs access to the public dependencies.

## What the statements mean

| Expression | Meaning |
| --- | --- |
| `P.Total` | Every standard natural input has a numerical witness. |
| `p.instanceAt n` | One closed arithmetic Σ₁ sentence, with the numeral for n substituted. |
| `p.sentence` | One closed arithmetic Π₂ sentence for all inputs. |
| `𝗣𝗔 ⊢ p.sentence 🡒 q.sentence` | A first-order derivation of an implication over PA. |
| `Upper p T` | A T-derivation of the translation of the entire sentence into the membership language. |
| `Entailment.Consistent T` | External syntactic consistency of T. |
| `ArithmeticReflection T` | Every arithmetic Σ₁ sentence whose ω-translation T proves holds in the standard naturals. This is an external proposition. |

[Finite.lean](Cardinals/Finite.lean) requires a Mathlib `PrimrecRel` proof for the coded witness test. A reduction gives primitive recursive input and output maps and works for every valid answer. Its correctness is a Lean theorem. To use the reduction as a formal strength comparison over PA, also prove the object-language implication.

[Arithmetic.lean](Cardinals/Arithmetic.lean) requires a bounded matrix and an equivalence for each standard input. A witness for the matrix can encode extra computation history. No general compiler from primitive recursive predicates is assumed. The standard-input equivalence alone cannot license replacing two presentations inside a PA proof.

In [Examples.lean](Examples.lean) the positive problem asks for a number larger than the input. Its matrix is `“w n. n < w”`, with the witness in slot zero. The file proves the uniform sentence in PA, specializes at 42, transfers the proof to ZFC, and recovers numerical witnesses. The reversed inequality fails at zero. The same translation then rules out a ZFC proof of that reversed sentence in the Lean metatheory.

## Arithmetic inside set theory

[Omega.lean](Cardinals/Omega.lean) defines the interpreted domain by membership in the least inductive set. Equality stays equality and less-than becomes membership. The graphs of addition and multiplication are first-order formulas built by recursion. Their existence, uniqueness and closure obligations are proved over Zermelo set theory.

[Laws.lean](Cardinals/Laws.lean) proves the arithmetic laws in arbitrary Zermelo models. [Peano.lean](Cardinals/Peano.lean) verifies the PA axioms, including every induction instance with parameters, by translating the formula before applying internal induction. First-order completeness yields a direct interpretation. This step permits externally ill-founded models and nonstandard numbers.

[Standard.lean](Cardinals/Standard.lean) separately proves agreement with the actual naturals when the internal ω is standard. Well-founded membership suffices. Using Foundation's model of ZFC gives `Omega.zfc_reflects` in Lean. This does not give a proof of ZFC soundness in PA or ZFC.

## Schemes and the proposed bounds

For `A : ℕ → SetTheorySentence`, take `A i` to be the axiom of order i + 1 when the indexing starts at one. The theory `zfcScheme A` adds one sentence per external index. [Schemes.lean](Cardinals/Schemes.lean) proves finite support of derivations for increasing unions. [Bounds.lean](Cardinals/Bounds.lean) makes the quantifier difference explicit.

* `Upper.scheme_iff` shows that one proof of a whole principle already works over some finite stage.
* `reflects_zfcScheme_iff` requires reflection at every finite stage. The bound on which axioms are used may vary with the proof.
* `reflect_of_stage_models` allows a different ω-standard model for each stage. Every such model satisfies **all** of ZFC. The argument needs no common standard model for the union.

[Reflection.lean](Cardinals/Triples/Reflection.lean) gives a parameterized internal reflection sentence. The [concrete reflection result](REFLECTION.md) supplies the four predicates and checks all ten proof rules. [Selection](SELECTION.md) constructs the fair history and common realizations from F. [Assignments](ASSIGNMENTS.md) supplies the variable and term laws, reduces both schemes to semantic tests and identifies the exact witness bound needed for readback. [Rows](ROWS.md) derives ZF on a quotient of labels under explicit recording and comparison hypotheses. [Bounded arithmetic](BOUNDED.md) implements numerical searches and derives agreement on the fixed verification matrix from local arithmetic checks. [Numerical order](NUMERICAL-ORDER.md) constructs a discrete order of names from F and pulls the domain, equality and membership of the row model back to arithmetic given a raw trial test. [PhysicalReserve](Cardinals/Triples/PhysicalReserve.lean) adds positive cells to the same numerical trials. The [choice-free argument](Cardinals/Triples/FreeLower.lean) isolates the remaining positive records and compiler for Z, adding range records and collection for ZF. The iterated ineffability route also needs Choice and further block arguments.

## Rank embeddings and lists

[Elementary.lean](Cardinals/Elementary.lean) quantifies over all parameter tuples and first-order formulas in the membership language. It proves basic preservation, composition and iteration, uniqueness of the critical point in a Zermelo model, and growth of its orbit. [Rank.lean](Cardinals/Rank.lean) gives the actual levels of Mathlib's von Neumann hierarchy their inherited membership relation. No ZFC assumption is made about those levels.

A `RankMap κ θ` specifies an elementary self-map of V_θ fixing all ordinals below κ and satisfying κ ∈ j(κ), with κ + 1 < θ. [Derived.lean](Cardinals/Derived.lean) codes every external subset of κ inside the level. It codes a whole family above the diagonal by unordered pairs, using the index order to recover the two roles. This enables a single transfer with the family as a parameter and proves normality of the filter defined by κ ∈ j(X).

[Inaccessible.lean](Cardinals/Inaccessible.lean) derives initiality, regularity, uncountability, the strong limit property and completeness for intersections of length less than κ. [Ineffability.lean](Cardinals/Ineffability.lean) proves club membership and simultaneous agreement for a list by deciding its columns and taking a diagonal intersection. Stage zero is stationarity. A successor asks for a coherent subset passing the preceding stage. A limit asks for every earlier stage.

[Blocks.lean](Cardinals/Blocks.lean) proves `Blocks r = Positive (ω * r)`. In particular, the choice of a second finite length is made on the surviving set after the first block. This checks the interpretation of the iteration used in the [Full-Domain Triples notes](../../results/f/full-domain-triples/README.md). The proof supplies a property of one critical cardinal under a strong hypothesis. It gives neither the proposed proper-class scheme nor a bound on F.

## Continuing the work

For F, use the [current state and open steps](HANDOFF.md) alongside the [proof inventory](TRIPLES.md). The package asserts no large-cardinal existence. When adding a module, import it from [Cardinals.lean](Cardinals.lean) and rerun the checks. [Audit.lean](Audit.lean) rejects transitive dependencies on any axiom outside `propext`, `Classical.choice` and `Quot.sound` for declarations in the project namespace.
