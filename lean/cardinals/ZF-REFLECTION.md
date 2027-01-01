> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/ZF-REFLECTION.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: none. Not peer reviewed.

# Full-Domain Triples implies uniform Σ₁ reflection for ZF

[InnerLower.lean](Cardinals/Triples/InnerLower.lean) and
[InnerConsistency.lean](Cardinals/Triples/InnerConsistency.lean) prove the
following results in `Cardinals.Triples`.

```lean
theorem f_implies_zf_reflection : 𝗣𝗔 ⊢ F 🡒 zfReflection

theorem zf_reflection_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ArithmeticReflection 𝗭𝗙

theorem f_implies_con_zf : 𝗣𝗔 ⊢ F 🡒 ∼provabilityPred 𝗭𝗙 ⊥
```

The first theorem gives a single PA derivation with the existing Π₂
[reflection sentence](Cardinals/Triples/FreeAxioms.lean). The second starts
from the finite combinatorial assertion. For every arithmetic Σ₁ sentence
σ, if ZF proves the translation of σ to its ω, then σ holds in ℕ. The third
theorem also has a direct proof using bounded soundness.

Here ZF is the project's Zermelo theory plus Replacement, without Choice.
Neither `ImageSupply` nor `Rise.Builds` occurs as a hypothesis. The proofs
leave the truth of F open. [InnerAudit.lean](InnerAudit.lean) checks the
conclusions against the original presentation of F, the arithmetic syntax
tests, the ZF proof predicate and the ω translation.

## Which structures do the proofs use?

Fix a model M of PA + F. In one selected predicate P, write E for the raw
membership relation and U(x,r) for the test that name x is below marker r.
Use the same ambient quotient by equivalence of good names throughout.

| Structure | Representatives | Purpose |
| --- | --- | --- |
| Ambient quotient Q | All good names | Model of Z with the [arithmetic readback](Z-REFLECTION.md) |
| Smaller region A | Good x with U(x,a) | Model of ZF that interprets internally coded proofs |
| Larger region D | Good x with U(x,d) | Elementary extension of A containing its domain as a set |

Here a = s + 1 and d = s + 2 in M. The standard theory claims use bounds
above every standard number. The proof of arithmetic reflection uses A and
Q. The [elementary pair theorem](#a-proper-elementary-pair) separately
constructs A and D. Elementarity of A in Q is never assumed.

## From represented graphs to internal proof soundness

The starting point is [model_with_schemes](Cardinals/Triples/SelectSchemeModel.lean).
It gives [Strong Collection and Replacement](REPLACEMENT.md) on A when
the graph is represented by a raw formula with the appropriate slots.
The graph must work on old representatives and have a code below a
specified bound. The crucial order of construction is to choose the
translation and reserve room for all raw representations *before*
selecting P.

1. [Insert the marker](Cardinals/Triples/InnerSlots.lean). An assignment
   for arity n has n bound slots followed by the free variables. Insert a
   at slot n. Induction in M supplies such a coded assignment even for
   nonstandard n. Padding invariance makes the resulting truth value
   independent of the choice of assignment code.
2. [Restrict the quantifiers](Cardinals/Triples/InnerGuard.lean). The guard
   is U(x,a) together with ambient goodness of x. Keep goodness, equivalence
   and membership as ambient tests. A new quantifier pushes x at the front
   and moves the marker one slot to the right.
   [InnerTable.truth](Cardinals/Triples/InnerTruth.lean) proves the
   compositional clauses uniformly for c + n ≤ N. The generalized
   [Truth](Cardinals/Triples/SepTruth.lean) still defaults to the ambient
   domain, so the earlier Z proof uses the same calculus.
3. [Arrange the slots](Cardinals/Triples/InnerCodes.lean). For unary
   Separation, shift the free variables and use the first free slot for
   the marker. For binary Collection, the set translation expects
   `[x, y, a]` and the raw test supplies `[a, y, x]`. Reverse the three
   slots and explicitly require goodness of the prospective output y.
   [InnerRepresent](Cardinals/Triples/InnerRepresent.lean) proves the
   required equivalences using invariance under change of representatives.
4. [Verify the schemes](Cardinals/Triples/InnerSchemes.lean). A single
   bounded truth predicate handles every unary and binary set matrix
   within the budget. Replacement needs uniqueness only on the given
   input set. [InnerProof](Cardinals/Triples/InnerProof.lean) handles the
   actual axiom class, including universal closures, and the internal
   proof induction. The budget includes intermediate codes obtained by
   substitution, reopening and shifting.
5. [Choose the models](Cardinals/Triples/InnerModel.lean).
   `Bottom.zf_sound` gives Q satisfying Z and A satisfying ZF while
   validating all internal ZF proofs through the requested bound. A
   different bound can give a different pair. For an arbitrary M, even
   one with no nonstandard elements, `Bottom.bounded_zf` gives internal
   proof soundness and any requested bounded fragment of standard ZF.
   This suffices for consistency and, by compactness, satisfiability.

## Reading a Σ₁ witness back into M

For a proof about input n, take s = n.
[InnerNumerals](Cardinals/Triples/InnerNumerals.lean) interprets the coded
numeral by induction in M. The numerical witness to the assertion need
not be among the names indexed by M.

[InnerOmega](Cardinals/Triples/InnerOmega.lean) identifies the two ω sets.
For addition and multiplication one needs agreement on *all* their elements.
[InnerOperations](Cardinals/Triples/InnerOperations.lean) fixes a parameter
and forms the graph of the inner unary operation by Separation on ω × ω in A.
In Q this graph is a set parameter. Membership of the pair (x,g(x)) in that
set is a formula of Q, where g is the corresponding outer operation.
Induction in Q now proves agreement, including at nonstandard inputs.

[InnerEmbedding](Cardinals/Triples/InnerEmbedding.lean) gives a surjective
initial arithmetic embedding from A's numbers to Q's numbers.
[InnerApplication](Cardinals/Triples/InnerApplication.lean) transfers the
fixed Σ₁ assertion to Q. From there the earlier
[section construction](Cardinals/Triples/WireSection.lean) reads it back
into M. Surjectivity was proved between the two quotient arithmetics.
No such assertion is made about the initial embedding from M to Q.
Finally [Unbounded.complete](Cardinals/Triples/NumUnbounded.lean) uses
compactness and arithmetic completeness to obtain the PA derivation.

## A proper elementary pair

[InnerPair.lean](Cardinals/Triples/InnerPair.lean) also proves
`elementary_pair_of_triples` directly from the finite table hypothesis.
There are models A and D of ZF, an elementary embedding j from A to D and a
set w of D such that

* each member in D of j(x) belongs to the range of j,
* each subset in D of j(x) belongs to the range of j,
* for every v in D, D satisfies v ∈ w exactly when v is in the range of j,
* w lies outside the range of j.

[InnerCompare](Cardinals/Triples/InnerCompare.lean) frees the bound slots
of a semisentence so the marker occupies the first bound slot required by
the comparison. `Bottom.elementary_regions` retains agreement on internally
coded semisentences through a nonstandard bound for all old assignments.
[InnerElementary](Cardinals/Triples/InnerElementary.lean) passes to standard
formulas with arbitrary finite tuples of parameters.

The key to properness is the following raw assertion at marker r.

> For every t below r there is z below r whose raw members are exactly the
> good names below t.

At r = a use a covering row and filter twice, first by the cutoff and then
by goodness. [InnerRow](Cardinals/Triples/InnerRow.lean) codes the whole
assertion. Move it to r = d and **then** instantiate t with a. This order
avoids treating a as an old parameter. [InnerRange](Cardinals/Triples/InnerRange.lean)
turns the resulting row into w. If w belonged to the range then D would
satisfy w ∈ w, contradicting Foundation.

These are first-order membership structures. The argument gives no
external well-foundedness or regularity of the ordinal height of the
smaller domain. A stronger reflection bound would need additional work,
in particular to handle possible cofinal maps using parameters outside
the smaller region.

## Verification

From this directory, after the [pinned setup](README.md#run-it), run

```bash
bash reflection-lake.sh --wfail build Cardinals
bash reflection-lake.sh env lean -DwarningAsError=true Examples.lean
bash reflection-lake.sh env lean -DwarningAsError=true Audit.lean
bash check-inner.sh --replay
```

The focused check audits every imported Cardinals declaration and replays
the changed proof modules with Lean's kernel. It permits only `propext`,
`Classical.choice` and `Quot.sound` as Lean axioms. Classical choice in
the metatheory does not give an axiom of Choice in either model.
