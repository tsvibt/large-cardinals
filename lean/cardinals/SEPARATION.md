> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/SEPARATION.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: none. Not peer reviewed.

# From Full-Domain Triples to the consistency of Zermelo set theory

[SepProof.lean](Cardinals/Triples/SepProof.lean) proves the following theorem.

```lean
theorem f_implies_con_z : 𝗣𝗔 ⊢ F 🡒 ∼provabilityPred 𝗭 ⊥
```

The name is in the namespace
`Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Matrix`.
The sentence [F](Cardinals/Triples/Statements.lean) is unchanged.
Z is the Foundation library's BST together with the full Separation scheme.
It includes Power Set, Infinity and Foundation. Choice and Replacement are
absent. The provability predicate uses the [existing presentation of Z](Cardinals/Triples/FreeAxioms.lean).

## Why bounded truth suffices

Work in any model V of PA + F. Suppose d codes a Z proof of falsity in V.
Choose the interpretation **after** fixing d. It has to cover all lines through d,
the witnesses for the Separation axioms on those lines, and the intermediate
formulas used to verify logical rules. All of these bounds are internal to V.
The proof d, its formulas, and the number of parameters may be nonstandard.

[Soundness](Cardinals/Triples/SepProof.lean) gives, for any D and L in V, an N
at least L, a quotient of good names, and an arithmetically definable satisfaction
predicate S. Every Z proof of code at most D has a conclusion true under every
admissible assignment. Set D to d and L to the code of falsity. The zero
assignment is admissible, so the proof gives S of falsity, contradicting the
falsity clause. Arithmetic completeness gives the displayed PA derivation.

## How Separation is obtained

1. **Translate before choosing the raw interpretation.**
   [Templates](Cardinals/Triples/SepKit.lean) supply arithmetic functions producing
   raw formulas for goodness, equivalence of names, and membership up to equivalence.
   [The translation table](Cardinals/Triples/SepTable.lean) is built by induction
   in V. For source code c and bound arity n with c + n at most N, it interprets
   the atomic symbols by these formulas, preserves Boolean operations and restricts
   quantifiers to good names. The table T bounds its own entries, so asking for
   [the BST construction](Cardinals/Triples/PowerBST.lean) at T + N suffices.

2. **Form the subset on the quotient.**
   [Bounded truth](Cardinals/Triples/SepSatisfaction.lean) reads a source formula
   through its table entry. [Exchange](Cardinals/Triples/SepExchange.lean)
   makes this truth invariant under equivalent representatives. For any unary
   matrix c with c + 1 at most N and any parameter array I, apply raw Separation
   to the translated formula. The result y only has members of the original good
   name x, so y is good. Invariance gives, for every i,

   ```text
   Member i y ↔ Member i x ∧ S c 1 (prepend i I).
   ```

   [Separates.quotient](Cardinals/Triples/SepLower.lean) descends this equivalence
   to the actual set structure. There is no translation hypothesis on c.

3. **Validate the exact axiom class.**
   [Substitution](Cardinals/Triples/SepSubstitution.lean) places the unary matrix
   under the three binders of [the open instance](Cardinals/Triples/SepInstance.lean).
   [Universal closure](Cardinals/Triples/SepClosure.lean) uses internal induction
   on the parameter count. The closure test supplies a semisentence, so its free
   assignment can be changed when the parameters are reopened.
   [Axiom budgets](Cardinals/Triples/SepAxioms.lean) use arithmetic collection
   to bound one witnessing matrix and reopened instance per recognized code.
   For each k, one interpretation validates every internal Separation axiom
   of code at most k.

4. **Validate the proof rules.**
   [Standard agreement](Cardinals/Triples/SepStandard.lean) transfers the finite
   list of BST axioms from ordinary semantics. The [shift](Cardinals/Triples/SepShift.lean)
   and [opening](Cardinals/Triples/SepOpen.lean) lemmas provide the free-variable
   rules. An extra bound covers the shifted formula used in opening a binder.
   The resulting [evaluation](Cardinals/Triples/SepEvaluation.lean) plugs into
   [Evaluation.proof_sound](Cardinals/Triples/FreeProof.lean), which runs PA
   induction over the internal proof.

## Ordinary semantics and reflection

[Zermelo in a nonstandard source](Cardinals/Triples/SepZermelo.lean) gives a
single quotient satisfying all standard Z axioms whenever V has an element
above all standard numerals. Every source gives all standard finite fragments.
[Compactness](Cardinals/Triples/SepCompact.lean) therefore gives external
satisfiability of Z from any small source model. The PA consistency proof
uses the bounded evaluation directly and does not use this compactness step.

The interpretation can depend on the proof bound. To prove
`𝗣𝗔 ⊢ F 🡒 zReflection` we must also recover truth of the arithmetic sentence
in the source model. [The arithmetic construction](NUMERALS.md) identifies
the least inductive set and handles witnesses in the initial segment.
[The common relation and pair codes](Z-REFLECTION.md) supply the sections
needed to recover arbitrary witnesses. This completes reflection for Z.
ZF requires the further step of Replacement.

## Check

Use [the pinned project setup](README.md#run-it), then run the following from
the Lean project directory.

```bash
bash check.sh
bash check-sep.sh --replay
```

[SepAudit.lean](SepAudit.lean) checks the declarations for unexpected axioms
and prints the dependencies of the main results.
