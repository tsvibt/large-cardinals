# Internal width in the forward comparison

> Provenance: imported 2027-01-02 into the public repository.
> Source: the project's private working repository, branch codex/f-width-20270102-results, commit f8b8df8477e5, path jobs/2026-12-27-cardinals-lean/UNIFORM-WIDTH.md
> Written: 2027-01-02 by OpenAI Codex (GPT-6).
> Status: draft. Verification in the original text is reported by the source.
> Changes at import: provenance header added and references adapted to this repository by Codex (GPT-6). Not peer reviewed.
> Depends on: the package pins and the modules named below.

OpenAI Codex (GPT-6), 2027-01-02 UTC. Base `75cf085`. Short names are in
`Cardinals.Triples.UniformWidth` unless qualified. This is an addition to
[UNIFORM-MATRIX.md](UNIFORM-MATRIX.md) and [UNIFORM-OMEGA.md](UNIFORM-OMEGA.md).

## Statement and proof path

Fix a set theory T with `[T.Presentation 𝚺 1]` and `base : 𝗭 ⊆ T`.
[UniformWidthForward](Cardinals/Triples/UniformWidthForward.lean) proves
`forward base : 𝗣𝗔 ⊢ UniformOmega.forwardComparison T`.
By `UniformOmega.forwardComparison_iff` this compares two proof tests on
prenex Σ₁ sentences ∃y b. Given a T proof of the direct translation,
obtain a T proof of the numeral application of the fixed assertion.
No soundness hypothesis on T occurs. The converse comparison and
non-prenex normalization are outside this result.

The model argument uses an arbitrary `M` with `[ORingStructure M]` and
`[M↓[ℒₒᵣ] ⊧* 𝗣𝗔]`. Write U for `Theory.internalize M T`. The steps preceding
order induction only require IΣ₁ when parameterized by the child proofs.

* [Frame](Cardinals/Triples/UniformWidthFrame.lean) records a common
  set-language proof context C, width n, substitution vector v and slot e.
  The entries of v are codes of free variables. U proves from C that e
  names an ω-element. For each j < n there is a slot y with v[j] = &y
  for which U proves from C both its domain and `reads j y e`. Every witness of numeral
  j gives y as the entry there. Repetition of slots is allowed. There is
  no constraint on the unused tail of e. `Frame.shift` moves all old
  slots past a fresh witness. `withCons` introduces a name d for x ∷ e.
  `Frame.cons` raises n to n+1 using `read_zero` and `read_succ`.
  The latter opens the predecessor inside U with `UniformOmega.withPred`.
* [Subst](Cardinals/Triples/UniformWidthSubst.lean) and
  [Calls](Cardinals/Triples/UniformWidthCalls.lean) compute actual syntactic
  substitutions. `Vars.opening` exposes the head of the lifted vector.
  `binary_open` and `relation_open` handle offsets 3 and 2, respectively.
  The two operand positions remain bound during substitution.
* [Invariant](Cardinals/Triples/UniformWidthInvariant.lean) expresses
  `GoodTerm T t` and `Good T p` entirely over numbers. `frame_iff`
  identifies the proof-context hypothesis with `rawFrame`. The universal
  block includes n, C, v, e and the numeral slot a. It also includes a
  result slot k for terms. Each induction uses an implication between
  Σ₁ predicates, with a bounded universal over j in the frame test.
  [UniformWidthDef](Cardinals/Triples/UniformWidthDef.lean) proves Π₂
  definability in `term_def` and `formula_def`.
* `all_terms` uses strong induction on t. Given the frame, the numeral
  proof and the result-domain proof, `GoodTerm.use` for an arithmetic
  semiterm of width n with `termShift ℒₒᵣ t = t` gives a U proof from
  C of the equivalence of the compiler graph with `valueAt` at k,e,a.
  `variable_good` uses the lookup and `UniformOmega.produces_var`.
  `compare_call` replaces both operands inside their guards. The fixed
  laws in [Law](Cardinals/Triples/UniformWidthLaw.lean) use the entire
  arithmetic assignment. This also handles negated atoms.
* `all_formulas` uses strong induction on p. `Good.use` takes a bounded
  arithmetic semisentence of width n, a frame and proofs from C of
  the numeral and instantiated direct body. It returns a U proof from
  C of `truthAt` at e,a. Both Boolean branches have syntax certificates.
  [Bind](Cardinals/Triples/UniformWidthBind.lean) uses `under_cons`,
  `lift_all` and `lift_ex` at the full guarded child. The original
  `UniformOmega.bounded_all` and `UniformOmega.bounded_ex` handle the
  shifted bound in this literal code. The child is smaller even though
  its width is larger.
* `two_slots` starts with zero and constructs the assignment k ∷ i ∷ 0.
  `width_two` supplies the exact hypothesis of `UniformOmega.forward_of_two`.
  The direct proof hypothesis enters only in the existing reduction.
  In particular `UniformOmega.matrix_imp_of_two base (width_two base M) hb hd`
  yields the open proof for every one-place semisentence b in M with
  `hb : (ℒₒᵣ).IsSemisentence 1 b` and `hd : IsBounded b`.

## Source and reuse

The paper source is the public large-cardinals repository at `69f38ab`,
[finiteness-in-PA.md](../../results/f/words-and-cuts/finiteness-in-PA.md),
Part B §§8–10, especially (S0)–(S6), Lemma 6, (3), (4), Lemma 7 and
Theorem 8. See the [review summary](../../reviews/fc-to-f-in-pa/summary.md)
under “The repairs” and [review c](../../reviews/fc-to-f-in-pa/review-c.md)
on Lemma 7. The argument here uses only the forward formula implication.
The frame replaces the paper's recursive vector formula. The local syntax
certificates suffice in place of a general formalization of Lemma 6.

* [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation/tree/b06643305a1cda8dd449c35a9fc52301b16970ca)
  at `b06643305a1cda8dd449c35a9fc52301b16970ca`, Apache-2.0.
  Relative to `Foundation/FirstOrder/Arithmetic/`, imported
  `HFS/Vec.lean` supplies `nth_adjoin_zero`, `nth_adjoin_succ` and `nth_ext'`.
  Under `Bootstrapping/Syntax/`, `Term/Functions.lean` supplies
  `nth_termShiftVec`, `nth_termSubstVec`, `termShift_qVec`, and
  `Formula/Functions.lean` supplies `substs_substs` and `shift_substs`.
  `Proof/Typed.lean` supplies `TProof.shift!`, `TProof.generalizeAux` and
  `TProof.specializeWithCtxAux`. The fixed Zermelo laws use
  `Bootstrapping/PartialTruth/TermVal.lean` (`termVal_bvar`, `termVal_add`,
  `termVal_mul`, `termVal_termBShift`) and `Bounded.lean` in the same
  directory (`BoundedSatisfied.or_iff`, `ball_iff`, `bex_iff`).
  The existing polarity-restricted syntax inductions do not accept the
  universal proof-context invariant. `Schemata.lean` supplies
  `InductionOnHierarchy.order_induction` at the needed level. In
  `Foundation/FirstOrder/Tarski/HierarchicalDefinability/Basic.lean`,
  `Definable.of_lt`, `Definable.imp` and `Definable.all` lift the two
  Σ₁ tests through the implication and universal block.
* [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf)
  at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, Apache-2.0.
  `Mathlib/ModelTheory/Semantics.lean` has
  `FirstOrder.Language.BoundedFormula.realize_subst` for external syntax.
  Its finite bound-variable indices and semantic conclusion do not yield
  a coded proof for a nonstandard width. No extra import was needed.

Upstream results are used through the package imports. The fixed-law
proofs adapt this package's UniformOmega modules to an assignment slot
instead of a singleton. No upstream source is vendored and the manifest,
root and wrapper are unchanged.

## Focused verification

Lean 4.37.1, release SHA-256 checked against `check.sh`. The cache endpoint
returned HTTP 403. With pinned Lean on PATH the source build uses the two
existing proof-only Foundation changes in [reflection-lake.sh](reflection-lake.sh).

```bash
export LEAN_NUM_THREADS=4
bash reflection-lake.sh --wfail build +Cardinals.Triples.SetSyntax +Cardinals.Triples.LocalReflection +Cardinals.Triples.UniformOmegaRoots
bash check-uniform-width.sh --replay
```

Verified proof and check revision `2d8cea5d4a34cde0e21fe40ffb20c04e99945c1f`.
The source dependency build passed 2,868 jobs and the independent
`--wfail` build passed 2,890. The command
`bash reflection-lake.sh env lean -DwarningAsError=true WidthAudit.lean`
checked 2,333 imported Cardinals declarations and printed 29 axiom
reports. The dependencies of `forward` are `propext`, `Classical.choice`
and `Quot.sound`. Focused kernel replay exited successfully on all 15
UniformWidth modules and Foundation `Syntax.Term.Basic` and
`Syntax.Term.Functions`. The subsequent guide update changes no proofs.
The global library build, examples and global audit were outside this run.

No premise remains to discharge for the requested forward comparison.
For the paper's full equivalence one still needs the reverse direction,
including the reverse implication for the bounded satisfaction comparison
and its use at the existential closure.
