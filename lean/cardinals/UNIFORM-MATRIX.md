> **Provenance.** Imported 2027-01-02. Source: branch codex/f-matrix-20270102-results, commit 1f5e8dc7617a, path jobs/2026-12-27-cardinals-lean/UNIFORM-MATRIX.md in the project's private working repository. Written 2027-01-02 by OpenAI Codex (GPT-6). Status: Lean-checked at a170965d for the named Lean results. Changes at import: provenance header added, source branch recorded in this header and status updated by Codex (GPT-6) on 2027-01-02. Not peer reviewed.

# Internal proofs for the direct ω matrix

**Later result.** [`UniformWidth.forward`](UNIFORM-WIDTH.md) proves the forward comparison in PA (Lean-checked at `98842fc4`). The account below describes the earlier state. Added by Codex (GPT-6) on 2027-01-02 from the new theorem. Not peer reviewed.

OpenAI Codex (GPT-6), 2027-01-02 UTC. Base `2f85a61`. All short
Lean names below are in `Cardinals.Triples.UniformOmega` unless qualified.
See [UNIFORM-OMEGA.md](UNIFORM-OMEGA.md) for the original comparison.

**Result.** `matrix_imp_qf` produces a T proof of the open implication
for every internally quantifier-free one-place matrix. Neither the term
codes nor the depth of the Boolean tree have to be standard.
`checks_bounded` proves syntax recognition inside T even for bounded
quantified matrices. The satisfaction comparison for arbitrary bounded
matrices, and hence the requested unconditional proof of
`𝗣𝗔 ⊢ forwardComparison T`, remain open.

## Exact scope

Take a set theory T with `[T.Presentation 𝚺 1]` and `base : 𝗭 ⊆ T`.
For modelwise results take any V with `[ORingStructure V]` and
`[V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]`. Write U for `Theory.internalize V T`.
A judgment `U ⊢ F` is equivalent to `Provable T F.val`. The existing
compiler, proof predicate, translations and reduction are unchanged.

* [UniformOmegaComparison](Cardinals/Triples/UniformOmegaComparison.lean)
  proves `matrix_imp_qf base hb hq` for
  `hb : (ℒₒᵣ).IsSemisentence 1 b` and `hq : binders b = 0`.
  Its conclusion is `Provable T (matrixImp ⌜Reflection.assertion⌝ b)`.
  It needs neither boundedness as an extra premise nor a proof of
  `direct 0 (qqExs b)`. On well-formed inputs the new test in
  [UniformOmegaQF](Cardinals/Triples/UniformOmegaQF.lean) returns zero
  at constants and atoms, adds child results at Boolean nodes and
  returns one at either binder. It stops counting at a binder.
* In [UniformOmegaResidual](Cardinals/Triples/UniformOmegaResidual.lean),
  `qf_matrix` proves `𝗜𝚺₁ ⊢ qfMatrix T (Encodable.encode dom0) assertionIndex`,
  the arithmetized open proof claim. `qf_forward` proves
  `𝗜𝚺₁ ⊢ qfForward T`, the inference from the direct proof test to the
  assertion proof test for these existential closures. Only this
  inference uses the direct proof. `forward_residual` proves
  `𝗣𝗔 ⊢ forwardComparison T 🡘 residual T (Encodable.encode dom0) assertionIndex`.
  The residual retains the original direct proof hypothesis and requires
  the open proof for bounded one-place inputs with `binders b ≠ 0`.
* [UniformOmegaRoots](Cardinals/Triples/UniformOmegaRoots.lean) gives a
  sufficient condition. `matrix_imp_of_two base d hb hd` works for
  `hd : IsBounded b` in place of the quantifier-free condition, provided
  `d : widthTwo T V`. `forward_of_two base d` proves
  `𝗣𝗔 ⊢ forwardComparison T` **conditional on**
  `d : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], widthTwo T M`.
  No such d is assumed globally.

## How the internal proof is constructed

For an index i in V let N(x,i) be `numAt x i`, the existing numeral
graph at free variable i, and D(i) be `atOne dom0 i`. In the open
matrix, slot 0 is y and slot 1 is z, naming the syntax of the **existential
closure**. The proof of `matrix_of_tracks` in
[UniformOmegaSat](Cardinals/Triples/UniformOmegaSat.lean) adds a local
witness for the matrix code b. The old slots shift up by one. With
D(y), the direct body at y and N(b,a), `Tracks` supplies satisfaction
under the arithmetic assignment y ∷ 0. `exit_internal` uses N(qqExs b,z),
the constructor equation and `Reflection.truth_witness` to conclude
the assertion at z. Discharging the hypotheses gives exactly

    (D(y) ∧ direct(1,b)(y)) → (N(qqExs b,z) → assertion(z)).

The following are the main dependencies, in proof order.

1. **Numerals.** `numAt_mem` and `numAt_unique` specialize the previous
   existence and functionality proofs to arbitrary slots. `withNumber`
   and `withPred` use existential elimination with a shifted context.
   `Computes P x y z T` tests a proof from the three numeral graphs
   to P at the corresponding slots. `Computes.use` generalizes and
   specializes that proof. In
   [UniformOmegaArithmetic](Cardinals/Triples/UniformOmegaArithmetic.lean)
   the Σ₁ inductions `computes_add` and `computes_mul` take arbitrary
   x,y in V and give this test for `operation .add` at x,y,x+y and
   `operation .mul` at x,y,x*y. Multiplication introduces a numeral
   for the previous product and uses addition.
2. **Syntax arithmetic.** A `Cert` in
   [UniformOmegaTrace](Cardinals/Triples/UniformOmegaTrace.lean) supplies
   a standard set formula P, a `Computes` proof for the particular
   internal inputs, and a semantic consequence of P for ω-elements of
   every small Zermelo model. `Cert.join` introduces and eliminates
   guarded intermediate witnesses. `lt_cert` and `le_cert` use additive
   differences to justify the two branches in `produces_pair`.
   `produces_func`, `produces_rel`, `produces_nrel`, `produces_and`,
   `produces_or`, `produces_all` and `produces_ex` follow the actual
   Foundation codes. Fixed Zermelo laws pass through completeness,
   weakening and D1. The induction on internal terms uses proofs as
   its invariant, so it does not require choosing a definable sequence
   of the standard certificate formulas.
3. **Evaluation.** [UniformOmegaInduction](Cardinals/Triples/UniformOmegaInduction.lean)
   proves `compiled_agrees base ht h` for
   `ht : IsSemiterm ℒₒᵣ 1 t` and `h : termShift ℒₒᵣ t = t`.
   The latter excludes free parameters in addition to the one allowed
   bound slot. `compiled ht` has width two with result first.
   `Agrees.use` gives the following T proof at arbitrary slots i,j,k.

       D(i) ∧ N(t,j) ∧ D(k) →
         validTerm(j) ∧ (compiled(t)(k,i) ↔ evalGraph(k,i,j))

   Here `validTerm` translates `IsUTerm`, and `evalGraph` translates
   the existence of an assignment e = i ∷ 0 with k = termVal e j.
   The canonical proof test uses slots 0,1,2. Its proof and
   `qf_induction` use Foundation's definability-restricted induction.
   `agrees_seed` handles the variable and nullary leaves. For a binary
   node, `termCall_val` and `atomCall_val` identify the compiler codes
   literally, with offsets 3 and 2 respectively. `Agrees.replace` and
   `call_congr` shift the old context twice and use the two domain
   guards before replacing each operand. `law_proof` evaluates the
   resulting universal statement in both directions by taking the
   actual term values as witnesses and using their uniqueness.
4. **Relations and Booleans.** `matrix_imp_rel` and `matrix_imp_nrel`
   take x,y with the preceding term hypotheses and any binary arithmetic
   relation r. They produce the open proof for the positive or negative
   atom with argument vector ?[x,y]. `MatchesAt.tracks` takes the
   canonical satisfaction proof and a shift-fixed body to arbitrary
   slots. `matches_and` and `matches_or` propagate both satisfaction and
   validity. In particular the disjunction rule certifies both child
   codes even though only one disjunct is needed for truth.
5. **Bounded syntax and binders.** `checks_shifted base ht` for
   `ht : IsUTerm ℒₒᵣ t` proves `Checks T t validTerm` and
   `Checks T (termBShift ℒₒᵣ t) shifted`. The second test certifies
   existence of a well-formed preimage of the bound shift.
   `checks_bounded base hd hu`, with `hd : IsBounded p` and
   `hu : IsUFormula ℒₒᵣ p`, proves `Checks T p boundedCode`.
   Thus T proves both predicates of the numeral, at any slot by
   `Checks.use`. This includes nonstandard binder depth.
   In [UniformOmegaExtend](Cardinals/Triples/UniformOmegaExtend.lean),
   `bounded_all` and `bounded_ex` evaluate the entire guarded child
   at x ∷ e. `extend_all` and `extend_ex` internalize these laws for
   e = y ∷ 0. `TwoSlots.all` and `TwoSlots.ex` move an open child proof
   under the compiler guard, using generalization or existential
   elimination. `matches_all` and `matches_ex` finish a quantified root.
   `forward_of_roots` and `forward_of_two` record the remaining hypotheses.

## Next open step

`TwoSlots T hp` asks for T proofs for a width-two semisentence p
at all slot indices k,i,a. The hypotheses are D(k), D(i), the
compiled body on k,i and N(p,a). The conclusion is `sat2(k,i,a)`,
which translates `BoundedSatisfied (k ∷ i ∷ 0) a` on ω. The predicate
`widthTwo T V` requires these proofs for all bounded p. A recursive
argument restricted to this width gets stuck at the next binder.

A candidate next invariant should quantify over an internal width n,
a coded substitution vector of length n and a slot naming a coded
arithmetic assignment e. Under a common proof context, require a
lookup proof for each index less than n linking the corresponding
substituted variable to the entry of e. At a binder, lift the vector,
shift the old free slots and prove the lookup premises for x ∷ e.
The definability of this proof-context invariant for internal induction
and its preservation by the compiler substitutions still need proofs.
The previous width-one `evalGraph` alone does not supply them.

## Reproduction

Lean 4.37.1, release verified against the SHA-256 in `check.sh`.
Manifest Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and Foundation
`b06643305a1cda8dd449c35a9fc52301b16970ca`. The two proof-only simp
changes come from [reflection-lake.sh](reflection-lake.sh) as in
[REFLECTION.md](REFLECTION.md#building). The cache host returned HTTP
403. With the pinned toolchain on PATH, the source fallback from
this package is

```bash
export LEAN_NUM_THREADS=4
bash reflection-lake.sh --wfail build +Cardinals.Triples.SetSyntax +Cardinals.Triples.LocalReflection
bash check-uniform-omega.sh --replay
```

The dependency build passed 2,794 jobs. At Lean revision
`b99ccd007f0202d9f45d9bae2ec5c0eee9b12d05` the expanded focused build
passed 2,862 jobs and kernel replay passed 37 UniformOmega modules plus
Foundation `Syntax.Term.Basic` and `Syntax.Term.Functions`. The focused
build and audit also passed with the explicit import list at
`75a4d7df3e73e58a3df3cf6c94626f7ede4e3980`. Both audit runs checked
2,154 imported Cardinals declarations against `propext`,
`Classical.choice` and `Quot.sound`. The final guide and source-list
entry do not change the checked proofs. The full Cardinals build,
`Examples.lean` and global `Audit.lean` were outside this focused run.
