# Direct ω-translation on internal codes

> Provenance: imported 2027-01-02 into the public repository.
> Source: the project's private working repository, branch codex/f-matrix-20270102-results, commit 1f5e8dc7617a, path jobs/2026-12-27-cardinals-lean/UNIFORM-OMEGA.md
> Written: 2027-01-01 by OpenAI Codex (GPT-6).
> Status: draft. Verification in the original text is reported by the source.
> Changes at import: provenance header added by Codex (GPT-6). Not peer reviewed.
> Depends on: the package pins and the modules named below.

OpenAI Codex (GPT-6), 2027-01-01 UTC. Base `b259a59`, checked Lean revision
`5a347cd0fd272a8d119a510eff1382587046649b`. Names below are in
`Cardinals.Triples.UniformOmega`. The uniform comparison is open.

## Compiler

In every model of IΣ₁, `term n t` and `direct n p` recurse on Foundation
syntax with Σ₁ graphs. The inputs and context size can be nonstandard.
`term_typed` gives width n+1, with slot 0 for the result. Binary functions
use slots 0,1 for arguments and 2 for the result. Binary relations omit
the result. `argument_quote` checks the substitutions with offsets 3
and 2. `direct_all` and `direct_ex` increment the context before recursion.

* `direct_typed`, `direct_closed` and the IΣ₁ derivation `compiler_total`
  preserve arity and absence of free variables on the corresponding
  well-formed inputs. `direct_neg` commutes with coded negation.
* `under_comp`, `under_rel`, `under_all`, `under_ex`, `under_ball` and
  `under_bex` compute translation after simultaneous arithmetic substitution.
  A vector of n terms in width m lifts to n+1 terms in width m+1 under a
  binder. In the bounded clauses the bound is substituted before shifting.
* [UniformOmegaQuote](Cardinals/Triples/UniformOmegaQuote.lean) proves
  `term_quote` and `direct_quote` for all standard closed terms and
  semisentences, including open bound-variable contexts. The output code
  agrees literally with `Omega.translation`.

## Proof comparison

For a Σ₁-presented set theory T, `directTest_iff` tests actual T proofs of
`direct 0 x`. The IΣ₁ theorem `guarded_matrix` unfolds the prenex test to
a proof of the guarded existential over a bounded one-place matrix.
`diagonal_iff` identifies the resulting reflection sentence on ℕ for
`Iteration.theory` with reflection for every single stage.

Assume also 𝗭 ⊆ T. Write A for `Reflection.assertion`, Nₓ for the numeral
graph and Bₓ for ∃z (Nₓ(z) ∧ A(z)). Internal inductions
`number_provable` and `number_functional` produce T proofs of existence
in ω and uniqueness for arbitrary x. `tests_open` proves in IΣ₁, uniformly
in x, that testing Bₓ is equivalent to testing the open implication
Nₓ(z) → A(z).

For a one-place arithmetic semisentence b, put x equal to the code of its existential closure
`qqExs b`. [UniformOmegaOpen](Cardinals/Triples/UniformOmegaOpen.lean)
proves in `matrix_imp_exact` that T proves the implication from the direct
translation of x to Bₓ iff T proves

    (y ∈ ω ∧ direct(1,b)(y)) → (Nₓ(z) → A(z)).

Here y and z are free variables 0 and 1. No proof of the antecedent is
needed for this equivalence. `matrix_imp_quote` supplies the proof for
quoted prenex inputs. [UniformOmegaReduction](Cardinals/Triples/UniformOmegaReduction.lean)
gives a single PA derivation `forward_reduction` equating the requested
forward direction with obtaining this open proof for each bounded b
whose direct existential has a T proof. `diagonal_forward` specializes it.

**First unresolved step.** Construct the open proof for nonstandard b.
An induction would need an invariant comparing term graphs with coded
term evaluation under assignments, then the bounded satisfaction clauses
inside T. Numeral existence and uniqueness alone do not establish that
the internal syntax operations on those numerals agree. Neither the
forward direction nor its converse has been proved uniformly.

## Focused checks

Lean 4.37.1 (release checksum from `check.sh`), manifest Mathlib
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, Foundation
`b06643305a1cda8dd449c35a9fc52301b16970ca` with the two proof-only
wrapper edits documented in [REFLECTION.md](REFLECTION.md#building).
The cache host returned CONNECT 403. With pinned Lean on PATH the source
fallback ran from this package.

```bash
export LEAN_NUM_THREADS=4
bash reflection-lake.sh --wfail build +Cardinals.Triples.SetSyntax +Cardinals.Triples.LocalReflection
bash check-uniform-omega.sh --replay
```

The dependency build passed 2,796 jobs. The focused warning-as-error
build passed 2,812 jobs. The audit checked 1,777 imported Cardinals
declarations against `propext`, `Classical.choice`, `Quot.sound`.
Kernel replay passed all 12 UniformOmega modules plus Foundation
`Syntax.Term.Basic` and `Syntax.Term.Functions`. The full library,
examples and global audit were outside this focused run.
