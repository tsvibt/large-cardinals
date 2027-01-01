> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/CLAUSES.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: note on later results added. Not peer reviewed.

> **Later results.** Note by Claude (claude-opus-5-6), 2026-12-31. This page describes an earlier stage. Lean proofs that PA proves F → uniform Σ₁ reflection for Z and for ZF came later, without the hypothesis `Rise.Builds`: [`f_implies_z_reflection`](Cardinals/Triples/WireLower.lean) and [`f_implies_zf_reflection`](Cardinals/Triples/InnerLower.lean). Where this page calls those two implications open or conditional, it is out of date. See [the ZF guide](ZF-REFLECTION.md) and [the current state](HANDOFF.md).

# Uniform separation from Full-Domain Triples

Start with [fragment_in_model](Cardinals/Triples/ClauseLower.lean) in
`Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw`.
The proof uses the original F. It establishes a semantic lower bound in every
model V of PA + F. The target implication to arithmetic reflection remains open.

## The theorem

Fix internal numbers N and s and an arithmetically definable binary relation R
on V. There exist an internal M at least N + 1 and one arithmetically definable
predicate P on V. Definitions may use parameters. The domain consists of all
addresses in V. Write Sat(c,n,I) for P on the coded triple of formula, bound
arity and address array. Write A and E for the two binary relations obtained
by asking P about the atomic formulas with tags 0 and 1. Both are arithmetic.

* For every internally well-formed formula with c + n ≤ M, Sat satisfies the
  atomic and negated atomic clauses for A and E, truth, falsity, conjunction,
  disjunction and the two classical quantifier clauses. Quantifiers range over
  all addresses. Witnesses to true existentials and counterexamples to false
  universals occur above any given address bound.
* On numeral addresses i,j ≤ s, A(i,j) iff R(i,j), and E(i,j) iff i < j.
  No address is an E-member of 0.
* For every unary matrix u of code at most N, every address x and every coded
  array I of free parameters, there is a y such that, for **every** address j,

      E(j,y) iff E(j,x) and Sat(u,1,prepend(j,I)).

* Any x and y belong to a common transitive z. Thus E(x,z) and E(y,z) hold,
  and E(j,t) and E(t,z) imply E(j,z) for every j and t.
* For each x there is a y with E(j,y) iff there is a t with E(j,t) and E(t,x),
  for every j.

In all three existence conclusions the output address may be taken above any
given internal lower bound. Addresses can name the same object. Transitive
containment permits other elements in z. Exact unordered pairing would require
a suitable notion of equality.

All these properties hold **simultaneously**. The quantifiers over u, x, I
and j follow the choice of P. N, s, the codes and the parameter arrays can be
nonstandard. One bound M is chosen to accommodate the existential formulas
used in the proof. The result gives no single P for unbounded formula codes.

## Why one temporary record suffices

The previous [selection theorem](RAW.md) locks the signs of all legal requests
on a growing list of names. A record stores a formula together with its
parameter tuple. Its answers are protected only below a cutoff. The new proof
uses the cutoff locally and transfers a sentence involving only old parameters.

1. [ClauseWitness](Cardinals/Triples/ClauseWitness.lean) schedules signed
   binder instances. A rejected instance has a uniform bound on all attempts.
   A sufficiently large realization carrying the parent sign supplies a
   witness via [ClauseExtract](Cardinals/Triples/ClauseExtract.lean), contradicting
   that bound. The converse uses incompatibility on one common realization.
   [ClauseTruth](Cardinals/Triples/ClauseTruth.lean) combines both quantifiers
   with the Boolean clauses, canonical binary probes and numeral readings.
2. Pick arbitrary x and I in the resulting structure. There is an internal
   stage containing x and every address read from I. Every array entry is
   bounded by the array code. [Realized.active](Cardinals/Triples/ClauseClosure.lean)
   recovers a reference v at that stage. All its decisions can be realized
   together at arbitrarily high and long trials.
3. [Active.forces_separation](Cardinals/Triples/ClauseTransfer.lean) applies
   [Active.extend](Cardinals/Triples/RawExtend.lean) once. The new record stores
   the conjunction of E(j,x) with u(j,I). Run the witness construction again
   starting with this record and the locked reference. In this auxiliary
   structure the new address a separates x exactly. A positive reading forces
   the conjunction. Conversely x is below the cutoff, and
   [descent](Cardinals/Triples/ClauseDescent.lean) puts every member j of x
   below it too, including names added long after a. This makes the reading
   exact by [ClauseRecord](Cardinals/Triples/ClauseRecord.lean).
4. The sentence saying that such an a exists has only x and I as parameters.
   [ClauseExpress](Cardinals/Triples/ClauseExpress.lean) calculates its meaning.
   [ClauseDual](Cardinals/Triples/ClauseDual.lean) and
   [ClausePadding](Cardinals/Triples/ClausePadding.lean) use arithmetic
   induction on codes for negation and unused bound slots. In particular
   the candidate output variable cannot alter the matrix being separated.
5. This existential sentence already had a sign in v. The auxiliary structure
   agrees with v, so v has its positive sign. The original structure agrees
   with v too. Its own quantifier clause supplies the desired y. The two
   structures need agree only on old requests, and their witnesses may differ.
   [ClauseUniform](Cardinals/Triples/ClauseUniform.lean) uses arithmetic
   collection to bound the costs of all these existential formulas together.
6. For transitive containment use a temporary record of truth. Its members
   are exactly the addresses below its cutoff on each common realization.
   They include all old names and are closed under predecessors by descent.
   Transfer the existential statement for two old names by the same argument.
   [Union](Cardinals/Triples/ClauseUnion.lean) follows by separating the
   elements of elements of x inside a transitive set containing x.

This bypasses a growing record list for these conclusions. A permanent
history can still be useful for several simultaneous readings and their
cutoffs. [fragment_with_history](Cardinals/Triples/ClauseLower.lean) retains
all the above conclusions with any prescribed legal history. For its i-th
output, membership implies the stored formula everywhere. The converse
holds for earlier addresses and all their members.
[script_in_model](Cardinals/Triples/ClauseResult.lean) also handles an internal
list mixing these readings with exact separations at specified addresses.

## Limits and next proof obligations

Tag 0 is a supplied arithmetic test on numeral names. It has no general
equality law. E is a predecessor relation on names. The theorem does not
identify the raw structure with a model of set theory. In particular, empty
object, separation and unions alone do not establish extensionality,
foundation, infinity, power set or replacement.

The [subsequent proof](POWER.md) supplies one row containing representatives
of all subrows at once. It also builds the quotient using invariant subrows
and proves the basic set axioms including Infinity. The arithmetic reflection
problem remains open. See [the current handoff](HANDOFF.md).

## Check

Use the pinned setup in [README](README.md#run-it). Run `bash check.sh` for the
aggregate build, examples and audit. Run `bash check-clauses.sh --replay` for
the new modules, axiom check and kernel replay. The audit accepts only
`propext`, `Classical.choice` and `Quot.sound`.
