# Greedy Words from Vopěnka families

> Provenance: imported 2027-01-02 into the public repository.
> Source: the project's private working repository, branch codex/gw-cardinals-20270102-results, commit 7aa972b35d5f, path jobs/2026-12-27-cardinals-lean/GW-CARDINALS.md
> Written: 2027-01-02 by OpenAI Codex (GPT-6).
> Status: draft. Verification in the original text is reported by the source.
> Changes at import: provenance header added and references adapted to this repository by Codex (GPT-6). Not peer reviewed.
> Depends on: the package pins and the modules named below.

2 January 2027 UTC · OpenAI Codex (GPT-6) · `codex/gw-cardinals-20270102-results`

Base 303f5ab.
See [the draft, §§1, 3, 4](../../results/unf/copying-jumps/Vopenka-greedy-words.md)
and [the existing finite development](GREEDY-WORDS.md). Import
`Cardinals.GreedyWords.Vopenka`. All names below are relative to
`Cardinals.GreedyWords`.

## What the upper bound says

`gw_of_vopenka` takes a positive m, a sequence κ indexed by Fin m, a proof
that it is strictly increasing and a proof of `Vopenka` at each entry. Its
conclusion is `GW.{0} m`. For every test P and natural n,
`numbered_of_vopenka` gives **∃ k ≤ bound m d n, Numbered m n P k**.
The conclusion uses the actual finite alphabet Fin k, dictionary, table,
stages, and jumps of the supplied development. The ambient cardinal
universe is arbitrary. `gw_all_of_vopenka` assumes such a finite sequence
for each positive m in a common universe. The sequences need no coherence.

[Families.lean](Cardinals/GreedyWords/Families.lean) defines `Vopenka κ`.
It requires Mathlib's `Cardinal.IsInaccessible` and the set-sized family
property in countable first-order languages (symbol types in Type 0).
An arbitrary injective family indexed by the ordinals below κ has two
distinct members with a Mathlib elementary embedding from one to the
other. Each member is a set in Vκ with a structure on its elements.
Distinctness is of the bundled structures. Carriers may repeat. No
definability, order on the embedding direction, or choice of critical
points enters this assumption. Interpretations are external on actual
sets, with finite arities. In particular any version allowing all small
signatures covers the countable signatures used here.

There are three separate statements.

* `gw_of_rank` uses only inaccessibility and `Rank.Extendibility`.
  `gw_all_of_rank` gives its uniform consequence.
* `gw_of_bridge` is explicitly conditional on the forward characterization
  step cited in §4 (Hamkins, [Theorem 8](https://arxiv.org/pdf/1606.03778#page=7),
  or Brooke-Taylor, [Proposition 7](https://arxiv.org/pdf/1003.4707#page=3)).
* `Vopenka.extendibility` supplies that step for the formulations here.
  The proof uses rigid expansions as described below. The converse and
  equivalences among other formulations are outside this development.

## From rank maps to sequences

[RankAction.lean](Cardinals/GreedyWords/RankAction.lean) uses
`Rank.Point A θ`, sets of rank below θ, with actual membership and one
unary relation read from A. `Rank.Map` uses Mathlib's
`FirstOrder.Language.ElementaryEmbedding`. The quantified A is an external
set of ZFSet values. Only its restriction to Vκ can affect any instance,
since both heights are below κ. For every A one p below κ must work for
**all** source heights θ strictly between p and κ. The target height η is
below κ. The map fixes ordinals below p and θ belongs to the image of p.

`Rank.Acts` records both the existence of a source point and its exact
target value. `Rank.empty_iff` and `Rank.doubleton_iff` interpret formulas
at either level using transitivity. This proves `Rank.Acts.ordered` for
Kuratowski pairs at limit source heights, even without a limit assumption
on the target. The target contains every element of each of its points.

[RankCode.lean](Cardinals/GreedyWords/RankCode.lean) combines two marks
by pairing with ∅ and {∅}. `Rank.Reads.split` recovers both iff statements.
`Rank.Extendibility.cofinal` marks the singleton of the requested lower
bound l alongside the original predicate. A limit source above both l
and p forces l to be fixed. If p ≤ l, the critical image cannot contain
the source height. Thus l < p. All later maps for this p still preserve
the original mark. The proof uses no postulated unbounded set of points.

The remaining two tags recognize ordinal values and a set of list codes.
`Rank.code` uses ∅ for nil and a Kuratowski pair of the head ordinal and
tail code for cons. `Rank.code_injective`, `Rank.acts_code` and
`Rank.read_code` handle arbitrary finite lengths, repetitions and the
empty list. `Rank.room` takes θ = q + ω. Cardinal addition keeps this
limit below the cut, even for q arbitrarily high in the interval.

[Cuts.lean](Cardinals/GreedyWords/Cuts.lean) takes letters in Iio λ.ord
for λ the last cardinal. `Cuts.color_eq_iff` identifies each interval as
[lower, upper), starting at zero or the preceding cut. `Cuts.layout`
includes each lower endpoint, including the one for the final interval.
`sizes_Iio` uses the lifted cardinal of the ordinal subtype. The whole
square has that same infinite cardinal. A closed prefix is smaller,
its square remains smaller, and strong limit bounds the power set of
that square. A cofinal image of the prefix would contradict regularity.

[CardinalUpper.lean](Cardinals/GreedyWords/CardinalUpper.lean) proves
`Rank.restrict` and `Cuts.sequences`. Choose p once for the predicate and
l. For each later q in the interval choose a map on V_(q + ω). The
ordinal tag and the target height put every image through q below the
same upper cut, hence below λ even at the top. The order and lower bound
put the critical point in the interval. Totalization outside the prefix
does no work. All tuples through q use the same map, preserving the same
list predicate. The existing `SequenceEmbeddings.expand` handles sections
involving higher fixed letters. `Cuts.gw` calls `gw_of_sequences` and
`Cuts.numbered` calls `SequenceEmbeddings.numbered`.

## Why a family gives the rank jumps

Suppose each candidate p fails at some height q(p) above p.

1. [Rigidity.lean](Cardinals/GreedyWords/Rigidity.lean) proves
   `Rigidity.successor`. At an uncountable successor cardinal μ, points
   admitting a countable ladder from below are stationary. Inject the
   predecessors of each y into the predecessor cardinal of μ. For every
   index a, one value for the image of a occurs stationarily often on
   ladder points y above a. Some common value works for μ many indices.
   Injectivity makes these stationary fibers disjoint (the Ulam matrix).
   Color them with all μ colors. Name the color and each ladder entry
   as unary operations, using the constant ladder at other points.
   An increasing self-map commuting with the operations has a club of
   closure points. At a ladder point in this club, the image ladder has
   supremum at most the original point. Hence the point is fixed.
   Every color occurs at such a point, so every ordinal is fixed.
2. [Caps.lean](Cardinals/GreedyWords/Caps.lean) proves `Caps.exists_caps`.
   Take the first club point z strictly above p closed under q on
   predecessors. This z is unchanged between p and q(p), inclusive.
   Set cap(p) to the initial ordinal of the successor of max(ℵ₀, |z|).
   This rigid ordinal is below κ, above q(p), and monotone in p.
3. `Family.get` uses levels of height cap(i) + i, strictly increasing
   below κ. The countable relation symbols name i, recognize ordinals,
   compare ranks, and identify the domain and operation graphs below
   each cap(p). For each formula of the rank language, another relation
   gives its truth for an assignment at a specified smaller level.
   This is a family of external relations on sets. It requires no truth
   predicate definable within those levels.
4. [FamilyJump.lean](Cardinals/GreedyWords/FamilyJump.lean) proves
   `Family.Action.critical`, `Family.Action.jump` and
   `Family.Action.restrict`. Since i moves, there is a first moved
   ordinal p ≤ i, necessarily moved upwards. If its image is at most
   q(p), the same cap and the same operations occur on both sides.
   Rigidity then fixes p, a contradiction. Restrict at q(p), using rank
   comparison to land in the image level and the truth relations to
   prove elementarity for every formula. This contradicts failure at q(p)
   in [Vopenka.lean](Cardinals/GreedyWords/Vopenka.lean).

## Scope

These are external Lean implications. No existence of large cardinals
is proved. Internalization as a derivation in the target set theory,
the arithmetic compiler for the size bound, the reverse construction
and the diagonal consistency comparison all remain open here.

## Verification

Proof, audit and script revision
da146a0539434f188030e7a54e5e0f72c841544f.
The guide accompanies these same sources. Lean 4.37.1, Mathlib
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and Foundation
`b06643305a1cda8dd449c35a9fc52301b16970ca` use the existing manifest
and [wrapper](reflection-lake.sh). The new modules import only Mathlib
and Greedy Words. No Foundation theorem enters these proofs.

From the package directory with the pinned dependencies available, run

```bash
LEAN_NUM_THREADS=5 bash check-gw-cardinals.sh --replay
LEAN_NUM_THREADS=5 bash check-greedy-words.sh --replay
```

On this Linux worker the toolchain digest passed. The initial
`bash check.sh` cache pass failed on all 1,203 downloads with curl 56,
HTTP 403. I stopped the retry and used the documented focused source
fallback. The full legacy package build, examples and full replay were
outside these checks.

* [check-gw-cardinals.sh](check-gw-cardinals.sh) passed the wrapper's
  `--wfail build` (2,172 jobs). [GWCardinalsAudit.lean](GWCardinalsAudit.lean)
  passed with `-DwarningAsError=true`. The transitive axiom check covered
  612 declarations under Cardinals.GreedyWords in this import closure.
  All 37 explicit `#print axioms` checks passed. Only `propext`,
  `Classical.choice` and `Quot.sound` are allowed. Lean's `leanchecker -v`
  replayed all nine new modules against their imports with two threads.
* The unchanged [check-greedy-words.sh](check-greedy-words.sh) also passed
  on the verified revision, including its 373-declaration audit, 43
  explicit axiom reports and kernel replay of all 14 existing modules.
