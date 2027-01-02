# Deletion implies unique normal forms

> Provenance: imported 2027-01-02 into the public repository.
> Source: the project's private working repository, branch codex/deletion-unf-20270102-results, commit 20a0c9cf67b1, path jobs/2026-12-27-cardinals-lean/DELETION.md
> Written: 2027-01-02 by OpenAI Codex (GPT-6).
> Status: draft. Verification in the original text is reported by the source.
> Changes at import: provenance header added and references adapted to this repository by Codex (GPT-6). Not peer reviewed.
> Depends on: the package pins and the modules named below.

2 January 2027 · OpenAI Codex (GPT-6) · Branch `codex/deletion-unf-20270102-results`

[Reduction.lean](Cardinals/Deletion/Reduction.lean) proves the implication for
**standard natural numbers**. All names below are in `Cardinals.Deletion`.
The package root and existing checks are unchanged.

* `D_to_UNF : D → UNF` gives the full finite jump principle.
* `D_to_strong` gives, for every positive `n`, a finite system `J` satisfying
  `J.Strong n ∧ Exactly n J.Root`. It has **exactly** `n` roots, every
  critical point is strictly below the domain end, and `J.B f = f` for
  every label. Thus endpoints distinguish labels even after pruning.
* `Family.finiteReduction` takes just `Family.Valid S N` and
  `Family.Survives S N r k`. Every output point and label is at most `N`.
  There are at least `(r+1)/2` roots and exactly
  `(r + 2 - (S.depth k % 2)) / 2`, with integer division.
  Requesting `2*n-1` rounds gives the preceding result for either starting parity.
* `infinite_to_D` and `infinite_to_UNF` start from **one** family on all
  naturals satisfying the identity and first-round supply at every positive index.
  `D_to_weakChain` and `weakChain_to_UNF` also isolate the weaker chain
  principle from the source. No converse is used.

## Statements and dependencies

The source references here are the supplied copies from the public
large-cardinals repository at `69f38ab`. For the statements see
[Deletion, The finite statement and Variants](../../principles/deletion.md),
[UNF, The finite statement](../../principles/unf.md) and
[Normal-forms.md §1](../../results/unf/copying-jumps/Normal-forms.md#1-complete-statement).

### Input

[Family.lean](Cardinals/Deletion/Family.lean) follows
[The finite question](../../results/unf/increasing-lists/README.md#the-finite-question)
and [From one infinite family to finite rounds](../../results/unf/increasing-lists/README.md#from-one-infinite-family-to-finite-rounds).
Rows are strictly sorted lists of naturals below their index. The length
is `d`. The entry at `d` is the index, and the tail is `c`.
`scan_spec`, `Family.before` and `Family.Ordered.missing` identify `c`
as the least missing natural, including on the empty list. The row law
quantifies independently over both inputs strictly below the length.

Round zero contains precisely the positive indices through `N`. At round
`r+1` the candidate must survive round `r`, and for **each** `0 ≤ a ≤ k`
some witness surviving that same round `r` must have size `k` and
membership equivalent to `i < a` for every `i ≤ k`. There is no updating
of the lists. `finitePrefix` proves survival at any fixed positive index
for any fixed number of rounds by taking a common finite bound over the
requests and retaining the candidate itself.

[Finite.lean](Cardinals/Deletion/Finite.lean) proves that agreement through
`N` transfers both validity and survival (`Family.Valid.transfer` and
`Family.transfer`). `D_iff_finite` replaces the padded family by an actual
`Fin (N+1) → List Nat` table with the decidable `Family.Accept` test.
`Family.test_iff` justifies bounding witness searches.

### Output and pruning

[Jumps.lean](Cardinals/Deletion/Jumps.lean) uses bounded subsets of naturals
for the finite chain and for labels. The chain inherits the usual order,
so restriction can leave gaps. Input prefixes include their last point.
`System.Jump` allows the critical point to equal that last point. Different
labels may act identically. `System.Product` guards the padded multiplication
by label membership and exactly `B g < A f`. `System.product_iff` and
`System.product_unique` give its domain and functionality. `System.Laws`
includes all three parameter equations, the entire point square, left
cancellation, low fixation and guarded distributivity.
`System.Laws.domains` and `System.Laws.triple` verify the nested applications
and products are defined. `System.Witness` also requires unique reachable
roots for every point, an increasing enumeration of at least the requested
number of roots, and supply for every smaller chain point at consecutive roots.

[Prune.lean](Cardinals/Deletion/Prune.lean) and
[Components.lean](Cardinals/Deletion/Components.lean) prove
[Reference statement and pruning](../../results/unf/increasing-lists/squares.md#reference-statement-and-pruning).
`System.prune_components` takes the laws, marks on the chain, separation in
the undirected jump graph, a lower bound on their count and consecutive
supply. `System.apart_iff` equates separation with the existence of an
invariant distinguishing the marks. `System.prune` uses such an invariant
directly. Both identify the entire root predicate with the marks.

The inductive closure `System.Keep` starts with the marks. It activates
all labels with retained critical point and domain end and strict inequality
between them, adding evaluations on retained inputs. In `System.cut_laws`
both parameters of a product are themselves retained evaluations, and
the endpoint is an evaluation at the last input. This gives product closure
without a separate label iteration. `System.Keep.descend` gives a path
to a mark using only retained labels. An undo from a mark would reach a
strictly smaller mark of the same color. `System.cut_roots` excludes this.
The converse facts `System.unique_iff` and `System.Unique.root_iff_min`
characterize uniqueness by separated roots and identify component minima.

### Construction and count

The finite proof follows [How deletion produces unique normal forms](../../results/unf/increasing-lists/README.md#how-deletion-produces-unique-normal-forms).

1. [Rows.lean](Cardinals/Deletion/Rows.lean) derives strict increase through
   the peak, fixation below the gap and peak uniqueness for active rows.
   `Family.Trace.good` derives goodness for requests `a < k`. The final
   request `a = k` stays in D and need not give a good row.
2. [Transport.lean](Cardinals/Deletion/Transport.lean) proves
   `Family.Valid.transport_c`, `transport_d`, `transport_good` and
   `transport_depth` in that namespace. The domain proof treats inactive
   inner rows separately. No goodness is required to transport depth.
3. [Even.lean](Cardinals/Deletion/Even.lean) proves `Family.Valid.laws`
   and `Family.Valid.invariant` for good rows with even domain depth.
   Proper evaluations preserve depth. Terminal evaluations add one to
   even depth and thus preserve its quotient by two. Products are proper
   evaluations, so cancellation follows directly from strict increase.
4. [Chain.lean](Cardinals/Deletion/Chain.lean) proves `Family.next` by
   maximizing over previous survivors of size `k`. The empty trace and
   positivity force strict growth. `Family.extract` gives a chain of
   `r+1` positive indices, with `Family.Chain.heights` increasing by one
   at every step. The weaker `Family.Step` requires only traces for
   `a < k` up through the next endpoint, without survival of their witnesses.
5. [Reduction.lean](Cardinals/Deletion/Reduction.lean) proves
   `Family.Chain.enumerate`, `Family.Chain.separates`, `Family.Chain.supply`
   and `Family.Chain.prune`. For any ordered pair of even-depth marks the
   intermediate successor of the first lies strictly below the second.
   It bounds all the required endpoints. The enumeration takes indices
   `2*i + (starting depth % 2)` and exhausts exactly the marks.

### Independent finite checks

[Example.lean](Cardinals/Deletion/Example.lean) checks
[A small sharp example](../../results/unf/increasing-lists/README.md#a-small-sharp-example)
by kernel reduction. `Example.valid` and `Example.rounds` verify the identity
and the successive sets {1, 3}, {1} and ∅. `Example.twoRoots` applies the
general extraction to this table. [Sharp.lean](Cardinals/Deletion/Sharp.lean)
proves [Sharp second round and termination](../../results/unf/increasing-lists/README.md#sharp-second-round-and-termination).
`Family.growth` bounds every survivor by `2^r * (k+1) ≤ N+1`.
`Family.twoRounds_iff` proves that two rounds are possible exactly for
`N ≥ 10`. The lower bound counts the entire trace supply and the disjoint
proper entries of an empty-trace witness, using domain transport.

## Scope and source audit

I found no remaining gap in either finite implication or the finite
restriction argument. The error discussed in the
[Deletion and JI review, Points that stand §1](../../reviews/2026-12-31-claude-deletion-ji-upper-vopenka-summary.md)
concerns a separate short-domain argument. The repair in
[upper.md, The short-domain cutoff](../../results/unf/increasing-lists/upper.md#the-short-domain-cutoff)
is outside this proof. The construction starts downstream of the
[upper argument's infinite-family goal](../../results/unf/increasing-lists/upper.md).
It also needs neither the magma translations in squares.md nor the
[repair of cancellation in injectivity.md](../../results/unf/increasing-lists/injectivity.md#repair-a-failure-of-cancellation).

There is no proof here of D, of UNF unconditionally, or of an internal
PA sequent. The latter would require arithmetizing the witnesses,
finite closure, proof of the reduction and its relation to the chosen PA
sentences. The stronger endpoint property is relevant to
[What changes the lower bound and Dependencies and verification](../../results/supercompact/increasing-lists-lower-bound/README.md).
The interpretations, proof transformations and reflection conclusions
discussed there and in the [lower-bound review, Status](../../reviews/2026-12-31-claude-deletion-lower-supercompact-summary.md#status)
remain outside this development. No large-cardinal hypothesis enters these Lean proofs.

## Verification

Base `75cf085049f1f792d66141293d82e6530f0766d9`. Verified code and check
revision `3c4eb67eb165198909aaf67b76dc6511341caa2d`. Run from this package
with the pinned toolchain on PATH or installed in the cache used by
[check.sh](check.sh).

```bash
bash check-deletion.sh
bash check-deletion.sh --replay
```

Lean 4.37.1, release checksum verified as in check.sh. Lake materialized the
manifest sources including Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
and Foundation `b06643305a1cda8dd449c35a9fc52301b16970ca`. The new modules
depend only on Lean's Init and one another. The audit imports Lean for
metaprogramming. No Mathlib cache or Foundation compilation is needed.
[check-deletion.sh](check-deletion.sh) uses the unchanged
[reflection wrapper](reflection-lake.sh) for all three stages.

The replay run passed the focused warning-as-error build (26 jobs),
[DeletionAudit.lean](DeletionAudit.lean) with warnings as errors (286
namespace declarations, 29 explicit `#print axioms` checks, only
`propext`, `Classical.choice` and `Quot.sound` allowed), and
`leanchecker -v` on all 12 new modules. The full package build and
unrelated checks were outside the focused run.
