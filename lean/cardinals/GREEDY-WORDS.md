> **Provenance.** Imported 2027-01-02. Source: branch codex/lean-gw-20270102-results, commit 303f5abd8de0, path jobs/2026-12-27-cardinals-lean/GREEDY-WORDS.md in the project's private working repository. Written 2027-01-02 by OpenAI Codex (GPT-6). Status: Lean-checked at a170965d for the named Lean results. Changes at import: provenance header added and references adapted to this repository, source branch recorded in this header and status updated by Codex (GPT-6) on 2027-01-02. Not peer reviewed.

# Greedy Words · finite thinning and conditional upper bound

**Later result.** [`gw_of_vopenka`](GW-CARDINALS.md) gives rank embeddings and a bounded witness from Vopěnka families (Lean-checked at `d76841c3`). The account below records the earlier state. Added by Codex (GPT-6) on 2027-01-02 from the new theorem. Not peer reviewed.

2 January 2027 UTC · OpenAI Codex (GPT-6)

Base `66109f1ca3fcc79fb8763c068e2382e6fea6c847`. Checked proof and script revision
`a76e06a7917d0fbd75c784f6742fae72cbd5ee85`.
This note accompanies the same Lean sources.

The sources are the [draft, §§1–4](../../results/unf/copying-jumps/Vopenka-greedy-words.md)
and the [review summary](../../reviews/2026-12-31-claude-gw-vopenka-bounds-summary.md)
in the source files at `30774c5`. The formalization is independent of the
older Cardinals developments. Import `Cardinals.GreedyWords.Size` and, for the list algorithm,
`Cardinals.GreedyWords.ListScan`. All names below are in `Cardinals.GreedyWords`.

**Finite result.** For any positive interval count, `numbered_iff` equates existence
of a witness with existence on an alphabet `Fin k` satisfying the explicit §3 bound.
This is unconditional. It does not assert existence for every input.

**Conditional result.** [Size.lean](Cardinals/GreedyWords/Size.lean) proves

```lean
SequenceEmbeddings.numbered
    {α : Type u} [LinearOrder α] {m d : ℕ} [WellFoundedLT α] {B : Layout α m}
    (h : SequenceEmbeddings B) (size : Sizes α) (hm : 0 < m) (P : Test d) (n : ℕ) :
    ∃ k ≤ bound m d n, Numbered m n P k
```

The alphabet of the conclusion is in universe zero for every ambient universe.
`gw_of_sequences` gives `GW.{0} m`, and `gw_two_of_sequences` gives `GW₂.{0}`.
`gw_all_of_sequences` assumes a suitable ambient order for each positive m.
No Vopěnka implication or consistency comparison has been formalized here.

## Finite statement and scan

[Principle.lean](Cardinals/GreedyWords/Principle.lean) defines `GW`, `GW₂`, `GWAll`,
`Solves`, `Witness`, `Run`, `Jump` and `Moves`. A `Test d` carries the proof of
2 ≤ d and a list of arbitrary finite sets of ordered pairs of positions. GW
quantifies over all tests and all n ≥ 2. GWAll ranges over m > 0.
A monotone color into `Fin m` and a least letter of each color describe consecutive
nonempty intervals. A witness uses a finite set L of ordered labels. The entire
graph, dictionary, and final stage live on L. Only indices through n and designated
rows with i < j < n are constrained. Extra dictionary words over L are allowed.

The stage fields require all minima, strictly rising interval maxima, nesting,
and closure at the next stage under defined products and all letters of the
original representatives. For each interval and i < j < n, the name is in
stage j+1. The domain tested is **all** of stage n−1 through the j-th maximum.
The row lands in stage n, fixes the letters strictly below the i-th maximum
and sends the two maxima past the j-th one in the required order and interval.
Every coordinate follows the row, with one permitted exception at index zero.
It may instead be any unchanged member of stage i−1, empty for i = 0.
The kept test is an iff. Only d coordinates move.

* [Table.lean](Cardinals/GreedyWords/Table.lean) uses `Lex (Fin d → α)`.
  `earlier` exposes the first difference and `wordWF` minimizes coordinates
  successively. A position `some i` denotes coordinate i, indexed from zero.
  Position `none` reads the product of the last two coordinates afresh on
  **each** word. `Test.hit` requires a common present letter at every pair.
  Two absent products fail that pair. Repeated positions and empty patterns work
  without additional assumptions.
* [Scan.lean](Cardinals/GreedyWords/Scan.lean) defines `Scan.kept` by well-founded
  recursion on earlier words. `Scan.step`, `Scan.kept_iff`, `Scan.first` and
  `Scan.first_iff` characterize self-assignment and assignment to the least
  earlier kept blocker. No equivalence-relation assumptions on matching are used.
* [ListScan.lean](Cardinals/GreedyWords/ListScan.lean) verifies a separate
  left-to-right implementation. `visit` searches the kept list with `find?`,
  appending only on failure. `Test.equalPresent_iff` and `Test.compareWords_iff`
  justify its Boolean test. `Test.scan_eq_visit` identifies the entire output on
  the sorted dictionary with the pairs from `Scan.rep`.

## Restriction and the bound

`Scan.restrict` allows a changed test agreeing on retained pairs. A subdictionary
closed under the old representative keeps exactly the same assignments and
decisions. `Scan.shrink_sub` and `Scan.shrink_closed` suffice for the union of
any selected words and their original representatives. Each representative
is already kept. `cut_some` characterizes the induced graph by all three
endpoints. `Laws.cut` transfers strict increase, both bounds and the copying
iff. `cut_eq` handles missing outputs as well as present ones.
`Test.read_cut`, `Test.hit_cut` and `Test.restrict` apply when all present
readings of saved words are retained.

[Extract.lean](Cardinals/GreedyWords/Extract.lean) proves `Jump.transfer`.
It verifies both words are in the reduced final power before transferring
kept status. `Run.extract` works even with an infinite ambient dictionary.
It takes the final power and its representatives, retains the final letters
and every present reading of those words, and cuts to exactly that alphabet.
Peripheral letters need never join a stage.

[Grow.lean](Cardinals/GreedyWords/Grow.lean) defines `stageBound` and `bound`.
Writing sᵢ for `stageBound m d n i`, the checked bounds are

```text
s₀     = 2m
sᵢ₊₁   = sᵢ + m + sᵢ² + d sᵢᵈ + mi + mn² sᵢ
bound  = sₙ + 2(d+1) sₙᵈ
```

[Thin.lean](Cardinals/GreedyWords/Thin.lean) intersects each generated stage
with the old one. The proof budgets every indexed row image at each step,
even unused indices. At the last step, the original jumps guarantee that
the required images survive intersection. `card_grow` counts the finite
products and images, `thin_card` bounds each stage, `Run.thin` verifies
all clauses, and `Run.bounded` constructs the bounded witness with the
original maxima and designated rows. `thinning` gives the existence equivalence.

[Transport.lean](Cardinals/GreedyWords/Transport.lean) proves `Scan.transport`
and `Test.lift_hit`. [Number.lean](Cardinals/GreedyWords/Number.lean) then
uses the increasing enumeration of L in `Witness.number` to realize the
same size on `Fin L.card`. This also transports the first-coordinate exception.
`Numbered` uses the full alphabet of that finite type. `numbered_iff` gives
the bounded formulation for the ordinary universe-zero statement.

## How the conditional extraction works

The external inputs are a well-order with a `Layout` and the following two properties.

1. `Sizes` gives injections of pairs into the order and of the power set
   of each closed prefix square into the order. Every function on a closed
   prefix has a strict upper bound in the order.
2. [Predicate.lean](Cardinals/GreedyWords/Predicate.lean) defines `SequenceEmbeddings`.
   For an interval c, any predicate H on finite lists of letters, and any
   l in c, there is p > l in c. For **every** q > p in c there is a map
   strictly increasing through q, fixing everything below p, with q < f(p)
   and color of f(q) at most c. For every list of letters at most q,
   H holds iff it holds after mapping f. Values beyond q are unused.
   Only the restriction of H below the interval's upper cut is consulted.

`Sizes.room` encodes graphs to obtain an enumeration. In
[Ambient.lean](Cardinals/GreedyWords/Ambient.lean), `Room.strict` and
`Room.below` supply fresh names above both domain and range.
`Room.permanent` proves that admission by recursion agrees with checking
copying in the final table. `Room.laws` and `Room.rich` give a lawful table
containing every increasing closed-prefix map that copies its triples.

`SequenceEmbeddings.expand` realizes the ternary graph and a finite family
of d-ary relations using one list predicate. Triples have length three.
Each d-tuple gets padding of length four plus the relation index. The padding
value may move. `Coding.triple` and `Coding.word` recover the intended tests.
[Upper.lean](Cardinals/GreedyWords/Upper.lean) uses the kept relation on
the entire power and its sections for **all** previous letters. `fixed_front`
pads coordinate zero with q before invoking a section. Thus a parameter
above the prefix need never be mapped. `Embeddings.supply` gets whole-prefix
rows with the required invariance.

[Stages.lean](Cardinals/GreedyWords/Stages.lean) constructs finite stages by
recursion. `Supply.levels` proves that each step uses only earlier history.
Names for second index j enter the provisional stage j+1 before its maxima
are chosen. Images of earlier jumps are included as well. `Supply.run`
restricts whole-prefix actions to the late domain, including small letters
introduced after j. `from_prefixes` applies thinning and extraction.
`Embeddings.numbered` and `SequenceEmbeddings.numbered` finish the two
conditional versions.

## Checks and limitations

From this package directory, use the checked-in Lean 4.37.1 toolchain and
manifest. Mathlib is `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and
Foundation is `b06643305a1cda8dd449c35a9fc52301b16970ca`. The new proofs
use targeted Mathlib imports and no Foundation modules. The project wrapper
and pins are unchanged. See the [build notes](REFLECTION.md#building).

```bash
bash check.sh
# With pinned dependencies present, this also works directly from source.
LEAN_NUM_THREADS=4 bash check-greedy-words.sh --replay
python3 -B ../../results/unf/copying-jumps/Vopenka-checks.py
```

The toolchain digest passed. The cache phase of `check.sh` failed with
curl 56, HTTP 403 on all 1,203 downloads. The focused source fallback
passed. [check-greedy-words.sh](check-greedy-words.sh) runs the wrapper's
`--wfail build`, Lean with `-DwarningAsError=true` on
[GreedyWordsAudit.lean](GreedyWordsAudit.lean), and optionally
`leanchecker -v` with two threads. The build reported 1,668 jobs. All 373
namespace declarations passed the transitive axiom check, with only
`propext`, `Classical.choice`, `Quot.sound` permitted. All 43 explicit
`#print axioms` checks passed. Kernel replay succeeded for all 14 new
modules against their imports. The separate Python check reproduced six
jumps, 1,600 words and 1,553 kept. It supplies no Lean premise. The full
legacy build, examples and full-package replay were not run to completion.

**First open step.** Instantiate the ordered carrier with the ordinals below
the top cardinal and the interval cuts with the smaller cardinals. Prove
`Sizes` by inaccessibility, and prove `SequenceEmbeddings` from predicate
extendibility at each cut. This requires the rank coding of lists, source
height and critical-point argument, and a justified Vopěnka-to-extendibility
theorem. Then an internal upper proof still needs formalization in the
target set theory. The finite size recurrence has no verified arithmetic
compiler or internal primitive-recursiveness proof here. The §5 parameter
reset gap and the entire lower argument remain outside these results.
Neither direction of the diagonal consistency comparison follows here as a
formal metamathematical theorem.
