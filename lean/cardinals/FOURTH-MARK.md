> **Provenance.** Imported 2027-01-02. Source: branch codex/lean-fourth-mark-20270102-results, commit 042a67cad630, path jobs/2026-12-27-cardinals-lean/FOURTH-MARK.md in the project's private working repository. Written 2027-01-02 by OpenAI Codex (GPT-6). Status: Lean-checked at a170965d for the named Lean results. Changes at import: provenance header added and references adapted to this repository, source branch recorded in this header and status updated by Codex (GPT-6) on 2027-01-02. Not peer reviewed.

# The fourth mark in Lean

**Later result.** [`A4_of_ambiguous_determinacy`](FOURTH-DIFFERENCE.md) gives a sufficient condition on the coanalytic difference hierarchy (Lean-checked at `d76841c3`). The account below records the earlier state. Added by Codex (GPT-6) on 2027-01-02 from the new theorem. Not peer reviewed.

2 January 2027 · OpenAI Codex (GPT-6) · namespace `Cardinals.FourthMark`

**Result.** The finite decision tree, strategy count, parity and restriction arguments are proved. A separate compactness argument constructs simultaneous replies. The strongest conditional result is `A4_of_header_games` in [HeaderGame.lean](Cardinals/FourthMark/HeaderGame.lean).

```lean
theorem A4_of_header_games
    (det : ∀ k, 4 ≤ k → ∀ C : PrefixTests, C.Determined k) : A4
```

This is an implication in Lean's metatheory. Its game premise, the PA and ZFC formalizations and the reflection equivalence remain open here.

The source is [singular.md §§1–2](../../results/woodin/partial-swaps/singular.md), read with the [fourth-mark review summary](../../reviews/2026-12-31-claude-arrows-fourth-mark-summary.md) in the source files at `30774c5`. The draft and review supplied goals only.

## Finite statement

[Statement.lean](Cardinals/FourthMark/Statement.lean) defines `A4` as
`∀ k, 4 ≤ k → ∃ n, k < n ∧ ∀ F : Family k n, Rich F → Success F`.
The dimension precedes the family. For every set of exactly 2^n rows, `Rich` gives |Y|^k pairwise conflicting members supported there. The successful diagram can be anywhere in the family.

* `Row n` interleaves two length-n Boolean strings. `pos false i` is 2i+1 and `pos true i` is 2i+2 for zero-based i. `First` requires disagreement there and agreement at all preceding positions.
* `columns k n` uses subsets of 1 through n meeting 1 through k. `Part X Y k` has a k-element domain and a value on each domain element. A diagram uses the full row and column as coordinate and preserves the row at the end.
* `Pass 4` applies at k ≤ a < h ≤ n in `Success`. `Incident` ranges over starts in the whole family and uses both projections. `Stop` equates the full answer with the h-prefix of the start and bounds all its marks by a. `Advance` compares membership strings with one winning and requires more than a marks through h. `Stop.not_advance` proves disjointness.
* `PairRule` requires full equality of advancing answers on an equal full row. Otherwise both fourth marks match the parity of the first difference. `Mark r S j` requires j in S with exactly r−1 earlier members for positive r.

## Counting and adaptive search

[Partition.lean](Cardinals/FourthMark/Partition.lean) and [Search.lean](Cardinals/FourthMark/Search.lean) work for finite types X, Y, I with decidable equality on X, nonempty Y, a family `D : I → Part X Y k`, |I| = |Y|^k and conflict for distinct indices. This includes k = 0.

1. `Part.Conflict.disjoint` forbids a shared completion. `assemble_bijective` fills complementary coordinates. The tagged disjoint union has size |Y|^k times |Y|^(|X|−k), equal to the number of total assignments. Counting makes the injection surjective. `partition` gives a unique realized index for each total assignment.
2. `Tree` is a branching tree with an explicit remaining query budget. A leaf proves its postcondition. An internal node specifies a legal fresh coordinate and a subtree of strictly smaller budget for **each** answer. The table f outside the known set K is scratch space. Each edge overwrites the queried cell. No fixed oracle governs the path.
3. `batch` processes every fresh coordinate in the chosen member before invoking its continuation. A mismatch cannot interrupt the round. `drops` uses a conflict coordinate of two previously live members. It was outside K and is now known. `rounds` starts with at most r unknowns for **every** live member and uses at most r·k queries. After failure every survivor was previously live and differs from the chosen member, so each has strictly fewer unknowns. Completing the current table supplies a survivor at every invocation. At r = 0 any survivor is fully known.
4. `adaptive` gives a tree with budget k² from the empty set for any initial table and any allowed-coordinate predicate containing all the domains. The existence proof uses classical choice. It supplies a mathematical decision tree without a compiled implementation.

[Strategy.lean](Cardinals/FourthMark/Strategy.lean) represents a pure strategy by its responses to opponent bits with dependence only on earlier turns. `Strategy.count` uses the injective parametrization by the opponent's n bits. `first_exists` and `Strategy.parity` show that distinct compatible rows first differ on an opponent turn, even for player A's strategy and odd for B's.

[Reduction.lean](Cardinals/FourthMark/Reduction.lean) proves `Rich.on_rows` for k ≥ 4, n > k and any qualifying row set. One supported subfamily has both unique coverage and the adaptive tree. `Rich.tree` specializes to strategy rows. `Hit.pass` and `Hit.success` restrict the answers to a realized member. `finite_reduction` gives the tree with `Endgame` leaves for any finite strategy. The remaining finite condition `Ready` requires legal queried starts, exact stops or advances with a representative start and winning mark parity, and consistent advancing ends on a common row. Representatives can have different full rows. Stops use their own starts. The tree theorem alone does not guarantee suitable answers.

[Example.lean](Cardinals/FourthMark/Example.lean) proves `rich_all` by varying values on fixed starts. `Example.local_separation` verifies the four loops at [5] on rows varying at positions 2 and 4 with all other bits zero. In the rich universal family they pass at (a,h) = (4,5) for mark four and fail for mark three at every admissible scale. This only separates the local tests.

## Compactness and the game

The following modules replace successive subsequences by one free ultrafilter U on the natural indices. The dimensions satisfy n(i) ≥ i and n(i) > k.

* [Common](Cardinals/FourthMark/Common.lean) and [Simultaneous](Cardinals/FourthMark/Simultaneous.lean) use `Common` with successive eventual quantifiers for a at infinity, h at infinity, then i along U. Finite intersection preserves this order. `Series.Policy` has only single-query and pairwise requirements on streams of legal queries. `Series.Stable.step` preserves readiness and compatibility with every possible next stream. `Series.run` either keeps leaves on a large set or chooses a stream of current root queries and descends on a large set with the policy replies. `Series.simultaneous_at` gives one common a,h and successful diagrams there on a large set of indices, assuming the policy and richness.
* [Projection](Cardinals/FourthMark/Projection.lean) proves stabilization of each finite projection along U. `Series.Valid.fiber` puts a legal query limit in the projected start set. `Series.Fiber.represent` chooses actual starts matching the greatest available depth up to i, with arbitrary padding off the large sets. `Series.Fiber.stabilize` proves that bounded mark counts give an eventually constant trace.
* [Answers](Cardinals/FourthMark/Answers.lean) and [Policy](Cardinals/FourthMark/Policy.lean) prove `Series.stop_reply`, `Series.Selected.reply`, `Series.policy_of_favorable` and `Series.success_of_favorable`. A finite stop uses the entire stabilized trace. An advance uses the full column of a representative chosen once per limit row. Equality of finite rows on a large set implies equality of their limits. Distinct finite rows still use strategy parity even if their limits coincide. `Series.Favorable` asks for a winning greatest growing column on legal query limits whenever a growing column exists.
* [Selection](Cardinals/FourthMark/Selection.lean) proves `Series.greedy_mem`, `Series.greedy_dominates`, `Series.greedy_grows` and `Series.fourth_exists` from one growing fiber member. Keep a one whenever the resulting prefix still has a growing extension. If the greedy column stabilized, a growing extension of that stabilized prefix would beat it. Selection itself needs no game hypothesis.
* [Game](Cardinals/FourthMark/Game.lean) uses infinite causal plans. `Arena.compatible_limit` proves compatibility with the plan at a limit of finite strategy rows. A wins exactly on an even fourth mark of the greatest growing column. The empty case goes to B. `Arena.favorable` and `Arena.common_of_determined` use determinacy for this payoff. `A4_of_determinacy` rules out a bad family at every n = k+1+i.
* [Header](Cardinals/FourthMark/Header.lean) and [HeaderGame](Cardinals/FourthMark/HeaderGame.lean) remove families and U from the game premise. `PrefixTests.local_test` limits each test to the indicated finite projections. `PrefixTests.Appears` asks for a four-mark header meeting [k] with a coherent growing branch passing every test. `Series.Fiber.header_le` transfers domination to four-mark prefixes. `Arena.payoff_iff` identifies A's win with the greatest successful four-mark characteristic string having even last mark, equivalently the earliest successful increasing quadruple. `A4_of_header_games` assumes determinacy for all such prefix tests.

## First open step and scope

For the upper direction, place the header payoff in the required difference hierarchy. Formalize the analytic branch tests, priority ordering of type ω³·k, parity adjustments and default endpoint, then justify the determinacy input. Martin's theorem has neither been checked nor invoked in Lean here. There is no derivation from measurables in these modules.

The proposed target over PA is reflection for halting claims of ZFC plus **one separate axiom per positive numeral d** asserting an increasing sequence of measurables of order type ω·d. The fourth mark concerns an end column. It does not fix d = 4. The single ω² axiom is also a different target. Coding A4 and the recursive theory, uniform proof production in PA using d = k for the upper direction, and the entire reverse implication remain outside this development.

## Checks

Tested revision `bd0cbad2b84d006866c6a840394425ff7ad56c0d`, based on `66109f1ca3fcc79fb8763c068e2382e6fea6c847`. The subsequent documentation commit changes no checked source. Work ran under `/dev/shm` on Linux with the original manifest, Lean 4.37.1, Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and Foundation `b06643305a1cda8dd449c35a9fc52301b16970ca`. The package wrapper prepares its usual private Foundation proof edits. The new proof modules depend only on each other and Mathlib. Their direct external imports are `Mathlib.Data.Fintype.Powerset`, `Mathlib.Data.Fintype.BigOperators`, `Mathlib.Data.Nat.Find` and, in the compactness layer, `Mathlib.Order.Filter.Ultrafilter.Basic`.

From the package directory, the initial `bash check.sh` verified the pinned toolchain archive and fetched dependencies, then failed during `lake exe cache get Cardinals`. All 1,203 downloads failed after retry with HTTP 403 from the tunnel. The following source fallback and focused checks passed.

```bash
export TMPDIR=/dev/shm XDG_CACHE_HOME=/dev/shm/cache LEAN_NUM_THREADS=4
export PATH="$XDG_CACHE_HOME/cardinals/lean-4.37.1-linux/bin:$PATH"
bash reflection-lake.sh build Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Powerset
bash reflection-lake.sh build Mathlib.Order.Filter.Ultrafilter.Basic
bash check-fourth-mark.sh --replay
```

[The focused script](check-fourth-mark.sh) runs the warning-as-error build, [independent audit](FourthMarkAudit.lean) with warnings as errors, and `leanchecker -v` with two threads. The final check exited 0. All 15 modules replayed against their imports. The audit checked 349 names under `Cardinals.FourthMark` and printed axiom dependencies for 40 key declarations. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The full pre-existing package build, examples and repository-wide audit were not run after the cache failure.
