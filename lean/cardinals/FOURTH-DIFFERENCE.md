# Four marks at the coanalytic difference level

> Provenance: imported 2027-01-02 into the public repository.
> Source: the project's private working repository, branch codex/fourth-difference-20270102-results, commit 9867cf20a7b1, path jobs/2026-12-27-cardinals-lean/FOURTH-DIFFERENCE.md
> Written: 2027-01-02 by OpenAI Codex (GPT-6).
> Status: draft. Verification in the original text is reported by the source.
> Changes at import: provenance header added and references adapted to this repository by Codex (GPT-6). Not peer reviewed.
> Depends on: the package pins and the modules named below.

2 January 2027 · OpenAI Codex (GPT-6) · namespace `Cardinals.FourthMark`

[DifferenceGame.lean](Cardinals/FourthMark/DifferenceGame.lean) proves the following conditional upper bound in Lean's metatheory. Here `Moves` is `ℕ → Bool`, and the pointclass and game names in the statement are in `DST`.

```lean
theorem A4_of_difference_determinacy
    (det : ∀ k, 4 ≤ k → ∀ P : Moves → Prop, Difference k P → Determined P) : A4
```

**A weaker input suffices.** `A4_of_ambiguous_determinacy` assumes
`∀ k, 4 ≤ k → DST.AmbiguousDet k`. At each such k this asks for determinacy for every binary payoff P for which **both** P and its complement belong to (ω² · (ω · k) + 1)-Π¹₁. All parameters are allowed. There are no restrictions to projected families, headers or prefix tests in these hypotheses.

**One level at a time.** `uniform_height_of_ambiguous` takes just `4 ≤ k` and `DST.AmbiguousDet k`. It gives N > k such that for every n ≥ N and every rich family at (k,n), some diagram in that family passes at k ≤ a < h ≤ N. The diagram and scales can depend on n and the family. Taking n = N gives the fixed-k conclusion. For the proof, a counterexample for each bound k + 1 + i would supply dimensions at least that large. `Arena.determined_of_ambiguous` and `Arena.common_of_determined` give common a,h and passes on an ultrafilter-large set. Intersect with i ≥ h to contradict the chosen counterexample.

The argument follows [singular.md §2](../../results/woodin/partial-swaps/singular.md) and the [fourth-mark review summary](../../reviews/2026-12-31-claude-arrows-fourth-mark-summary.md), building on [FOURTH-MARK.md](FOURTH-MARK.md).

## Closed projection

[ClosedProjection.lean](Cardinals/FourthMark/ClosedProjection.lean) defines `DST.Analytic` by projecting a closed subset of Cantor space × Baire space. `DST.Coanalytic` takes the complement. [DifferenceBounds.lean](Cardinals/FourthMark/DifferenceBounds.lean) proves `DST.closed_iff` and `DST.analytic_iff` for Mathlib's product topology and `IsClosed`. The cylinder condition uses simultaneous finite prefixes. In one direction every neighborhood of a closure point meets the set. In the other, points chosen to agree through n converge coordinatewise.

For fixed C,H,j, the play x is read in its finite projections by `readPlay`. The witness w in `PrefixTests.Certificate` stores the membership of i at 2i and a height g(a) at 2a+1. The decoded column at g(a) must have more than a marks. Growth without this extra witness could disappear in a limit of branches. In `PrefixTests.certificate_closed`, for each a one takes agreement through a depth covering **both** 2a+1 and the actual g(a), with enough bits for the decoded prefix there. This fixes the height and the counted set. The other checks use `local_test`, coherence, the empty zeroth projection and the fixed equality at j.

`PrefixTests.Branch.decode_encode` recovers a coherent trace from its diagonal bits. `PrefixTests.certificate_iff` chooses the growth heights in one direction and reads them off in the other. `PrefixTests.appears_analytic` includes all the static legality conditions, giving the empty test on illegal data.

## Priority and parity

[QuadOrder.lean](Cardinals/FourthMark/QuadOrder.lean) gives the strict order isomorphism `Quad.gapIso`. The inverse sends a legal tuple (a,b,c,d) to
`((a−1,b−a−1,c−b−1),d−c−1)` with first coordinate in `Fin k`. The outer triple is a `DST.Run k`. Each run has an entire final copy of ℕ. [QuadHeader.lean](Cardinals/FourthMark/QuadHeader.lean) proves `Quad.legal` and `Quad.enumerate` in the two directions between tuples and legal four-element headers with specified fourth mark. `Quad.priority_iff` shows that index i ≤ j exactly when the marks at j are `LexLE` those at i. Thus `PrefixTests.first_iff` identifies the original payoff with even fourth mark at a least hit.

[Difference.lean](Cardinals/FourthMark/Difference.lean) uses decreasing coanalytic tests. `DST.Accept` accepts on an odd first failure, assigning a missing failure the odd length. `DST.index_type` and `DST.stage_type` in DifferenceBounds compute the priority order ω³ · k and the test order ω² · (ω · k) + 1. `DST.oddStage_iff` proves that a stage is odd exactly when it immediately follows an even stage. Zero, run starts and the extra top stage are even.

`DST.tests` excludes every analytic hit whose delayed index is at most the current stage. At top it also requires the default proposition. `DST.analytic_union` puts a code for the chosen index in the first witness entry, proving closure under restricted countable unions without a uniform definability assumption. This yields `DST.tests_coanalytic`. `DST.tests_decreasing` proves nesting. `DST.delay_le` preserves and reflects priority, including across runs. `DST.accept_hit` and `DST.accept_miss` give `DST.difference_of_scan`.

For third mark c and last gap n, the fourth mark is c+1+n. Each delay is zero or one. An unused position introduces no new failure.

| Payoff | Delay added to n | When no header succeeds |
| --- | --- | --- |
| `PrefixTests.even_difference` | c mod 2 | Fail at the even top stage and reject |
| `PrefixTests.complement_difference` | (c+1) mod 2 | Pass through top and accept |

`Arena.payoff_difference` transfers both bounds via `Arena.payoff_iff`. For either side, `Plan.read_stream` recovers exactly `Plan.outcome` from the chronological stream. A plays bit zero, B bit one, and they alternate under the existing causality requirement. `DST.Determined` quantifies over all opposing streams for a winning plan. `PrefixTests.determined_of_ambiguous` supplies the premise of `A4_of_header_games`.

## Scope

The determinacy consequence attributed in §2 to Martin, Theorem 5.2.32, remains an explicit hypothesis. No derivation from an increasing sequence of measurables of type ω · k is formalized here. The pointclass bounds and strategy transfer are proved independently of that input. This gives an upper bound on complexity, with no completeness or optimality claim. Coding the finite statement and theory, producing proofs in PA using the separate numeral instance d = k of the scheme, and the reverse reflection implication remain open in this development.

## Verification

Checked source revision `cb16133e822181f5fa26c017aaf7762e8960682e` on `codex/fourth-difference-20270102-results`, based on `042a67cad630fb3417136c5a397e4b3838949951`. The guide is a subsequent documentation-only change. The manifest and existing checks are unchanged. Lean 4.37.1, Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, Foundation `b06643305a1cda8dd449c35a9fc52301b16970ca`. The wrapper prepares the package's usual private Foundation copy. The new proofs import only the fourth-mark development and Mathlib.

From the package directory on the bare Linux worker, `bash check.sh` verified the pinned toolchain archive and fetched the dependencies. The cache tunnel returned HTTP 403 for all 1,203 downloads including retries. The full package build, examples and repository-wide audit therefore did not run. The following commands reproduce the focused source fallback after that setup.

```bash
export TMPDIR=/dev/shm XDG_CACHE_HOME=/dev/shm/cache LEAN_NUM_THREADS=4
export PATH="$XDG_CACHE_HOME/cardinals/lean-4.37.1-linux/bin:$PATH"
bash reflection-lake.sh build Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Powerset \
  Mathlib.Order.Filter.Ultrafilter.Basic Cardinals.FourthMark.HeaderGame
bash reflection-lake.sh build Mathlib.Topology.Constructions Mathlib.SetTheory.Ordinal.Arithmetic
bash check-fourth-difference.sh --replay
bash check-fourth-mark.sh --replay
```

Both scripts exited 0. [check-fourth-difference.sh](check-fourth-difference.sh) ran the warning-as-error build and [FourthDifferenceAudit.lean](FourthDifferenceAudit.lean) with warnings as errors, then two-thread `leanchecker -v` replayed all 20 listed modules against their imports. The audit checked 452 namespace declarations and printed axiom dependencies for 33 key names. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The unchanged fourth-mark check passed its 349-declaration audit and replayed all 15 modules including Example. Run the source build commands sequentially to avoid concurrent writes to shared dependency outputs.
