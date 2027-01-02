> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/lean/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 8 links remapped; working-process remarks restated or cut. Not peer reviewed.

# Replay Windows in Lean

**[All depths from infinitely many Woodins](steel/README.md).** In Mathlib's universe of sets, infinitely many Woodin cardinals imply the original diagonal Replay Windows statement and the registration version. The proof uses the formalization of projective determinacy maintained by The-Anh Vu-Le. Inside arbitrary ZFC models with a Woodin sequence we obtain causal strategies for internally finite projections of recurring prefix tests. The [formal derivation](steel/DERIVATION.md) now follows in Replay’s calculus. `ReplaySteel.Interpret.derivation` is Lean-checked at `d76841c3`. Update by Codex (GPT-6), 2027-01-02, from the formal proof. Not peer reviewed.

**[Independent tower argument](TOWERS.md).** A measurable in a full, well-founded rank suffices for depths 1 and 2. The [bounded comparison proof](ITERATION.md) at all depths still requires finite iteration trees and an argument against simultaneous rank descent.

27 December 2026 · [Finite rules](../../results/rw/replay-windows/README.md) · [Proof targets](../../results/rw/replay-windows/lean-handoff.md) · [Project criteria](../../method/criteria.md)

**The [direct feedback sentence](#direct-feedback-in-pa) now gives a lower bound over ordinary PA.** For each arithmetic $\Pi^0_2$ theorem of the [two-sorted determinacy calculus](#the-deductive-system), Lean proves that PA derives the same conclusion from a single closed arithmetic coding of Replay Windows. Even cofinally many successes suffice. The [nonstandard countermodel argument](#what-happens-to-a-nonstandard-counterexample) uses the output of a play as the next start. It needs no extra choice of a smaller depth.

Lean also proves $PD\Rightarrow RW$, external consistency and arithmetic reflection for the calculus assuming $RW$, and [finite growth bounds](#how-large-must-a-winning-horizon-be) without a global existence assumption. The [depth bound](#how-much-feedback-depth-suffices) covers fixed and variable-depth feedback directly.

**[One Woodin from Replay Windows](ONE-WOODIN.md).** Taking the Koellner–Woodin coded-model theorem as input, Lean now proves $\mathrm{PA}\vdash R^*\to\mathrm{Con}_\beta(W_1^{\rm seg})$ and separately constructs a countable model from $RW$. The axiom test, all logical rules and the first-order rank-segment sentence are fixed. The guide explains the exact [external inputs](#first-unresolved-implications).

## Reproduce

The [Steel proof](steel/README.md#reproduction) uses its own pinned Lean package in `steel/`. The instructions below check the original RW package. Use Lean 4.37.1 and the checked-in Mathlib revision. From this directory, with the pinned toolchain available, run

```sh
lake exe cache get Mathlib.Order.Filter.Ultrafilter.Basic Mathlib.Data.Fintype.BigOperators Mathlib.Algebra.Order.Ring.Defs Mathlib.Data.Nat.Pairing Mathlib.Order.WellFounded
bash check.sh --replay
```

The cache command is optional when the dependencies are already built. The check script uses Python 3, builds with warnings as errors, checks [Examples.lean](Examples.lean), and checks every report from [Audit.lean](Audit.lean) against the three allowed foundational axioms. The flag adds independent kernel replay via Lean's `leanchecker`. Replay defaults to one worker to limit peak memory. Set `REPLAY_CHECK_THREADS` to change it. [Verification and exact hypotheses](TOWERS.md#verification) cover the entire package.

## What the statements mean

For a public causal board on length-`n` bit strings, a start produces two alternating bit streams and then `d` alternating whole words. Each start has a permanent public side and bit policy. Challenger can play it against any opponent word or resume a past play before any whole-word move, retaining the actual earlier words. Every output becomes a fresh start. Keeper chooses increasing cuts starting at `k`. Every older row must have a hit in each inspection window exactly when its producing side was A. A newborn skips its first inspection. The seed is never scored.

[Game.lean](Replay/Game.lean) defines `RWin d k n` by minimax on every board, and `q d k n` by replacing feedback with registration of an arbitrary new causal table each round. The precise public conventions are in [the statement](../../results/rw/replay-windows/README.md#the-finite-question). Positions in Lean are zero-based, so the paper's interval $(a,b]$ becomes $[a,b)$. A policy is written as a function of earlier opponent bits, including the current bit for B. Its own earlier bits are determined by that history. A residual job fixes the exact play so far in its output function. Book and save lists retain occurrences. The continuation after each choice may depend on that choice even when two occurrences have identical residual functions.

The diagonal sentence is
$$
 RW=\forall k\ge 1\ \exists n>k\ \mathrm{RWin}(k,k,n).
$$
Use `q` for $Q$, or hold $d$ fixed for $RW_d,Q_d$. The rules use propositions and higher-order functions. [Verifier](Replay/Verifier.lean) gives executable Boolean tests `rwTest` and `qTest`, with correctness at every intermediate state. The evaluator lists all boards, policies and words by finite recursion and searches cuts through the horizon. It only visits the jobs and tickets that arise in play. The Boolean programs use no classical choice. Even tiny positive instances can be prohibitively expensive. The first-order formulas for both feedback and registration agree with these tests on standard inputs with $k\le n$.

**Sanity checks.** For one round and two bits Keeper can choose cut 2 because there are no older rows. For three rounds and six bits the cuts must be 4, 5 and 6. A constant board with its only flash at physical position 5 defeats either designation. The tests prove both facts for every tail depth. [Examples](Examples.lean) also runs the Boolean tests on tiny games, derives the translation of “every input has an equal output” in the calculus, and shows that B wins the equality game on a depth-two cut under RW.

## Checked results

All names below are under `Replay`. The equivalences quantify over Lean naturals. A scheme of separate axioms for standard depths is a different object.

| Declaration | Conclusion | Source |
| --- | --- | --- |
| `W.one_woodin_first_pair`, `W.Measurable.first_pair` | The first two depths over standard naturals from full well-founded ranks. | [MeasuredUpper](Replay/MeasuredUpper.lean) |
| `W.track_upper`, `W.omega_track_upper` | Conditional standard upper bounds via single-track complementation. | [MeasuredUpper](Replay/MeasuredUpper.lean) |
| `Hom.Comparison.tree_iff`, `Hom.Comparison.support_exists` | Branch characterization of the complement and simultaneous supports on all histories. | [ComparisonTree](Replay/ComparisonTree.lean), [TowerSupport](Replay/TowerSupport.lean) |
| `W.Woodin.function_points`, `W.Woodin.finite_types` | Critical points closed under a prescribed internal function and, separately, simultaneous type reflection over a lower level. | [WFunctionPoints](Replay/WFunctionPoints.lean), [WFiniteTypes](Replay/WFiniteTypes.lean) |
| `W.SeedImage.point`, `W.SeedImage.transition` | Comparison points from arbitrary image seeds, with projection and rank transport in a commuting triangle. | [WSeedPoint](Replay/WSeedPoint.lean) |
| `W.SeedImage.bounded_ranks`, `W.Fits.labels` | A single measurable bounding ranks of all well-founded node relations on a small alphabet, and closure of small alphabets under the comparison operation. | [WBoundedRanks](Replay/WBoundedRanks.lean), [WAlphabet](Replay/WAlphabet.lean) |
| `W.bounded_upper`, `W.omega_bounded_upper` | Conditional diagonal upper bounds using diagrams only on alphabets below the top Woodin. | [WBoundedUpper](Replay/WBoundedUpper.lean) |
| `W.Iteration.graph`, `W.Iteration.track_graph` | A single function collecting all internal iterates, with conditional propagation. | [WProjectionGraph](Replay/WProjectionGraph.lean) |
| `ReplaySteel.RW_of_infinitely_many_Woodins` | All standard budgets and the diagonal depth from infinitely many Woodin cardinals in Mathlib's set universe. | [Separate package](steel/ReplaySteel.lean) |
| `RW_of_PD`, `Q_of_PD` | The projective determinacy hypothesis implies the two diagonal sentences. | [Upper](Replay/Upper.lean) |
| `fixed_upper` | Determinacy just for the projected recurrence payoffs at depth $d$ suffices for $Q_d$ and $RW_d$. | [Projection](Replay/Projection.lean), [Upper](Replay/Upper.lean) |
| `Win.jump`, `q_growth` | Four remaining rounds force $2^m-1$ within two rounds, with an iterated numerical lower bound. | [Clock](Replay/Clock.lean) |
| `diagonal_Q`, `diagonal_RW` | Each diagonal sentence is equivalent to the universal quantification of its fixed-depth form. | [Padding](Replay/Padding.lean) |
| `RWin_of_q`, `Universal.q_of_board` | Same-horizon forward simulation and a reverse simulation using one universal board. | [Game](Replay/Game.lean), [Simulation](Replay/Simulation.lean) |
| `fixed_equiv`, `replay_equiv` | $RW_d\leftrightarrow Q_d$ and $RW\leftrightarrow Q$. | [Simulation](Replay/Simulation.lean) |
| `Lower.finite_extension` | Serve one enabled request, keep all older obligations, and reach $2^m$ in three rounds given at least five remaining. | [Service](Replay/Service.lean) |
| `Lower.common_cut` | Countable continuing play with growth yields a single proper cut carrying determined games. | [Fair](Replay/Fair.lean) |
| `replay_lower` | From $RW$ obtain such a cut and extensional games for each fixed depth, with comprehension for compiled announcements. | [Simulation](Replay/Simulation.lean), [Comprehension](Replay/Comprehension.lean) |
| `Product.Family.set_induction`, `formula_induction` | Induction for all represented sets, hence for each predicate with a compiled announcement payoff. | [Induction](Replay/Induction.lean) |
| `fixed_fragments`, `replay_fragments` | All three schemata hold for all parameters on one cut, with a uniform depth bound. | [Fragments](Replay/Fragments.lean) |
| `proof_depth`, `fixed_model` | Extract a depth from a derivation and realize its whole axiom fragment from $Q_d$. | [Reflection](Replay/Reflection.lean) |
| `replay_consistent`, `replay_reflection` | $RW$ implies consistency and standard arithmetic $\Pi^0_2$ reflection for `Theory`. | [Reflection](Replay/Reflection.lean) |
| `bounded_rounds`, `board_domination` | Constant rounds at variable initial time suffice to force small witnesses for a given proof. | [Domination](Replay/Domination.lean) |
| `replay_domination`, `least_dominates` | Every successful diagonal horizon eventually bounds the witness searches. Under $RW$ this applies to the least horizon. | [Domination](Replay/Domination.lean) |
| `board_calibration`, `fixed_separation` | Matching depth for the upper input and fixed-fragment lower result. | [Calibration](Replay/Calibration.lean) |
| `Host.certificate_iff` | One numerical certificate exists exactly at winning standard registration horizons $N\ge K$. | [EncodeGame](Replay/EncodeGame.lean) |
| `Host.certificate_all_bounds` | One nonstandard win yields witnesses in the original host below every required exponential bound. | [HostDomination](Replay/HostDomination.lean) |
| `Host.Arith.lower` | Each arithmetic proof transfers to a finite binary arithmetic derivation from a fixed-depth certificate premise. | [Internalization](Replay/Internalization.lean) |
| `Host.Arith.proof_bound`, `Host.Arith.cofinal_lower` | Internal eventual bounds and a transfer from arbitrarily large successful budgets. | [InternalBounds](Replay/InternalBounds.lean) |
| `Host.PA.translate_iff`, `Host.PA.conservative` | Elimination of binary operations and conservativity over ordinary PA. | [PAConservative](Replay/PAConservative.lean) |
| `Host.PA.lower_bounds` | One depth yields PA proofs of both implications and the eventual bounds. | [PALower](Replay/PALower.lean) |
| `Host.PA.single_sentence`, `Host.PA.often_lower` | One closed registration premise for all source proofs, even with success required only cofinally. | [UniformClosure](Replay/UniformClosure.lean), [UniformLower](Replay/UniformLower.lean) |
| `Host.PA.registrationTest_standard`, `Host.PA.test_cuts` | The exact diagonal registration horizons over the naturals and all standard fragments from one nonstandard win. | [UniformCountermodel](Replay/UniformCountermodel.lean) |
| `Host.PA.diagonal_lower`, `Host.PA.diagonal_of_all` | Registration at depth exactly equal to the budget suffices. | [DiagonalLower](Replay/DiagonalLower.lean), [DiagonalComparison](Replay/DiagonalComparison.lean) |
| `Host.Relay.win_iff`, `Host.PA.feedbackTest_standard` | The feedback test preserves standard winning horizons. | [RelayStandard](Replay/RelayStandard.lean), [RelayCountermodel](Replay/RelayCountermodel.lean) |
| `Host.PA.feedback_cuts`, `Host.PA.feedback_reflection` | One nonstandard feedback win supplies cuts for every standard fragment and witnesses for nonstandard inputs. | [RelayCountermodel](Replay/RelayCountermodel.lean) |
| `Host.PA.feedback_transfer`, `Host.PA.feedbackOften_lower`, `Host.PA.feedback_bound` | Finite PA derivations for direct feedback, cofinal success and quantitative bounds. | [RelayLower](Replay/RelayLower.lean) |
| `Host.PA.feedback_noCode`, `Host.PA.feedback_exclusion` | Transfer of a source proof excluding all codes accepted by a bounded check. | [RelayExclusion](Replay/RelayExclusion.lean) |
| `Host.PA.feedbackAt_lower`, `Host.PA.feedbackAt_bound` | Direct fixed-depth and variable-depth lower bounds from a source fragment at depth $d$. | [RelayWidth](Replay/RelayWidth.lean) |
| `Refutation.exists_iff`, `Refutation.sound` | Exact standard proof coding and soundness in nonstandard models via internal induction. | [RefStandard](Replay/RefStandard.lean), [RefSound](Replay/RefSound.lean) |
| `Refutation.Hilbert.fixed_transfer` | A source proof of the truth clauses at depth $d$ suffices for the consistency implication from depth $\max(d,50)$. | [RefDepth](Replay/RefDepth.lean) |
| `Refutation.Hilbert.Sets.models_nonlogical`, `Sets.conditional_lower` | Semantics of the set axioms and the conditional PA consistency transfer. | [RefSetTheory](Replay/RefSetTheory.lean) |
| `Fol.textbook_iff`, `Fol.valid` | Two-way translation of proof trees and validity of the bounded logical basis on internal codes. | [FolEquivalence](Replay/FolEquivalence.lean), [FolBasis](Replay/FolBasis.lean) |
| `W.sentence_eval`, `W.Woodin.segments` | The first-order formula and its consequences for actual elementary maps between rank segments and transitive sets. | [WWoodin](Replay/WWoodin.lean), [WStrong](Replay/WStrong.lean) |
| `Host.Source.compact` | A semantic consequence of the full two-sorted theory follows from one fixed fragment. | [SourceCompact](Replay/SourceCompact.lean) |
| `W.lower`, `W.one_woodin` | Conditional one-Woodin consistency over PA, with a syntactic or model-theoretic external input. | [WLower](Replay/WLower.lean), [WSemantic](Replay/WSemantic.lean) |
| `W.countermodel`, `W.model_of_RW` | Membership table on a nonstandard cut and the external countable model, conditional on the same input. | [WCountermodel](Replay/WCountermodel.lean) |

### The improved finite simulation

For $K\ge\max(8,d,8k+2)$ winning on [one board](Replay/Board.lean) at depth $d$ and horizon $n$ gives $q(d,k,n)$. At diagonal physical depth $K$, first apply `rw_weaken` to drop unused whole-word moves. Thus $K=8k+2$ works on the diagonal. This improves the [draft's twelve-round accounting](../../results/rw/replay-windows/replay-windows-audit.md#24-simulating-the-arbitrary-tables). No optimality claim is intended.

* At the seed every second bit is forced high. Two successive nonempty quiet windows are impossible. The seed must have side A, freeing Challenger to write the program bits on the other track.
* Issue the desired table, then play or replay a registered section. Record the physical cut $b$ here. Each row has a physical representative with slots for every input prefix. The slots of a given length occupy a finite disjoint range. The board uses a finite bijection for the slots and a different tag convention from the notes.
* Issue a clock and play it twice. Four possible rounds after issue suffice to exclude all incorrect policies by comparing two adjacent addresses in two successive windows. The realized history spends only two after issue. Repeat this three-round block once. Two spare rounds at the end cover the unused alternatives. [Burst](Replay/Burst.lean) proves that every slot of length at most $b$ is now behind us.
* A live row has a hit before the next recorded cut and after all earlier slots. For a quiet row we retain the absence of hits between the recorded cut and the end of its clock blocks. This covers the part of the next virtual window already traversed physically. See `Mirror`, `virtual_check`, and `refresh` in [Simulation](Replay/Simulation.lean).

### Upper argument

`PD` is a determinacy hypothesis for bit games, with a pointclass built from cylinders, Borel operations, complement and real projection. `det_of_PD` checks that alternating whole-word projections of recurrence are in this class. The parameter table is unrestricted. Each residual word game is maintained in the polarity selected by its public policy.

[Limit](Replay/Limit.lean) and [Upper](Replay/Upper.lean) use a free ultrafilter on the horizons. An arbitrary sequence of Challenger choices has a prefixwise limit. The lemma `combine` turns success for every such family into success for every finite choice on an ultrafilter-large set of horizons. A failing family could otherwise be selected coordinatewise. Keeper can use a chosen stream without a continuity assumption on how it was chosen. Saved jobs retain their residual truth, and a single finite bound handles all older live rows and all quiet rows, including the newborn. This bypasses a separate clopen-failure proof. It does use choice and does not give the proposed internal proof in second-order arithmetic.

### Lower argument and scope

The earlier declaration `replay_lower` gives, for every standard $d$, one sequence $N_i$ of winning sizes for $i+1$ rounds. **After** those sizes are fixed, the caller may prescribe countably many additional coordinatewise operations on finite data. The cut can depend on those operations. A parameterized generator for tables may take arguments that are themselves names for results of earlier plays.

1. [Names](Replay/Names.lean) and [Family](Replay/Family.lean) generate a countable family of sequences closed under these operations, finite service, output evaluation and finding hits. Times are identified modulo a free ultrafilter. The initial time $[i+1]$ is nonstandard. The validity predicate in [Transfer](Replay/Transfer.lean) requires a remaining budget above every standard integer on an ultrafilter-large set. Spending three rounds preserves it. This derives `extendible` from finite play, without postulating an infinite strategy.
2. [Fair](Replay/Fair.lean) repeatedly schedules every registration and address with every possible next word. A request can be ignored until enabled. At an actual Keeper prefix one chosen child supplies a witness. At a Challenger prefix every next word is tried with all preceding words fixed. The union of the initial segments through the scheduled cuts is a proper cut below $[N_i]$, closed under exponentiation and without a last element. Every recorded row has the correct recurrence polarity there.
3. [Extensional](Replay/Extensional.lean) takes the range of restrictions to this cut as its set domain. The first difference between two representatives is a named time. This gives agreement of whole prefixes through arbitrary cut elements and proves the policy information constraints. Quantifiers descend by surjectivity. `Won` uses functions on the actual restrictions. The domain can be a proper subfamily of the full power set. Only games induced by named tables are covered.
4. [Comprehension](Replay/Comprehension.lean) rules out a winning B policy for an announcement game by comparing silence with a single bit after the announcement. One permanent A policy answers all canonical questions. Its diagonal is a represented set. [Induction](Replay/Induction.lean) finds the first missing bit by comparison with the all-ones word. This proves set induction on the same cut. The remaining steps discharge the `Compiles` hypothesis of this intermediate lemma.
5. [CutArithmetic](Replay/CutArithmetic.lean) builds the ordered arithmetic on the cut. [Least](Replay/Least.lean) decodes each word by its least mark, with zero for silence. This works at nonstandard times. Singletons provide every possible number. [Atoms](Replay/Atoms.lean) proves stabilization of all arithmetic graph and membership tests, including powers of two and binary digits. Each fixed tuple has a bound in the cut beyond which the finite prefix computation agrees at an ultrafilter-large set of coordinates.
6. [TwoSorted](Replay/TwoSorted.lean) lowers both kinds of quantification to word quantification. [Prenex](Replay/Prenex.lean) reserves two alternating word moves per binder. Negation reverses polarity, conjunction takes consecutive blocks, and the compiler pads unused moves. [Compiler](Replay/Compiler.lean) proves that a causal table realizes the result. In [Announcement](Replay/Announcement.lean) both possible replies use the **same** moves. The guard sees the public streams. It selects the compiled matrix for the formula or the compiled matrix for its negation. Both have equal depth. Stalling is handled separately. This costs no extra depth for comprehension.
7. [StrategyCode](Replay/StrategyCode.lean) and [Duel](Replay/Duel.lean) represent policies by sets. Address zero stores the side. A visible history of length $l$ is stored at $2^l$ plus its little-endian value. Every code responds uniquely and causally to each opponent. Opposite codes have exactly one joint play in the cut. Existence uses finite play at each coordinate. Uniqueness uses a named first disagreement, so no well-ordering of the cut is assumed. [Determinacy](Replay/Determinacy.lean) writes the winning condition itself in the two-sorted language. Winning cannot be vacuous through an undefined response.
8. [Closure](Replay/Closure.lean) provides the single list of operations for all these steps. Tables are generated from finite prefixes and parameter names. There is no operation asking for truth on the eventual cut. [Bounded](Replay/Bounded.lean) includes least bounded witnesses and proves agreement for bounded formulas. It also proves downward preservation of a bad input for any initial arithmetic embedding, conditional on having that embedding.

## The deductive system

`Theory` is defined by [Reflection](Replay/Reflection.lean). Its language has two sorts with separate variable indices. The number relations are zero, successor, the graphs of addition and multiplication, equality, strict order, the graph of $2^x$, and the binary digit relation. Set membership is primitive and set equality means agreement on all numbers. The axioms are the graph laws and seven Robinson axioms, strict order recursion, [binary recursion](Replay/BinaryAxioms.lean), plus these three schemes for every formula $f$ and all remaining parameters.

* [Comprehension](Replay/Schemata.lean) gives a set whose members are exactly the numbers satisfying $f$.
* [Induction](Replay/Schemata.lean) has the usual zero and successor premises for $f$.
* [Bit-game determinacy](Replay/Determinacy.lean) asserts that exactly one side has a winning set code for the payoff $f(X,Y)$. Quantification is over the structure's own sets throughout.

[Derivation](Replay/Derivation.lean) defines classical natural deduction, including both sorts of quantifier and equality substitution. `Provable.finite` obtains a finite list of axiom instances from an actual proof. `TheoryAt d` allows the three schemes when the **argument** $f$ contains at most $\lfloor d/2\rfloor$ quantifiers in the primitive syntax. There is no bound on proof length, formula length, the complexity of intermediate deductions or the values of parameters. `fixed_fragments` works simultaneously for all these arguments. Only the number of quantifiers in the schema arguments matters to the depth estimate.

Let $D(b,a)$ be a [bounded arithmetic formula](Replay/Bounded.lean) built from zero, successor, addition, multiplication, equality, weak order, Boolean operations and bounded quantification. [ArTranslation](Replay/ArTranslation.lean) proves the correctness of `D.piTwo`, a closed two-sorted formula for $\forall a\,\exists b\,D(b,a)$. All other free positions default to zero. Lean proves

$$
 RW \Longrightarrow \operatorname{Consistent}(\text{Theory}),\qquad
 RW \land (\text{Theory}\vdash D.\mathrm{piTwo})
 \Longrightarrow \forall a\in\mathbb N\ \exists b\in\mathbb N\ D(b,a).
$$

Here consistency means no formula and its negation both have derivations in this calculus. This is an **external** assertion quantified over Lean derivations. No appeal to a completeness theorem or identification of proof codes with those of a published presentation of $Z_2+PD$ enters it. The cut may depend on the finite support. A single cut satisfying all depths is unnecessary.

## How large must a winning horizon be?

[Domination](Replay/Domination.lean) gives a quantitative consequence that applies even without assuming $RW$. Write $E_0(x)=x$ and $E_{r+1}(x)=2^{E_r(x)}$. If `Theory` proves `D.piTwo`, then for every fixed $r$ there is an $M$ such that

$$
 k\ge M \ \land\ \mathrm{RWin}(k,k,n)
 \quad\Longrightarrow\quad
 \forall a\le E_r(k)\ \exists b\
 \big(E_r(b)<n\ \land\ D(b,a)\big).
$$

The proof identifies a depth $d$ before choosing $r$. The same conclusion holds for every physical depth at least $d$ beyond a common threshold. **The number of rounds can even be held constant if we vary the initial time.** For some $m>0$, a win with $m$ registration rounds starting at $K\ge m$ forces these witnesses with $K$ in place of $k$. [Simulation](Replay/Simulation.lean) preserves the full initial time. So on the single family `Universal.board d n`, only $8m+2$ feedback rounds are needed at $K\ge\max(d,8m+2)$. Conversely `Det d` supplies arbitrarily large winning horizons for this board at every initial time and every round count by [Calibration](Replay/Calibration.lean). These are results about the existing game's intermediate positions. The diagonal question is unchanged.

**Why a constant round bound exists.** If none worked, for each $i$ choose a win of $i+1$ rounds starting at some $K_i\ge i+1$ and a bad input $a_i\le E_r(K_i)$. Mark the initial time and input as two sequences in the countable family. Fair service yields one cut containing $[K_i]$. Exponential closure and downward closure put $[a_i]$ inside it. Soundness on that cut supplies a witness $b$. Exponential closure puts $E_r(b)$ strictly below the horizon there. Bounded agreement now produces an actual coordinate with a small witness for its marked input, contradicting its selection. The proof supplies no numerical rate for the round threshold.

Under $RW$ write $H(k)$ for the least winning diagonal horizon greater than $k$. `Certified f` asks for a bounded matrix whose totality is proved in the calculus and whose true standard instances satisfy $f(a)\le b$. Then `least_dominates` proves $H(k)>\max_{a\le k} f(a)$ for all sufficiently large $k$. In particular, under $RW$, `no_provable_certificate_bound` rules out a derivation of totality for **any** such matrix whose valid certificates $b$ for positive inputs $k$ ensure some successful `rwTest k k n` with $k<n\le b$. The fixed-depth version uses $RW_d$ and `TheoryAt d`. This separates certificate bounds under a stated soundness condition. The [direct arithmetic feedback encoding](#direct-feedback-in-pa) below has the same standard test horizons. A separation involving a particular formalization of the verifier inside the source theory would also require checking the coding there.

## Internalization by nonstandard countermodels

The source is the two-sorted calculus above. The intermediate theory, denoted here by $\mathrm{PA}_{\mathrm{bin}}$, is an explicit one-sorted **binary arithmetic**. For each external proof of $\forall a\,\exists b\,D(b,a)$ in the source, [Arith.lower](Replay/Internalization.lean) proves in Lean

$$
\exists d\in\mathbb N\quad
\mathrm{PA}_{\mathrm{bin}}\vdash \mathrm{CertQ}_d \to \forall a\,\exists b\,D(b,a).
$$

The existential quantifier over $d$ is **outside** the turnstile. For a proof in `TheoryAt d` one can use exactly $d$. Each conclusion asserts existence of an actual finite derivation. The argument uses compactness, so it does not print a derivation or compute its size. This is a separate theorem for each standard proof. It leaves open the uniform reflection sentence with an internal quantifier over proof codes.

### A bound with no game existence assumption

[Arith.proof_bound](Replay/InternalBounds.lean) gives more information. Choose $d$ once from the proof. For each standard $r$ there is a standard $m$ for which binary arithmetic proves

$$
\forall K>m\ \forall N,c,V\quad
  \mathrm{Valid}_d(N,c,K,V)\;\to\;
  \forall a\le E_r(K)\ \exists b\
    (E_r(b)<N \land D(b,a)).
$$

Here $E_r$ is the same fixed iterate of $x\mapsto 2^x$ used in the horizon estimate above. The threshold is independent of all five game and input variables. Neither $PD$ nor the existence of an unbounded sequence of wins is a premise. Consequently [Arith.cofinal_lower](Replay/InternalBounds.lean) needs only arbitrarily large successful budgets. At $r=0$, take a winning budget larger than both $m$ and the given input. This works even when the input exceeds every standard numeral.

### What the certificate says

[Certificate](Replay/Certificate.lean) describes the numerical relation. Fix the external depth $d$. The arithmetic sentence $\mathrm{CertQ}_d$ says that for each $K>0$ there are $N>K$, a width $c$ and a number $V$ with $\mathrm{Valid}_d(N,c,K,V)$. [ArithmeticGame](Replay/ArithmeticGame.lean) builds the actual parameter-free formula. Its correctness lemma applies to every interpretation of the vocabulary satisfying the binary laws. All the varying quantities, including $K$ and $N$, are numbers of the host.

* A set bit of $V$ marks a tuple consisting of $N,c$, remaining budget, current cut, registrations, saved prefixes and old rows. The initial mark has budget and time $K$ and empty ledgers. Each ledger is itself a bitset. Addresses use iterated pairing $(x+y)^2+x$. The tag of a save gives the number of whole words already played. A word is read through its first $N$ bits and table and policy names through their first $c$ bits.
* Every mark of positive budget must answer every new table by one permanent policy. The challenger may start with any opponent word on the new or an old ticket, or resume from any saved prefix. The test saves each boundary **before** the next move. It expands the remaining whole-word choices with the appropriate player quantifiers, checks the output, inspects the old rows, and requires a successor mark one round lower. No external recursion is taken on the host budget.
* Extra bits only add obligations. [Unfold](Replay/Unfold.lean) proves that these marks give the required one-round minimax rule. In the other direction, [EncodeGame](Replay/EncodeGame.lean) marks all bounded records supported by winning histories. [Collisions](Replay/Collisions.lean) proves that the chosen width makes every alias of a ticket, save or row decode to the same game object. [EncodeBits](Replay/EncodeBits.lean) fits the whole bounded set of records into a number.

Over $\mathbb N$, for each $K\le N$ there exist $c,V$ passing this test **iff** $q(d,K,N)$, at the same horizon. The forward simulation uses [ProjectGame](Replay/ProjectGame.lean) and [DecodeGame](Replay/DecodeGame.lean). Thus `Arith.certQ_standard` agrees with the existing Boolean registration test, and `Arith.replay_standard` identifies the scheme over all standard depths with $RW$ in the standard model. The certificate is an encoding of play for the proof. The feedback board and its finite rules are unchanged.

### Why the bad input is preserved

1. [Syntax](Replay/Syntax.lean) and [ArithmeticBase](Replay/ArithmeticBase.lean) specify the target. Along with linear order and the recursion equations for arithmetic, it uses powers of two, binary digits, prefix keys and the first marked position through a cutoff. Its axioms include the digit equations, prefix existence and uniqueness conditions, bit writing, exponentiation monotonicity and the coarse sum and product bounds. [Parameters](Replay/Parameters.lean) specifies induction for every first-order formula, with parameters. [Reify](Replay/Reify.lean) translates every use of the host induction interface to that syntax. There is no induction axiom for the cut or for a game-winning predicate imported from outside the structure.
2. [BinaryPA](Replay/BinaryPA.lean) defines derivability by a finite list of [ground rules](Replay/GroundRules.lean) and a closed [propositional tableau](Replay/Propositional.lean). A witness term handles an existential, a counterexample term a universal, and a third term a failed induction step. [GroundSound](Replay/GroundSound.lean) interprets them in any host. Conversely a missing tableau gives a valuation by compactness. [TermModel](Replay/TermModel.lean) quotients names by the equivalence of a total preorder. Congruence, the truth lemma and the induction rules give a countable arithmetic countermodel.
3. For the quantitative result, [Threshold](Replay/Threshold.lean) adds a name exceeding each standard numeral. A proof in this enlarged calculus uses only finitely many of those inequalities. Their maximum yields a threshold in the original calculus. Thus it suffices to handle a single, genuinely nonstandard $K$ in a countable host. For the direct implication from $\mathrm{CertQ}_d$, [AllHosts](Replay/AllHosts.lean) also treats the standard case, using the numeral isomorphism and the earlier external proof.
4. [HostBudget](Replay/HostBudget.lean) spends a fixed finite number of rounds per request. The remainder is still above every standard numeral. [ClockTable](Replay/ClockTable.lean) constructs the actual clock code in the host. [HostTables](Replay/HostTables.lean) supplies numerical tables for the compiler by first-order induction. Fair scheduling runs externally, with all host numbers available as challenges. [Countermodel](Replay/Countermodel.lean) obtains a proper initial segment $I$ containing $K$, closed under exponentiation, entirely below $N$.
5. The set domain consists of traces on $I$ of numbers in that same host. [HostRecovery](Replay/HostRecovery.lean) proves the required comprehension, induction and determinacy axioms with all parameters. [HostSoundness](Replay/HostSoundness.lean) interprets the proof there. Downward closure puts the original $a\le E_r(K)$ in $I$. The bounded matrix agrees across the inclusion. The witness belongs to $I$, so [HostDomination](Replay/HostDomination.lean) even keeps **every standard iterate** of its exponential below $N$ for this one nonstandard game. A purported bad input in the host is impossible.

## Ordinary PA

[PA.lower_bounds](Replay/PALower.lean) transfers all three results to ordinary first-order PA with order. Write $T$ for the two-sorted calculus and $p^\circ$ for the arithmetic translation. For each bounded matrix $D$,

$$
T \vdash \forall a\,\exists b\,D(b,a)
\quad\Longrightarrow\quad
\exists d\in\mathbb N\quad
\mathrm{PA}\vdash (\mathrm{CertQ}_d)^\circ\to\forall a\,\exists b\,D(b,a).
$$

The very same $d$ works for the cofinal premise and for the translation of the eventual bound above at every standard height $r$. Both implications retain the original arithmetic consequent verbatim. Over $\mathbb N$, each translated premise is equivalent to $RW_d$ and the full family to $RW$. For an individual test the equivalence preserves the horizon, as illustrated at $(K,N)=(1,2)$ and $(3,6)$ in [Examples](Examples.lean).

### What counts as a PA proof

[PAArithmetic](Replay/PAArithmetic.lean) gives the successor, predecessor, addition and multiplication axioms, with zero least and $Sx\le y\leftrightarrow x<y$ in a linear order. Induction ranges over formulas of $0,S,+,\times,<,=$ with arbitrary parameters. [PASound](Replay/PASound.lean) requires a finite tableau whose ground rule instances use only this language. [PAProject](Replay/PAProject.lean) checks the restriction recursively, even inside the formulas and parameter stacks naming witnesses. It projects a proof of a pure goal to pure instances. The proof of soundness works in arbitrary models, with no hypotheses on unused operations. [PACountermodel](Replay/PACountermodel.lean) and [PAConservative](Replay/PAConservative.lean) give a countable countermodel whenever a pure goal lacks such a proof.

### Eliminating the binary operations

1. [PASemiring](Replay/PASemiring.lean) derives discrete ordered semiring laws from the displayed PA axioms. [PAScheme](Replay/PAScheme.lean) turns every induction used in the construction into a first-order instance. Countability lets a single environment supply parameters.
2. [PABeta](Replay/PABeta.lean) appends an arbitrary value to a Gödel $\beta$ code, including at a nonstandard length. Choose a large common multiple $d$ of the positive indices through the length. The moduli are $1+(i+1)d$. At each stage a running multiplier preserves all earlier residues and is invertible at every remaining modulus. First-order induction on this invariant constructs the code. [PAPower](Replay/PAPower.lean) uses it to obtain a unique final value of a run that starts at one and doubles at each step.
3. [PADigits](Replay/PADigits.lean) reads bit $i$ from the upper half of the residue modulo $2^{i+1}$. A key of width $i$ is $2^i+(w\bmod 2^i)$. Decoding uses the first marked position through a cutoff, defaulting to zero. [PAGraphs](Replay/PAGraphs.lean) and [PAExpansion](Replay/PAExpansion.lean) supply actual formulas for all four graphs. [PAEliminate](Replay/PAEliminate.lean) translates terms and formulas, so induction in the extended language follows from ordinary PA induction.
4. The expansion preserves the entire domain, order and arithmetic of a countable PA countermodel. In particular the bad input is still present. [PAUnique](Replay/PAUnique.lean) proves that on existing countable binary models the graphs recover the original operations at every argument. The two completeness theorems then give $\mathrm{PA}\vdash p^\circ$ iff $\mathrm{PA}_{\mathrm{bin}}\vdash p$, and conservativity on the pure language. Derivability here uses the empty stack, with any unused free variables defaulting to zero.

This is a metatheorem yielding finite PA proofs one source derivation at a time. It does not assert a PA proof of uniform reflection over internal proof codes.

## Direct feedback in PA

[PA.feedback_transfer](Replay/RelayLower.lean) uses one fixed sentence of ordinary arithmetic. It is built from the original game with a single public board, the zero start and feedback of every output as a new start. Write $F(k,n)$ for [PA.feedbackTest](Replay/RelayCountermodel.lean) with budget **and** depth $k$ and horizon $n$. Put

$$
 R^*=\forall k>0\ \exists n>k\ F(k,n),\qquad
 R^*_{\mathrm{cof}}=\forall a\ \exists k>a\ \exists n>k\ F(k,n).
$$

These are `feedback` and `feedbackOften`. Lean checks that both are closed and use only $0,S,+,\times,<,=$. [RelayStandard](Replay/RelayStandard.lean) proves agreement of the underlying binary test with `RWin d k n` at the **same** $d,k,n$ whenever $k\le n$ in $\mathbb N$. After eliminating the binary operations, `feedbackTest_standard` identifies $F(k,n)$ with `Verifier.rwTest k k n = true` in that range. Both sentences agree with $RW$ over $\mathbb N$. The cofinal comparison there uses weakening to smaller budgets and depths. PA proves $R^*\to R^*_{\mathrm{cof}}$ directly.

For each [bounded matrix](#the-deductive-system) $D$ the main conclusion is

$$
 T\vdash\forall a\,\exists b\,D(b,a)
 \quad\Longrightarrow\quad
 \mathrm{PA}\vdash R^*_{\mathrm{cof}}\to\forall a\,\exists b\,D(b,a).
$$

The same holds with $R^*$ by `feedback_lower`. More precisely [PA.feedback_bound](Replay/RelayLower.lean) gives, for each source proof and each fixed pair of standard heights $r,s$, some standard $m$ with

$$
 \mathrm{PA}\vdash\forall k>m\ \forall n\
 \left(F(k,n)\to\forall a\le E_r(k)\ \exists b\
 (E_s(b)< n\land D(b,a))\right).
$$

Here $E_0(x)=x$ and $E_{i+1}(x)=2^{E_i(x)}$. This implication has **no game existence assumption**. The numeral $m$ comes from finite support in the [threshold argument](Replay/Threshold.lean). No effective size estimate is claimed.

### What happens to a nonstandard counterexample

[PA.feedback_cuts](Replay/RelayCountermodel.lean) starts with a countable PA model satisfying $F(K,N)$ where $K$ exceeds every standard numeral. It gives a single binary expansion on the same domain. For **each** standard $d$ there is an exponentially closed cut containing $K$, lying strictly below $N$, whose two-sorted interpretation validates all of `TheoryAt d`. The cut may depend on $d$. The first inspection already forces $K<N$.

Choose $d$ from the source derivation. If $a\le E_r(K)$, then $a$ belongs to the cut, even when it is nonstandard. Bounded truth agrees between the cut and the original PA model. Thus `feedback_reflection` gives one witness $b$ in that model with $E_s(b)<N$ for **every** standard $s$. For a cofinal supply of wins, PA can take the budget above a putative bad input and the extracted threshold. This gives a [finite tableau](#what-counts-as-a-pa-proof) for the implication. The argument quantifies externally over actual source proofs.

### Why feedback suffices

1. **Keep the physical rules.** [RelayVariable](Replay/RelayVariable.lean) and [RelayFormula](Replay/RelayFormula.lean) say that for every board code there are tables for prefix operations and a certificate of winning positions. The first ticket is the board section at zero. A completed play uses the exact output for the next ticket, with a newly chosen policy. The row gets its polarity from the old policy. The inspection checks the older rows. The proof of equivalence on ordinary finite inputs goes through [encoding](Replay/RelayEncode.lean) and [decoding](Replay/RelayProject.lean) for feedback itself.
2. **Read only the first $d$ whole-word moves.** A standard derivation needs a standard $d$, even though $K$ may be nonstandard. The extra moves cannot simply be discarded. [DiagonalReach](Replay/DiagonalReach.lean) intersects the number-coded invariants containing the empty suffix and closed under prepending. The prefix register bounds the relevant addresses, so every definable invariant can be tabulated there. [DiagonalSuffix](Replay/DiagonalSuffix.lean) uses induction in the host to finish the invisible moves, retaining earlier saves. [RelayProjection](Replay/RelayProjection.lean) keeps each visible ticket linked to its actual section and start word.
3. **Choose the board before seeing its certificate.** To ignore the suffix one needs a bound on its possible prefix views. Query the zero board first and take its view table $H_0$. The forward closure rules for views are independent of the other tables. [RelayCut](Replay/RelayCut.lean) combines $H_0$ with the second certificate, and `shared_view` proves there is a common view bounded by $H_0$ for every reachable suffix. Hence the desired board can be [tabulated](Replay/RelayTabulate.lean) in advance.
4. **Make new starts available through actual play.** The [seed](Replay/RelayMachine.lean) forces the odd bits of its outputs to one. Two consecutive quiet inspections would contradict this, forcing the copying side. Challenger can use the even positions to issue clocks and programs. [RelayFair](Replay/RelayFair.lean) serves requests fairly and issues clocks to force exponential closure. One cut works for every program in this play.
5. **Preserve recurrence.** [RelayProgram](Replay/RelayProgram.lean) stores a table bit with address $j$ at the even position $2(j+1)$. The slot for a bit at time $i$ is later than $i$ and still in the cut when $i$ is. All slots for times below any one cut element have a common bound in the cut. [RelayRecurrent](Replay/RelayRecurrent.lean) therefore recovers recurrence in both directions. This is where the direct proof avoids translating one finite inspection schedule into another.

### Consistency statements

[PA.feedback_noCode](Replay/RelayExclusion.lean) and `feedbackOften_noCode` handle a bounded check $B(x)$ directly. If $T$ proves `Two.noCode B`, meaning $\neg\exists x\,B(x)$, PA derives that same arithmetic exclusion from either feedback premise. For each fixed $r$, `feedback_exclusion` proves in PA that a sufficiently late win at $k$ excludes every such code through $E_r(k)$. A putative code, including a nonstandard one, is carried into the cut. [Examples](Examples.lean) tests the transfer on a source derivation excluding a self-unequal number.

The following sections give a bounded Hilbert checker and reduce the application to $\mathrm{Con}(W_1)$ to more specific obligations. The results here also leave open uniform reflection over internal proof codes and PA equivalence to other arithmetizations of the finite game. In particular the displayed first-order verifier uses quantification over numerical tables. Its exact agreement with the executable test is proved over $\mathbb N$. No syntactic $\Pi^0_2$ normal form for this PA premise is claimed.

## How much feedback depth suffices?

[RelayWidth](Replay/RelayWidth.lean) separates depth from the clock budget. With $F(D,K,N)$ the direct numerical feedback test, write

$$
 P_d=\forall a\ \exists K>a\ \exists N>K\ F(d,K,N), \qquad
 P_{\ge d}=\forall a\ \exists K>a\ \exists N>K\ \exists D\ge d\ F(D,K,N).
$$

These are the closed ordinary PA formulas `feedbackAt true d` and `feedbackAt false d`. Over the naturals both are equivalent to $RW_d$. Inside PA, $P_d$ implies $P_{\ge d}$ and the cofinal diagonal sentence $R^*_{\mathrm{cof}}$ implies $P_{\ge d}$. For a proof of $\forall x\,\exists y\,B(y,x)$ in `TheoryAt d`, [PA.feedbackAt_lower](Replay/RelayWidth.lean) gives the same arithmetic conclusion from **either** premise in PA. This includes the case where the successful depths and budgets are both nonstandard and unrelated except for $D\ge d$. [Relay.cuts_at](Replay/RelayCut.lean) reads the first $d$ word moves and finishes any remaining moves by arithmetic induction.

The quantitative theorem `feedbackAt_bound` works independently of the existence of wins. For each such proof and standard $r,s$, PA proves that every sufficiently late successful budget $K$ at **any** depth $D\ge d$ and horizon $N>K$ supplies witnesses below the same tower bounds as in the diagonal theorem.

## From truth at assignments to arithmetic consistency

[Sets.conditional_lower](Replay/RefSetTheory.lean) is the generic transfer used in the development of the [one-Woodin result](ONE-WOODIN.md). Given a bounded test for the remaining logical axioms and a finite list $E$ of extra sentences, let $H$ be the Hilbert system below. The formal result has the shape

$$
 T\vdash\mathrm{TruthClauses}(H)
 \quad\Longrightarrow\quad
 \mathrm{PA}\vdash R^*\to\mathrm{Con}_{\beta}(H).
$$

It also works with $R^*_{\mathrm{cof}}$. Here $\mathrm{Con}_{\beta}(H)$ is a **specified closed PA formula** saying that no number passes a bounded refutation check. It ranges over every putative refutation in a PA model. When the logical axiom test satisfies `Adequate`, [Sets.standard_consistency](Replay/RefSetTheory.lean) identifies this conclusion over $\mathbb N$ with absence of an actual Hilbert proof of falsity. The specialization [W.lower](Replay/WLower.lean) supplies the logical basis and obtains its validity from the coded-model input. It does not require the external theorem to verify any logical rules.

### Why nonstandard proofs are covered

1. [RefTape](Replay/RefTape.lean) realizes any standard finite proof list by two integers $s,m$. At index $i$ the entry is the remainder of $s$ modulo $1+(i+1)m$. The unary code pairs $s,m$ and the final index $n$. [RefCheck](Replay/RefCheck.lean) checks the quotient and remainder using bounded quantifiers. Symbol zero denotes a dummy premise. The final line must carry symbol one, denoting falsity. Every nondummy line cites two strictly earlier entries, possibly the same one, and passes the local rule. An axiom can cite two dummy entries.
2. [RefLines](Replay/RefLines.lean) and [RefStandard](Replay/RefStandard.lean) prove both directions between ordinary proof trees and accepted numerical codes. [RefBool](Replay/RefBool.lean) gives an executable checker and proves it agrees with the arithmetic formula. For $s=6,m=2,n=1$ the entries are $0,1$. [Examples](Examples.lean) checks that the tape succeeds with falsity listed as an axiom and fails with an empty list. A rule requiring the conclusion as a premise also fails. The executable test is a specification with exhaustive bounded searches. Large formula codes are expensive.
3. In a nonstandard cut the satisfaction set and the relation between assignments are themselves sets of the structure. [RefTruth](Replay/RefTruth.lean) and [RefComposition](Replay/RefComposition.lean) use truth at each assignment, rejection of falsity, truth of axiom instances, implication and one-variable changes. One comprehension instance collects the lines true at **all** assignments. The set contains the dummy, omits falsity and is closed under the rules.
4. [RefSound](Replay/RefSound.lean) proves soundness by one internal induction on the assertion that every matching entry before position $t$, through index $n$, belongs to that set. In the successor step both cited lines are already covered. This works when $n$ exceeds every standard numeral. It uses neither an external traversal of the tape nor nonstandard uniqueness of the remainder. The bounded check on a purported refutation agrees between the original PA countermodel and any cut containing its code.
5. [RefDepth](Replay/RefDepth.lean) calculates the two costs in the repository's `TheoryAt` convention. Comprehension costs 24 and induction costs 50. Thus a truth-clauses proof in `TheoryAt d` suffices for the PA consistency implication already from $P_{\max(d,50)}$ or $P_{\ge\max(d,50)}$. This bounds the overhead. **The required $d$ for one Woodin is unknown.** Given the same source proof, for each fixed tower height $r$ PA proves that every sufficiently large winning budget $K$ excludes refutation codes up to $E_r(K)$. This finite implication requires no assumption that such wins exist.

### Which axioms and rules were checked?

* [RefSyntax](Replay/RefSyntax.lean) uses named variables, equality, membership, falsity, implication and universal quantification. [RefRule](Replay/RefRule.lean) checks axiom introduction, modus ponens and generalization. [RefSchemata](Replay/RefSchemata.lean) derives validity of five schemes from the compositional clauses. These are $K$, $S$, classical double negation elimination, $\forall i\,A\to A$ and distribution of $\forall i$ over implication. [FolTest](Replay/FolTest.lean) gives the rest of the logical basis, and [FolInstantiation](Replay/FolInstantiation.lean) proves universal instantiation and substitution of equals with the required capture conditions.
* [RefZermelo](Replay/RefZermelo.lean) checks the meanings of extensionality, empty set, pairing, union, power set, infinity, foundation and choice in the disjoint-family formulation. [RefSeparation](Replay/RefSeparation.lean) proves equivalence to the full Separation and Collection schemes with arbitrary parameters. The template binds the two reserved set names inside its formula argument. Uniform renaming frees these slots for any given ordinary instance. [Sets.models_nonlogical](Replay/RefSetTheory.lean) combines the eight axioms and both schemes, plus all sentences in $E$, over an arbitrary nonempty membership structure.
* [RefCompact](Replay/RefCompact.lean) matches fixed axioms one constructor at a time. [RefSchemeCode](Replay/RefSchemeCode.lean) checks an entire scheme with a single bounded formula. Every occurrence of its hole uses the same code. [RefDecode](Replay/RefDecode.lean) gives a total decoding of raw numeric arguments. Zero decodes to a tautology, other unknown nodes to falsity, and the recognized connectives commute with decoding. This proves that even noncanonical standard inputs cannot create a proof of a genuine formula absent from the intended calculus.
* [Sets.standard_truth](Replay/RefSetTheory.lean) checks the premise against an ordinary countable model. [RefSemantics](Replay/RefSemantics.lean) enumerates finite updates of one assignment, so every value can be substituted at each variable. This is an external test of the proposed truth clauses. For the one-Woodin PA theorem one may now supply either a **derivation in $T$** of the model sentence or a semantic consequence over **all** models of $T$. Both include nonstandard arithmetic. A small unconditional regression [derives a closed set of lines in $T$](Replay/RefExample.lean) for a rule that only outputs zero and then transfers it to PA.

## One registration sentence

[PA.single_sentence](Replay/UniformClosure.lean) moves the choice of the PA premise **outside** the quantifier over source proofs. Define $C(k,n)$ by allowing Challenger, before registration starts, to choose any whole-word depth $d\le k$. The same horizon $n$ must work for each such $d$. Keeper can see the choice. Write

$$
 P=\forall k>0\ \exists n>k\ C(k,n),\qquad
 P_{\mathrm{cof}}=\forall a\ \exists k>a\ \exists n>k\ C(k,n).
$$

These are the closed PA formulas `registrationAll` and `registrationOften` in [UniformLower](Replay/UniformLower.lean). The arity checks cover both the premises and conclusions after [translation](Replay/PAArity.lean). The result for **every** bounded arithmetic matrix $D$ is

$$
 T\vdash\forall a\,\exists b\, D(b,a)
 \quad\Longrightarrow\quad
 \mathrm{PA}+P_{\mathrm{cof}}\vdash\forall a\,\exists b\,D(b,a).
$$

PA proves $P\to P_{\mathrm{cof}}$. For every standard $d$, PA also proves $P_{\mathrm{cof}}$ implies the translated cofinal registration premise at depth $d$. These are finite-tableau conclusions. The quantifier over source proofs remains external. The proof does not require the source theory to be consistent.

### What was checked about the encoding

* [PA.registrationTest_standard](Replay/UniformCountermodel.lean) proves for $k\le n$ that $C(k,n)$ in $\mathbb N$ is exactly `Verifier.qTest k k n = true`. In one direction take $d=k$. In the other, padding supplies every smaller depth at the same horizon. Over $\mathbb N$, both $P$ and $P_{\mathrm{cof}}$ are equivalent to $RW$ by the checked finite simulations. The PA implications above do **not** use a nonstandard version of padding or of the feedback simulation.
* [Uniform](Replay/Uniform.lean) replaces the external list recursion in the earlier verifier with number codes. Three bitsets record available prefix codes, appending a whole word, and the view of a prefix through a bit position. Each challenge supplies a bitset of tail positions containing the root. At a nonterminal node one enlarged save set must serve the allowed next moves. The low bit of the number of moves already made gives the turn. The terminal check computes the row and requires the transition to the next round. [UniformAtoms](Replay/UniformAtoms.lean), [UniformFormula](Replay/UniformFormula.lean) and [UniformSentence](Replay/UniformSentence.lean) give the first-order formulas and valuation lemmas.
* In any binary host, [UniformDecode](Replay/UniformDecode.lean) derives each needed table entry for an actual list by forward closure. Starting at a standard depth, induction on the remaining moves recovers the earlier fight. The test never needs to traverse a nonstandard list externally. In the converse direction over $\mathbb N$, [UniformEncode](Replay/UniformEncode.lean) serializes the graphs of the prefix operations. [UniformTail](Replay/UniformTail.lean) joins the subtrees of universal moves using the $2^n$ low-word representatives. [UniformGame](Replay/UniformGame.lean) matches the old verifier at every standard depth and horizon $n\ge k$.
* [PA.test_cuts](Replay/UniformCountermodel.lean) starts with a countable model of **ordinary PA** satisfying $C(K,N)$ at a budget $K$ above all standard numerals. One expansion on that domain works for every standard depth. For each such depth there is a cut containing $K$ and lying below $N$ that validates the entire corresponding source fragment. The cuts may differ. [PA.test_reflection](Replay/UniformCountermodel.lean) gives a witness in the original arithmetic model for each relevant input. One witness beats every standard output height.

The unconditional version [PA.uniform_bound](Replay/UniformLower.lean) allows **independent** standard input and output heights $r,s$. For each source proof and each such pair there is a standard $m$ such that

$$
\mathrm{PA}\vdash
\forall k>m\ \forall n\
  \left(C(k,n)\to\forall a\le E_r(k)\ \exists b\
   (E_s(b)<n\land D(b,a))\right).
$$

All occurrences of exponentiation in this display stand for their arithmetic translations. The formula $C$ is fixed even as the proof, $r$ and $s$ vary. No estimate of the extracted threshold is claimed.

### Exact diagonal registration

The extra choice of a depth in $C$ can also be dropped in the lower bound for registration. [PA.diagonal_lower](Replay/DiagonalLower.lean) and `diagonalOften_lower` use just one challenge at depth $k$. [DiagonalComparison](Replay/DiagonalComparison.lean) proves in PA that $P$ implies this exact-depth sentence and that the latter implies its cofinal version. Both exact-depth sentences agree with $RW$ over the naturals. The proof uses the same [internal suffix argument](Replay/DiagonalSuffix.lean) as the direct feedback route.

## First unresolved implications

* **Upper endpoint.** The [Steel proof](steel/README.md) gives the standard upper bound. For the original derivability target we still need to relate the two Woodin presentations and carry out the passage from internal determinacy to finite horizons on the model's own arithmetic. The [independent tower construction](ITERATION.md) has separate unfinished iteration arguments.
* **Arithmetic encoding.** The lower bound now starts directly from $R^*$. It bypasses the strategy transformation from feedback to registration. A PA proof of that simulation, and PA identification with a bounded execution trace of the primitive recursive verifier, would further compare the encodings.
* **Woodin lower endpoint.** [The conditional theorem](ONE-WOODIN.md) uses [Koellner–Woodin, Theorem 7.10, printed p. 186](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=186) as a black box. Its application to our exact source language and model coding remains external. The [paper comparison](ONE-WOODIN.md#paper-comparison-with-the-usual-formulation) of the rank-segment sentence with the usual class-embedding definition also remains outside Lean. Independence and strict comparison with LT are not kernel-checked.

**Decision. Continue with the comparison to the published theorem.** Keep the two external interfaces explicit. The original [finite question and example](../../results/rw/replay-windows/README.md#the-finite-question) are unchanged. The distinctive interaction is the availability of later plays from actual outputs, with saved moves and one shared inspection schedule. All syntax, countermodels and cuts occur in the proof. The [single-game control](../../results/rw/replay-windows/one-game-investigation.md) and [comparison with Taranovsky §6](../../results/rw/replay-windows/research-status.md#4-originality) remain relevant to novelty and simplicity. Priority is open.
