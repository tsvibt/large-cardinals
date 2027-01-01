> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/lean/TOWERS.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 5 links remapped, 3 private links removed; working-process remarks restated or cut. Not peer reviewed.

# Replay Windows from towers of measures

27 December 2026 · [Finite rules and examples](../../results/rw/replay-windows/README.md#the-finite-question) · [Target U](../../results/rw/replay-windows/lean-handoff.md#1-the-exact-targets) · [Lean package](README.md)

**Lean proves the measurable case at depths 1 and 2.** The proof takes a single measure with well-founded tails. It assumes no determinacy, homogeneity, or flipping theorem. In particular it applies in the ambient universe given a full, well-founded model of the project's one-Woodin theory. This tower construction still requires a restricted Martin–Steel operation at all depths. The [separate Steel proof](steel/README.md) obtains the standard all-depth result from infinitely many Woodins in Mathlib’s set universe. The internal derivation $W_\omega\vdash R^*$ is open. It requires a proof about the set theory's own natural numbers.

**[Iteration and type reflection](ITERATION.md)** gives the current proof and the remaining mathematical obligations. The bounded version keeps all alphabets below the top Woodin of a finite chain. The comparison tree, simultaneous supports, rank bounds and transition laws for commuting elementary embeddings are proved. Construction and soundness of the iteration trees are open.

## Which statements have been checked?

| Theorem | Hypotheses | Conclusion over standard naturals |
| --- | --- | --- |
| [Hom.Seed.first_pair](Replay/MeasuredUpper.lean) | One seed as defined below | $Q_1,RW_1,Q_2,RW_2$ |
| [W.Measurable.first_pair and W.Woodin.first_pair](Replay/MeasuredUpper.lean) | A full well-founded rank with a measurable or a Woodin | The same four conclusions |
| [W.one_woodin_first_pair](Replay/MeasuredUpper.lean) | A full well-founded model of ZFC and the project's single Woodin sentence | Both PA formulas `feedbackAt fixed d`, for each Boolean flag and $d=1,2$, at all standard assignments |
| [W.Stack.track_pair](Replay/MeasuredUpper.lean) | A full rank with $2k$ increasing Woodins followed by a measurable and the track operation at its Woodins | $Q_d$ and $RW_d$ for both $d=2k+1,2k+2$ |
| [W.track_upper](Replay/MeasuredUpper.lean) | Full ranks with arbitrarily long finite Woodin chains and `AmbientTrack` | $Q$, $RW$ and truth of the original `Host.PA.feedback` at every standard assignment |
| [W.omega_track_upper](Replay/MeasuredUpper.lean) | One full well-founded model of the sequence theory and the track operation at its Woodins | Same diagonal conclusion |
| [W.bounded_upper](Replay/WBoundedUpper.lean) | Full ranks with arbitrarily long finite Woodin chains, and bounded diagrams in full ranks | Same diagonal conclusion, using only alphabets fitting below the top Woodin |
| [W.omega_bounded_upper](Replay/WBoundedUpper.lean) | One full well-founded model of the sequence theory and bounded diagrams in that model | Same diagonal conclusion |

Here `W` abbreviates `Replay.Refutation.Hilbert.W`. `FullRank` asks for the set axioms, well-founded membership and closure under arbitrary external subsets of each element. The domains may vary from depth to depth in `FiniteRanks`. [Chain.cap](Replay/AmbientUpper.lean) replaces the last of $2k+1$ Woodins by a measurable above the preceding ones. These are sufficient counts. No optimality is claimed.

## How the measurable proof works

For a fixed positive depth $d$, $RW_d$ means that for every positive $k$ there is a horizon $n>k$ such that every board at depth $d$ admits a winning response for $k$ rounds starting at time $k$. The diagonal $RW$ uses $d=k$. The analogous registration statements are $Q_d$ and $Q$. See the [exact definitions](Replay/Game.lean).

A [seed](Replay/ReverseProduct.lean) is a countably complete ultrafilter on a type $Y$, with any extra completeness required by the next step, and a well-founded relation $<$ on $Y$ satisfying
$$
(\text{almost all } b)\ (\text{almost all } a)\ b<a.
$$
The order of the two quantifiers matters. [FullMeasure](Replay/FullMeasure.lean) obtains this from the internal measurable in a full rank. It realizes the graph of an entire family inside a double power set. The injection of the standard naturals into the internal omega gives countable completeness.

1. [AnalyticCode](Replay/AnalyticCode.lean) constructs closed Baire witnesses for a Borel predicate and its complement simultaneously. A tag handles countable unions, a tape with countably many columns handles intersections, and another column stores the projected bit stream.
2. [KBOrder](Replay/KBOrder.lean) and [Coanalytic](Replay/Coanalytic.lean) code the search for a closed witness by an order on the naturals. The word at index $i$ is the decoded prefix if it is short enough and still possible given the visible public data, and the empty word otherwise. Compare by Kleene–Brouwer order, breaking ties by index. A genuine witness gives a descending chain of ever longer prefixes. Conversely, on failure of well-foundedness, repeatedly choose the least child whose cone still contains a node that fails Lean's accessibility predicate `Acc`. Smaller siblings have already been ruled out. Closedness turns this tape into a witness.
3. [OrderedDraw](Replay/OrderedDraw.lean) samples the first $n+1$ coordinates in this order. Inserting a new sample at any position retains the old marginals. The order used at each level depends only on the bits visible at that level.
4. [OrderedLift](Replay/OrderedLift.lean) proves that the resulting tower lifts **if and only if** the order is well founded. Going forward, the two-coordinate marginals force a lift respecting the order, so a descending chain would descend in $Y$. Conversely, recurse in the well-founded order. At a coordinate choose a value preserving largeness for every residual test that is still large. There are only countably many tests and finite lists of remaining coordinates. Countable completeness makes the choice possible. This proves the coanalytic base, corresponding to [Martin, Theorem 4.3.6](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=204).
5. [TowerTree](Replay/TowerTree.lean) constructs an auxiliary closed game by intersecting obstruction tests for rejecting plays sharing the current prefixes. The safety test discards the last reply. The [dual game](Replay/ProjectiveLevel.lean) and the [horizon argument](Replay/Upper.lean) give the finite conclusions.
6. [EvenLevel](Replay/EvenLevel.lean) saves one projection at even depth. For any starting time $a$, if every final stream eventually hits after $a$, there is a common finite end $n$ such that every stream hits in $[a,n)$. The time of the hit can depend on the stream. Otherwise an ultrafilter limit of streams avoiding success on longer and longer intervals would avoid it forever. The uniform-window predicate is a cylinder, so the last universal stream leaves a Borel predicate. The same representation hypothesis now covers consecutive odd and even depths.

## The remaining operation

At each odd public position there are $n+1$ first-player bits, $n$ replies and $n+1$ bits from every extra track. A tower assigns an ultrafilter to each level, supported on witness words of the corresponding length and coherent under restriction. It lifts if every choice of one measure-one test at each level can be met by the prefixes of a single infinite word.

[TrackFlip](Replay/MeasuredUpper.lean) asks that at a Woodin $d$, if a predicate $P$ has a strong tower closed under intersections indexed by $d$, then
$$
(x,y,z)\longmapsto\neg\exists r\ P(x,y,z{}^\frown[r])
$$
has a strong tower at each requested lower bound $c<d$. A strong tower sees just the public tracks. No game or projective hierarchy appears in this input. The measurable proof above handles the first such complemented projection of a Borel predicate. The [induction](Replay/MeasuredUpper.lean) applies this operation once per further projection.

The earlier [flip proof](Replay/FlipUpper.lean) uses a more general input. A weak tower can also see the first $n+1$ entries of a Baire sequence $u$. It accepts when **some** $u$ gives a lifting tower. [FlipAt](Replay/FlipUpper.lean) asks that, at a Woodin $b$, for each $a<b$, a weak tower with intersections indexed by $b$ has a complementary strong tower with intersections indexed by $a$. The strong tower does not see $u$. Both require countable completeness. There is no game or projective predicate in this assumption. The relevant external result is [Martin, §8.1, Corollary 8.2.8 and Theorem 8.2.9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=463). The [bounded proof](ITERATION.md) reduces the required part of this operation to `BoundedDiagrams`. Its inputs are projections of strong towers with bounded alphabets. It still requires local extensions on all public prefixes, even those with no accepting continuation, and an iteration theorem for the resulting ordinal maps.

[Descent.ranked_iff](Replay/TowerDescent.lean) gives an equivalent way to state the hard part. For a fixed public play there is one well-founded relation on finite pairs $(u{\upharpoonright}n,w)$ such that, at every possible index $u$, the child is below its parent almost everywhere at the child level. A simultaneous lift would give a descending chain. Conversely, when every index fails, choose obstruction sets separately for each index. Intersect the tests over all indices with a common prefix. A countably complete ultrafilter makes a Baire-valued function constant almost everywhere, coordinate by coordinate, so the intersection still has measure one. At each child impose all shorter tests too, using coherence. An infinite chain, even starting late, would recover a single index and witness passing all its tests. This argument avoids constructing an ultrapower. The unresolved theorem is **homogeneity of this comparison predicate**. The equivalence alone does not prove the flip.

The earlier [ReverseProduct](Replay/ReverseProduct.lean) and [WitnessTowers](Replay/WitnessTowers.lean) route still gives an independent check. A closed witness uses the principal measure while its prefix remains possible and a uniform measure thereafter. Sampling each new coordinate outermost forces a strictly descending tail after rejection. This gives weak representations of analytic sets. It uses one more Woodin than the ordered construction at fixed odd depth. [W.ranked_upper](Replay/TowerDescent.lean) and [W.omega_flip_upper](Replay/FlipUpper.lean) remain available with their original arguments.

## The internal calculation

Given a space $A$, extension relation $E$ and initial set $B$, let $P_0=B$ and

$$
P_{n+1}=\{x\in A:\neg\exists y\,(E(x,y)\land y\in P_n)\}.
$$

A witness for `Reach n p` is a set of ordered pairs containing $(n,p)$. Each pair is either the initial pair or has an immediate predecessor justifying its value. [Run](Replay/WProjectionRun.lean) permits other entries. Existence uses adjunction and Separation. Uniqueness uses induction on the model's own omega via Foundation, so extraneous entries cannot change a value. As a small independent check, enumeration over a two-element space, all 16 extension relations, four starting subsets and all $2^{12}$ candidate graphs at indices $0,1,2$ found 256 valid graphs in 262,144 cases. At each index the set of possible values was exactly the singleton computed by iteration.

[Rules](Replay/WProjectionLevels.lean) uses set relations $L(d,p)$ for weak representation of the projection of $p$ and $H(d,p)$ for strong representation of $p$. Its three clauses supply the measurable start, one flip and forgetting a track. The invariant quantifies over every entry of the sequence at once. To obtain $H(d,P_{n+1})$, take a higher entry $b$, use $L(b,P_n)$, then flip at $b$ with lower bound $d$. Forgetting the last track recovers $L(d,P_{n+1})$. The closed formula `uniform` says there is a sequence for which this propagation holds for every choice of parameters satisfying those rules.

[Iteration.total](Replay/WProjectionRun.lean) proves existence and uniqueness at every internal index. [Iteration.uniform_models](Replay/WProjectionLevels.lean) proves the sequence theory has precisely the same models when this conditional propagation statement is added. This leaves the construction of the internal tower codes and verification of the rules open.

[Iteration.graph](Replay/WProjectionGraph.lean) uses Collection for a set containing a pair at every internal natural number, then Separation to remove extraneous entries. This gives one actual set function on the entire internal omega with the exact recurrence. [Iteration.track_graph](Replay/WProjectionGraph.lean) shows how to propagate strong representations directly along that function with a single relation $H$. It needs a measurable start for the first complemented projection and a track operation between sequence entries. Both are hypotheses inside this calculation.

The next internal obligations are to construct the relations on coded streams with the actual recurrence payoff, prove the rules there, and internalize game determinacy and horizon transfer through to the arithmetic interpretation and proof calculus. Neither the external theorem nor the code propagation rule suffices on its own.

## Verification

From the Lean package directory use the pinned toolchain and Mathlib. The first builds isolate the parts that can fail independently.

```sh
lake exe cache get Mathlib.Order.Filter.Ultrafilter.Basic Mathlib.Data.Fintype.BigOperators Mathlib.Algebra.Order.Ring.Defs Mathlib.Data.Nat.Pairing Mathlib.Order.WellFounded
lake --wfail build Replay.AnalyticCode Replay.WProjectionLevels
lake --wfail build Replay.WitnessTowers Replay.FullMeasure
lake --wfail build Replay.OrderedLift Replay.KBOrder
lake --wfail build Replay.TowerDescent Replay.MeasuredUpper
lake --wfail build Replay.ComparisonUpper Replay.WFunctionPoints Replay.WFiniteTypes
lake --wfail build Replay.WSeedPoint Replay.WBranch Replay.WBoundedRanks Replay.WBoundedUpper
bash check.sh --replay
```

The full run checked revision `32fd6e08` of the private working repository with Lean and Mathlib 4.37.1. The package built with warnings treated as errors, the examples passed, all 874 axiom reports passed, and Lean's independent kernel checker replayed 253 modules. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. It checks foundational dependencies. The parameters in the theorem statements above still matter.

A later run rechecked the main package after the four list-proof compatibility edits. It also checked the [all-depth upper bound](steel/README.md) in its own package.

**Decision. Continue.** [The finite question and examples](../../results/rw/replay-windows/README.md#the-finite-question) are unchanged. All new relations occur on the proof side. The [single-game control](../../results/rw/replay-windows/one-game-investigation.md) and [prior-work comparison](../../results/rw/replay-windows/research-status.md#4-originality) remain applicable. No new claim about independence, strictness below LT or priority follows.
