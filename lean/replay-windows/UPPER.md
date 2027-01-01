> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/lean/UPPER.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 5 links remapped. Not peer reviewed.

# Replay Windows upper bound

**Earlier two-input approach, first drafted at `5d36168`.** Both paths have since been compiled and replayed. The [tower proof](TOWERS.md) proves the coanalytic base and sharpens the count at even depth. This page explains the two original representation hypotheses.

27 December 2026 · [Lean package](README.md) · [Finite rules and example](../../results/rw/replay-windows/README.md#the-finite-question) · [Target U](../../results/rw/replay-windows/lean-handoff.md#1-the-exact-targets)

The original [proof from PD](Replay/Upper.lean) and the results below are checked in the current package. See the [verification record](TOWERS.md#verification) for the exact revision and run.

**The open target is still** $W_\omega\vdash R^*$ under the interpretation of arithmetic in set theory. Here $W_\omega$ uses the [rank-segment Woodin formula](ONE-WOODIN.md#the-first-order-woodin-sentence), and $R^*$ is the existing direct feedback sentence `Host.PA.feedback`. Neither the Martin–Steel representation argument nor the entire game argument inside a possibly nonstandard set universe has been formalized. All names beginning with `W.` below are in `Replay.Refutation.Hilbert`.

## What to check first

From this directory, with the pinned Lean and Mathlib versions available, run

```sh
lake exe cache get Mathlib.Order.Filter.Ultrafilter.Basic Mathlib.Data.Fintype.BigOperators Mathlib.Algebra.Order.Ring.Defs Mathlib.Data.Nat.Pairing Mathlib.Order.WellFounded
lake --wfail build Replay.WInternalUpper Replay.ProjectiveLevel
lake --wfail build Replay.AmbientUpper
bash check.sh --replay
```

This stage added 66 theorem names to the audit. The first build isolates two independent paths. The final check covers the package, examples, axiom reports and kernel replay. Check the theorem types as well as the audit, since the two external representation hypotheses are arguments.

## Two conclusions with different scopes

| Entry point | Hypotheses | Conclusion |
| --- | --- | --- |
| [W.supplied_models](Replay/WInternalUpper.lean) | Any nonempty membership structure | The set theories with `infinitelyMany` and with `supplied` have the same models. This includes models with nonstandard natural numbers. |
| [W.Stack.fixed_upper](Replay/WoodinUpper.lean) | $n$ increasing Woodins followed by a measurable, plus `RepresentationInputs R` | $Q_{n+1}$ and $RW_{n+1}$ over the standard naturals. |
| [W.upper](Replay/WoodinUpper.lean) | A model of the single sequence axiom and ZFC, plus the **external** representation inputs at that same membership relation | $Q$, $RW$ and truth of $R^*$ at every standard assignment. |
| [W.ambient_upper](Replay/AmbientUpper.lean) | For each standard $n$, a well-founded full set universe with $n+1$ Woodins, plus the external representation results for such universes | The same three standard conclusions. The domains may vary with $n$. |

### Inside arbitrary models

[WSequence](Replay/WSequence.lean) uses a single set graph on the internal $\omega$ whose values are strictly increasing Woodins. [WInternalUpper](Replay/WInternalUpper.lean) adds a first-order clause requiring a measurable above each initial segment, including the last entry. The quantifier over the length is inside the sentence. The proof of the extra clause does not need either representation theorem.

For a Woodin $\delta$ and a requested lower bound $b<\delta$, choose $A=\{b\}$ and strength $\alpha>b,\kappa$. Agreement on $V_\alpha$ gives $b\in j(A)$. Elementarity gives $j(A)=\{j(b)\}$, hence $j(b)=b$. Since $j(\kappa)>\alpha$, this forces $b<\kappa$. The same embedding supplies
$$
 U=\{X\subseteq\kappa : \kappa\in j(X)\}.
$$

[WMeasureRank](Replay/WMeasureRank.lean) bounds the rank of **the entire graph** of a family of subsets of $\kappa$ indexed by $i<\kappa$. [WMeasure](Replay/WMeasure.lean) uses Separation with the embedding graph as a parameter. To prove completeness, move the statement that an intersection is contained in $X$ to the target and evaluate it at $\kappa$. The image of $i$ is $i$ and every index below $i$ is fixed. The original family may be externally infinite. The other clauses give unboundedness of each member of the filter, decisions on two-set covers and membership of $\kappa$ itself. [WMeasurables](Replay/WMeasurables.lean) applies this to a higher Woodin in the sequence.

The [climb](Replay/WInternalUpper.lean) lemma handles an induction on **internal** depths for a definable property $P(n,a)$. Its invariant quantifies simultaneously over every entry $a$ of the sequence. At a successor it uses the preceding depth at a strictly higher entry. One still has to supply a set-language formula and its meaning, together with the base and step. In particular, the external predicate `Hom.Below` cannot simply be substituted here.

### From homogeneous systems to the game

At positive depth $d$ the public payoff starts with an existential real. To use a $\Pi^1_d$ theorem without increasing $d$, [ProjectiveLevel](Replay/ProjectiveLevel.lean) uses the game
$$
 D^*(x,y)=\neg D(y,\operatorname{tail}(x)).
$$
If the first player wins this game, removing its dummy opening bit gives a second-player policy in the original. If the second player wins, feed it a fixed opening bit. The response to the padded stream is strictly causal. The pullback of a cylinder uses one more bit. Complementing one real projection per step now reaches exactly the required level.

[ClosedGame](Replay/ClosedGame.lean) proves the closed auxiliary game by splicing strategies. If every opening can be answered by forcing a finite failure, the answers and continuation policies combine into a single blocking policy. Otherwise the first player can stay outside all such positions. [Homogeneous](Replay/Homogeneous.lean) projects the winning first policy by forgetting witnesses. For the other side, choose the reply with a measure-one set of witness prefixes. If that public play is positive, simultaneous lifting supplies a single witness meeting every reply condition and staying on the tree. This contradicts finite failure. This is the binary specialization of [Martin, Theorem 4.3.5, pp. 202–203](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=203).

[HomSystem](Replay/HomSystem.lean) indexes nonempty levels by the prefix just before a public reply. Level $n+1$ sees $n+1$ first-player bits, $n$ second-player bits and $n+1$ bits from each extra track. It imposes support, projection, coherence and simultaneous lifting. The first move contains no second-player bit. Each further move contains the preceding second-player bit. Finite arities are kept separate by the length of the track list. The passage to the closed game tests an odd position after the reply, discarding the last reply bit for that test.

The [independent finite check](check-swap.mjs), runnable with `node check-swap.mjs`, enumerated all 65,536 payoffs on pairs of two-bit words. It tested every winning policy in the swapped game with three first-player moves, starting with a dummy bit, and two second-player replies. The payoff ignores any further reply. All 583,680 winning policy instances transferred to the other side. This check concerns timing only.

### Exact external inputs

[RepresentationInputs](Replay/WoodinUpper.lean) has two fields. Both quantify over ambient Lean bit streams, arbitrary parameters, and the homogeneous systems on the corresponding tracks.

* **Base.** At a measurable $k$, a complemented projection of a Borel predicate has systems of every required completeness below $k$. Compare [Martin, Theorem 4.3.6](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=204).
* **Step.** At a Woodin $k$, taking the complemented projection of a predicate with a $k^+$-complete system yields systems of all required completenesses below $k$. This combines the projection to weak homogeneity and [Martin, Theorem 8.1.3 and Corollary 8.2.8, applied in Theorem 8.2.9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=464).

At a bound $b$ the predicate `Below` requests, for each $a<b$, a system closed under intersections indexed by the members of $a$. The system may depend on $a$. For a lower Woodin $k<b$ take $a=k$ before using the step. Thus the base supplies level one and each step consumes exactly one Woodin. Only the positive diagonal depths are needed.

The application of the Woodin step to these exact tracks, paired-predicate rank embeddings and membership universe remains external. A countable model's measure on its coded subsets does not give an ultrafilter on all external subsets. `W.upper` consequently takes the representation fields explicitly at $R$. `W.ambient_upper` restricts their application to well-founded domains closed under all external subsets of each set. The intended ambient comparison uses sufficiently high inaccessible rank segments for successively longer finite lists. That comparison, including the availability of the segment witnesses in those ranks, is also outside Lean.

## Next proof obligations

1. Derive the restricted `TrackFlip` operation from the project's segment Woodin hypothesis. The [direct construction](Replay/Coanalytic.lean) now supplies the measurable base in the tower formulation.
2. For the internal target define the single set-language predicate for systems at level $n+1$, bounded below $a$, and verify its meaning for arbitrary internal $n$. Instantiate `climb` with the two representation steps expressed in that same universe.
3. Internalize the closed game, witness elimination, and the [finite-horizon transfer](Replay/Upper.lean). Interpret the resulting sentence on the model's own arithmetic, including its own finite words and strategy codes. Relate it to $R^*$ and discharge the proof-calculus step.

**Decision. Continue.** The [finite game](../../results/rw/replay-windows/README.md#the-finite-question) has no added rules or parameters. Saved choices, actual feedback and common inspections are unchanged. The tree, filter and membership codings appear only in the proof. The [single-game control](../../results/rw/replay-windows/one-game-investigation.md) and [prior-work comparison](../../results/rw/replay-windows/research-status.md#4-originality) still apply. This approach makes no new claim of independence, strictness below LT, or priority.
