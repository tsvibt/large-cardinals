> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/lean/ITERATION.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: open. Changes at import: 5 links remapped. Not peer reviewed.

# The Woodin step in Replay Windows

[Upper bound overview](TOWERS.md) · [The finite game and examples](../../results/rw/replay-windows/README.md#the-finite-question) · [Formal target U](../../results/rw/replay-windows/lean-handoff.md#1-the-exact-targets)

**The external upper bound is reduced to `BoundedDiagrams` for full ranks.** The preceding [measurable argument](TOWERS.md) proves $RW_1$ and $RW_2$ in the standard naturals without any diagram hypothesis. At arbitrary depth [WBoundedUpper](Replay/WBoundedUpper.lean) proves

$$
 \mathrm{FiniteRanks}\ \land\
 \big(\forall D,R\; (\mathrm{FullRank}(R)\to\mathrm{BoundedDiagrams}(R))\big)
 \quad\Longrightarrow\quad Q\ \land\ RW.
$$

The result includes truth of the original `Host.PA.feedback` at every standard assignment. `omega_bounded_upper` gives the same conclusions for a single full, well-founded model of the sequence theory with `BoundedDiagrams` at that model. The proof still needs an iteration construction and a theorem excluding simultaneous descent. No proof of the interpreted sentence inside $W_\omega$ is claimed.

## Which towers enter the missing theorem?

Let $d$ be the **highest** Woodin of the current finite chain. Say that an alphabet fits below $d$ if it injects into a set in $V_d$. [WAlphabet](Replay/WAlphabet.lean) proves closure under finite words and the label operation $Y,K\mapsto(\mathrm{List}(Y)\to K)$. To code a word, take the function on the natural numbers returning either the letter at that index or an end marker. To code a function on an injected domain, extend it along a left inverse and use fullness to realize its graph. All graphs in the family have a common bound in a larger limit rank still below $d$.

The earlier measurable base used the ambient domain as the alphabet. `Measurable.small_seed` restricts it to the members of a measurable $\kappa<d$, sending any point outside $\kappa$ to the internal $\omega$. This preserves completeness and the tail comparisons. The new base thus fits. In `Chain.bounded` the highest Woodin stays fixed as each lower Woodin $b$ is used.

For each such $b<d$, the input is a strong tower at $b$ on an alphabet $Y$ fitting below $d$. Forget one public track. Fix a system of supports for the resulting weak tower and request completeness indexed by $a<b$. `BoundedDiagrams` must produce a frame with the soundness property and the local extension data described below, using a well-founded comparison scale $K$ which also fits below $d$. The resulting alphabet $\mathrm{List}(Y)\to K$ then fits, so the same argument can be used again. `BoundedDiagrams.step` checks this transition. The input also includes arbitrarily high bounds on ranks of node relations below $d$, supplied by the following theorem.

**The rank bound is proved.** [SeedImage.bounded_ranks](Replay/WBoundedRanks.lean) chooses a measurable $\lambda<d$ above any specified threshold and high enough to contain a level into which $Y$ injects. The external measure on $\lambda$ admits intersections indexed by every lower $V_i$. Use induction on $i$. For a function taking values in $V_i$, almost all its values are subsets of a single lower $V_j$ by completeness over $i$. By induction the membership bits on all of $V_j$ are simultaneously constant almost everywhere. Therefore the function itself is constant almost everywhere. The argument also covers finite words by first fixing their length, then each letter. So the measure admits intersections indexed by pairs of finite tape and witness words. Intersecting the tails above the predecessor ranks now provides a strict upper bound below $\lambda$ at each step of well-founded recursion. The same $\lambda$ works for every well-founded relation on the nodes. This gives `Coding` below.

[ComparisonUpper](Replay/ComparisonUpper.lean) also contains the alternative `DiagramsAt.track`, `diagrams_upper` and `omega_diagrams_upper` without an alphabet restriction. A fixed set model need not code arbitrary Lean types. The bounded proof avoids that requirement and asks for a size bound on the output scale.

## What is proved on the tower side

Let $T$ be a weak tower. Fix a public play $p$, consisting of the two players' bit streams and the other free tracks. A Baire tape $u$ selects a sequence of measures $\mu_{p,u,n}$ on words over $Y$ of length $n+1$. A lift meets one arbitrary measure-one requirement at each level by the successive prefixes of a single infinite word. Acceptance means some tape has a lift.

**1. An actual tree for the complement.** For a well-founded relation $<$ on $K$, a tree coordinate is a function from finite $Y$-words to $K$. Give every nonempty tape word $v$ a slot by encoding its reversal. Its slot is at least its length and strictly follows the slot of its parent. Reading a branch as a table $f_v$ of such functions, the test imposed at the slot for $v=u\upharpoonright(n+2)$ is

$$
 f_v(w) < f_{v^-}(w\upharpoonright(n+1))
 \qquad\text{for }\mu_{p,u,n+1}\text{-almost every } w.
$$

[ComparisonTree](Replay/ComparisonTree.lean) checks the dependencies on the finite public window and the finite tape word. Although the definition quantifies over tapes, only the word at the scheduled slot matters. Along an accepting tape the lift meets these comparisons and gives an impossible descent. Conversely, [Descent.ranked_iff](Replay/TowerDescent.lean) supplies a well-founded relation on pairs of tape words and witness words. Use the disjoint union of all such well-founded relations on that one set, tagging each node with its relation. This gives one rank alphabet for every public play. `tree_iff` proves that a branch exists exactly at rejected plays. It does not supply measures on the comparison tree. The representation uses actual functions in place of equivalence classes of representatives.

**2. Supports with pointwise descent.** [TowerSupport](Replay/TowerSupport.lean) chooses obstruction tests for every failing pair $(p,u)$. All tests for pairs sharing the given finite observations are imposed together, including tests for all earlier prefixes. This still has full measure. If the intersection failed, choose a counterexample play and tape at every offending node. Countable completeness makes each selected bit and integer constant almost everywhere, including the number of free tracks. This contradicts largeness of the test for the resulting fixed play and tape. Thus the new supports characterize liftability. When $p$ is rejected one well-founded relation decreases at *every* supported edge for every tape. No exceptional null set has to be avoided later.

**3. Rank transport.** [RankTransport](Replay/RankTransport.lean) separates the ordinal maps from their distinguished points. A point supplies a measure and the values of rank functions at that point. A strict comparison holding almost everywhere gives a strict comparison of values. For an older rank function, evaluating its pullback to a longer word gives its old value transported by the intervening map. This is the condition `Factor`.

The even nodes form a sequence. The odd nodes form the forest of nonempty tape words. A simultaneous descent assigns a value to each node that is strictly below the transported parent value at every edge. The odd value is indexed by the finite word, so different infinite continuations cannot give it different values. `Sound` rules out such a joint assignment. A well-founded branch suffices by `sound_of_branch`.

**4. From local extension to a strong tower.** [ComparisonStep](Replay/ComparisonStep.lean) chooses the next state from the public window and the preceding state. The defining recursion cuts back the window before it reads the old state. This ensures that overlapping plays really do share the same choices. Adjacent projections imply full coherence. The odd points already recorded remain fixed. The new even point has to pass only the currently scheduled comparisons. If the even tower lifts, it therefore gives a comparison-tree branch and $T$ rejects. If $T$ rejects and the even tower also fails, the two obstruction ranks give simultaneous descent via `odd_descent` and `even_descent`. Soundness excludes this. The proof makes no use of an infinite branch assumption on the newly constructed measures.

## What the Woodin hypothesis now gives

For these lemmas $d$ is any Woodin in the project's rank-segment sense. In an application to a lower step it may be the lower Woodin $b$ above. Write $V_t$ for the level in the membership structure and $Z$ for the set axioms. The statements here use $Z$. The results on types and external measures also take `FullRank`, which adds well-foundedness and every external subset of each set.

**A bound and a predicate at the same time.** Given $A\subseteq V_d$ and $b<d$, [Woodin.segments_above](Replay/WMarked.lean) gives a measurable $\kappa\in(b,d)$ strong for $A$ at every requested strength $\kappa<i<d$ and every source height $t>d$. Code the elements of $A$ as pairs $(x,x)$ and adjoin $b$ as the only ordinal. Agreement at a sufficiently high level forces the embedding to fix $b$. Moving $\kappa$ past that level forces $\kappa>b$. Two extra ranks suffice to recover agreement with the original predicate. This proof works even in an externally ill-founded model.

**A function test.** For every internal $f:d\to d$ and every bound $b<d$, [Woodin.function_points](Replay/WFunctionPoints.lean) proves that such a measurable $\kappa>b$ can be chosen with $f[\kappa]\subseteq\kappa$. For every source height $t>d$ there is a segment $j:V_t\to M$ with

$$
 j(f)(\kappa)=f(\kappa),\qquad V_{f(\kappa)}\subseteq M.
$$

The graph of $f$ is a predicate on $V_d$. For each $x<\kappa$ take a strength high enough to see the pair $(x,f(x))$. Since $j(x)=x$, functionality then forces $j(f(x))=f(x)$. Choosing the strength above $f(x)$ puts that fixed value below $j(\kappa)$ and rules out $f(x)\ge\kappa$. The equality at $\kappa$ uses direct agreement on the pair, without assuming $\kappa$ fixed.

**Types over a lower rank.** Fix the source level $V_t$, a sequence $s$ of parameters there and $b<d$. [Woodin.type_reflection](Replay/WTypeReflection.lean) and [Woodin.finite_types](Replay/WFiniteTypes.lean) give a measurable $\kappa\in(b,d)$ before one specifies $i$. For each $\kappa<i<d$ there is one segment $j:V_t\to M$ with $V_i\subseteq M$ preserving the following truth values for all standard formulas $\varphi$ and finite lists of substitutions from $V_i$.

$$
 V_t\models\varphi(\vec x,s)\quad\Longleftrightarrow\quad
 M\models\varphi(\vec x,j\circ s).
$$

The low constants $\vec x$ on the right are literally the same sets, including those moved by $j$. Ordinary elementarity alone would replace them by their images. The first proof codes truth with a single literal parameter and an index in the internal $\omega$. It moves a separate implication for each formula and uses the negative formula for the reverse direction. The second proof pairs parameters in a larger limit rank below $d$ and uses a fresh variable to undo each pairing. This yields one segment for all the lists at the requested rank. There is no internal truth predicate for nonstandard syntax here.

## From segments to points

[SeedImage.family](Replay/WSeedImage.lean) starts with an arbitrary $p\in j(X)$. For an external predicate $E$ on the domain, the derived ultrafilter is defined by

$$
 E\in\mu_p\quad\Longleftrightarrow\quad
 p\in j(\{x\in X:E(x)\}).
$$

When $X\in V_c$ for a limit $\kappa<c<t$ and $\omega<\kappa$, this ultrafilter is countably complete and admits intersections indexed by the elements of any internal ordinal below $\kappa$. Fullness makes each restricted predicate and the graph of any such family available in the source. The graph rank bound is important because the family can be chosen externally. `project` proves the pushforward formula for every map represented in the source at the support and its image seed.

[SeedImage.value_exists](Replay/WSeedValue.lean) moves the graph of an arbitrary external function with bounded range. If $f(x)\in g(x)$ almost everywhere, `value_lt` proves $j(f)(p)\in j(g)(p)$. The equality for compositions is independent of the choices of graph representatives.

[SeedImage.point](Replay/WSeedPoint.lean) decodes the support into words and supplies the actual `Comparison.Point`, including `respects`, and both completeness properties. It takes `Coding` as an explicit hypothesis. This is a common internal bound for ranks of well-founded relations on pairs of finite tape words and finite witness words, with a strictly increasing assignment for each relation. The bound and the support must fit in the source as in the preceding paragraph.

For the transition theorem take two embeddings $j_0,j_1$ from the same source, an elementary map $e$ between their transitive targets with $ej_0=j_1$, and a projection $\pi$ decoding to truncation of words. Suppose

$$
 j_1(\pi)(p_1)=e(p_0).
$$

Then `SeedImage.transition` proves both `Projects` and `Factor`. Indeed membership of $p_0$ in a moved set is equivalent to membership of $e(p_0)$ in its further image. For each old rank function $f$ the new evaluation is

$$
 j_1(f\circ\pi)(p_1)=j_1(f)(e(p_0))=e(j_0(f)(p_0)).
$$

This proof covers a given commuting triangle. Building the triangles simultaneously along the two parts of the tree is a further problem.

## What suffices on one branch

[SeedImage.iterable_of_cones](Replay/WBranch.lean) proves the iteration condition if each allowed run has an even or odd branch whose transitive models map coherently into a common well-founded relation. These comparison maps need only preserve strict membership and commute with the branch maps. The maps used by `transition` are total on the ambient domain, extended by the identity outside each model. A purported descent which never enters a branch model is an ordinary membership descent. Once it enters, transitivity keeps it inside and the comparison maps send its tail to a descent in the common relation. Constructing such a branch, or giving a direct proof of soundness without one, remains open.

## Remaining work

1. **Extension.** Construct the finite iteration trees, elementary maps, and points. Verify `Construction.start` and `advance`, including the scheduled comparisons, the support membership on the odd side and preservation of previously recorded points. Choose a scale fitting below the upper Woodin and realize the appropriate evaluations. The type theorem above has target $M$. Any use of a particular extender ultrapower, or agreement with a designated height inside that ultrapower, needs its own argument.
2. **Iteration.** Prove `Frame.Iterable` for those maps. Well-foundedness of each individual target does not by itself prevent a descending sequence measured against changing maps. The sufficient condition just proved still requires a branch and the coherent maps into a well-founded target.
3. **Formal target U.** Even a proof of `BoundedDiagrams` for these models would so far establish the diagonal statement over standard naturals. For $W_\omega\vdash RW$ one still needs the set theory's own stream codes, payoff recursion, proof of the rules used in [the internal calculation](TOWERS.md#the-internal-calculation), and transfer of winning strategies to horizons for arbitrary internal inputs, down to the interpreted arithmetic sentence.

The mathematical reference is D. A. Martin, *Determinacy of Infinitely Long Games*, especially [type reflection in §6.3](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=356), [the one-step argument](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=362), [§7.4 on iterations](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=403), and [the proof of Theorem 8.2.7](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=452). The Lean statements above use the project's own embeddings on rank segments.

**Decision. Continue.** The [complete finite statement and worked example](../../results/rw/replay-windows/README.md#the-finite-question) remain unchanged. Challenger can reopen a play before any whole-word move and the resulting outputs must pass one common inspection schedule. Removing whole-word alternation removes the repeated complemented projections from this upper argument. This does not prove a separation. See [the one-game control](../../results/rw/replay-windows/one-game-investigation.md) and [prior work](../../results/rw/replay-windows/research-status.md#4-originality). No iteration data enter a finite board or strategy. Independence from ZFC, strictness below LT, and priority remain open.
