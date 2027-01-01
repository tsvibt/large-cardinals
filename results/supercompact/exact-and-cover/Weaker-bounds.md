> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rank-exact-cover, commit 7c345ed10832, path jobs/2026-12-30-rank-exact-cover/Weaker-bounds.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for two claims, which are checked by a second reader (Claude, claude-opus-5-6), assuming only textbook theorems: the theorem of section 1, that over PA Σ⁰₁ soundness of the finite-degree scheme gives Shared Team Prices, and Private Team Prices for the version without normality; and Shared implies Private (section 5). Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-pv-sh-finite-compactness-upper-summary.md](../../../reviews/2026-12-31-claude-pv-sh-finite-compactness-upper-summary.md), for those two claims only.

# Weaker upper bounds for Team Prices and common-source copies

30 December 2026 · Paper results

The main distinction is between an improvement in **proof strength for the full statement** and a **change to the combinatorial construction**. For full Shared the first is strict. For the second, we have partial results describing which comparisons and which requirements on marks are costly. I have no reduction of full Shared to one strongly compact cardinal.

| Finite question | Sufficient condition obtained here |
|---|---|
| [Full Shared](team-prices.md) | Arithmetic 1-consistency of the separate finite-degree supercompactness axioms over a fixed finite base |
| Full Private | The analogous fine-ultrafilter bound, with no normality |
| Shared with [a closure condition on reading successful owners](shared-combinatorics.md) | The Private bound |
| Shared with [weaker constraints on the marks](shared-models.md) | Finite ineffability levels |
| [Common-source Exact](common-source.md) | [Regressive ω-Erdős property](source-exact.md) using a board of names |
| Common-source Cover | The same, with a simpler [direct construction](source-cover.md) |

The original lower bound via the plain Friedman fragment still applies to both full families. I found no stronger consistency lower bound or separation between the variants. The prices-only control of [Strength, §7](Strength.md) also allows arbitrary feedback from failed teams as long as successes are hidden.

## 1. A strict proof-theoretic improvement for both full Team Prices principles

Define $D_m^s$ to say that for some regular uncountable $\kappa$ there is a normal fine $\kappa$-complete ultrafilter on $P_\kappa(\beth_m(\kappa))$, starting with $\beth_0(\kappa)=\kappa$. Define $D_m^p$ by omitting normality. Fix $x=s$ for Shared or $x=p$ for Private. The previous localized upper bound was

$$
 U_x=\mathsf{ZFC}+\bigl(\forall m\ge1\ D_m^x\bigr).
$$

Let $F$ be a sufficiently large **fixed finite fragment** of ZFC. Below we specify how much of the proof it must cover. Put

$$
 T_{x,F}=F+\{D_{\bar m}^x:m=1,2,\ldots\}.
$$

The braces are an axiom scheme. Use the usual effective coding of the uniform formula with numerals substituted. For $T$ write $1\text{-Con}(T)$ for soundness of its arithmetic $\Sigma^0_1$ theorems, interpreted on $\omega$.

**Theorem.** For the unmodified statements there are paper reductions

$$
 \mathsf{PA}\vdash 1\text{-Con}(T_{s,F})\ \longrightarrow\ \mathrm{Shared},
 \qquad
 \mathsf{PA}\vdash 1\text{-Con}(T_{p,F})\ \longrightarrow\ \mathrm{Private}.
$$

In each case $U_x$ proves there is a transitive set model of $\mathsf{ZFC}+1\text{-Con}(T_{x,F})$. In particular the latter is strictly weaker in consistency strength under the usual consistency hypothesis. For Shared one can also make the strict comparison with the more familiar scheme having **all** of ZFC as its base, as proved in §2.

### The finite-degree calculation

Here is an explicit sufficient index. For order $n\ge2$ put $r=2n+2$ and

$$
 m(n)=4+r(r+1).
$$

No optimization is intended. In ZFC one proves uniformly in $n$ that $D_{m(n)}^x$ suffices for that instance. Use the [ordinal proof](team-prices.md), as follows.

* Use a long segment of size at most $\beth_{m(n)}(\kappa)$. All the players at any particular face inject into that cardinal. Project the fine ultrafilter to the small subsets of the player set by intersection and relabeling. This preserves completeness, fineness and any required normality.
* At a successful price choose one serving row and an internal assignment for each small group. For a fixed player the groups containing it form a large set. In Shared the owner is in the group, so normality fixes the owner on a large set. For Private it is already fixed. There are now fewer than $\kappa$ possible token indices, so completeness fixes the token. Intersecting two large sets provides the common row. At a cheaper threshold, keep one miss for each row from a single bad small team and index as in the original proof. This construction settles all the records on which later offers depend.
* At the high thinning step each arity through $r$ uses at most $2^\kappa$ colors. These include complete tables with low parameters and the tests of membership in marked failure teams. To retain $\rho$ homogeneous points at arity $i$ it suffices to start with $\beth_{i-1}(\max(\rho,2^\kappa))^+$ by Erdős–Rado. Working backwards from $\kappa^+$ costs at most $1+\sum_{i=1}^r i$ beth steps. Our displayed bound also leaves room for an initial segment and endpoint conventions. Leave $\kappa$ intermediate points around each of the final high marks so that a free coordinate cannot occur in a team of size $<\kappa$. A normal measure at $\kappa$ for the low thinning is obtained from the fine ultrapower by its critical point, even for Private. Indeed the seed covering all point images has internal size below $j(\kappa)$, forcing $j(\kappa)>\kappa$, and completeness fixes smaller ordinals. Choose low marks above the finitely many index bounds.
* In the descending cut each positive choice uses its actual earlier records and a supporting row for each required pair. Negative witnesses are kept for each active cheaper threshold and row, activating indices only at or below the row. New records cannot manufacture offers, since the finite structure is a restriction of the solved one. See the three steps of the original cut for the order of activation. No restriction on success feedback, failure feedback or the two marked clauses was made.

All these arguments give **one finite ZFC proof with a free natural-number parameter** for each of the two variants. Take $F$ to contain the finitely many axioms used in both proofs, including the axioms needed to identify the finite check with its arithmetization. One may use any fixed sufficiently large finite fragment containing these axioms. This specifies existence of a finite base, without claiming a minimal separation or replacement complexity.

For each numeral $n$ we can now produce a proof of the existential instance using only $F$ and the single axiom $D_{\overline{m(n)}}^x$. Proof generation and verification of these proof codes are primitive recursive by substitution and the fixed polynomial calculation. The check of a finite board, all tables and the finite lists of labels is primitive recursive. Thus even just soundness of the separate one-axiom theories for arithmetic existential sentences suffices. This gives the syntactic PA argument. In particular 1-consistency of the whole scheme suffices. This use of PA is a metamathematical proof, without a formal proof file.

### Why the improvement is strict

Work in $U_x$. Given any proof in $T_{x,F}$, only finitely many numeral instances occur. By reflection for the fixed fragment $F$ and the **one formula** $D^x(m)$ with a parameter, take a sufficiently large $V_\gamma$ agreeing with the universe on these formulas. It contains the true $\omega$. It satisfies $F$ and every needed degree instance. Thus a proved arithmetic $\Sigma^0_1$ sentence is true. This argument is uniform in proof codes because neither the complexity of $F$ nor that of $D^x(m)$ varies. Reflection for an unbounded set of ZFC axioms could not be used in this way.

Now take any inaccessible $\delta$, available from either degree hypothesis. The arithmetic soundness assertion is absolute to $V_\delta$. Consequently $V_\delta$ models $\mathsf{ZFC}+1\text{-Con}(T_{x,F})$. The strictly weaker comparison uses the model of the **new upper bound theory**, independently of which particular Team Prices sentence it proves.

This is an arithmetic reduction in assumptions. It has general applicability to local large-cardinal proofs. It does not identify a new low large cardinal whose actual ultrafilters could be substituted for supercompactness in the construction.

## 2. A cleaner strict comparison for unrestricted Shared

Let $T_s=\mathsf{ZFC}+\{D_{\bar m}^s:m\ge1\}$, with **full** ZFC. Then

$$
 U_s\ \vdash\ \text{there is a transitive model of }\mathsf{ZFC}+1\text{-Con}(T_s),
 \qquad
 \mathsf{PA}\ \vdash\ 1\text{-Con}(T_s)\longrightarrow\mathrm{Shared}.
$$

The second implication follows from §1. Here is a separate proof of the first, avoiding reflection for a variable list of ZFC axioms.

In $U_s$, fix $m$ and take $\kappa$ witnessing degree $m+4$. Set $\lambda=\beth_m(\kappa)$, $\tau=\beth_{m+4}(\kappa)$. The normal fine ultrapower $j:V\to M$ at $\tau$ satisfies $j(\kappa)>\tau$ and $M^\tau\subseteq M$. The latter follows by coding the sequence of representatives and evaluating in the target with the increasing enumeration of $j\,''\tau$, which is the normal seed as a set.

$M$ contains a genuine witness to $D_m^s$ at $\kappa$. In fact the target agrees on all beth levels through $m$, contains $P_\kappa\lambda$ and its full power set, and contains the projected normal fine measure. For size accounting, $|P_\kappa\lambda|\le 2^\lambda$, the algebra of subsets has size at most $2^{2^\lambda}$, and the measure is a collection of at most that many sets. Build these objects inside $M$ by closure, starting with the individual subsets of $\lambda$. The cardinal computations through the relevant levels agree since the needed enumerations and comparison maps also fit. The measure properties hold there by the actual measure properties and agreement on the underlying sets.

Thus $M$ sees a witness to $D_m^s$ **below** $j(\kappa)$, and by elementarity there is one below $\kappa$ in $V$. Since $\kappa$ is inaccessible, $V_\kappa$ models ZFC with all the degrees up through $m$, by projection of that smaller witness. This reasoning is uniform in $m$. For an arbitrary proof from the scheme $T_s$ take $m$ at least the largest index used. The transitive model just built certifies its arithmetic soundness. As before, take any inaccessible rank to obtain a model of ZFC with the arithmetic soundness statement. In fact this works for soundness at every arithmetic complexity under a uniform truth definition in set theory.

The closure step is a reason to distinguish Shared from Private here. I do not assume that a fine, possibly nonnormal, ultrapower contains the projected measures as sets. The finite-base argument of §1 works for both.

## 3. What happens if we try to eliminate normality?

The two auxiliary papers address different parts of the full problem.

* [Moving a successful owner's high coordinate](shared-combinatorics.md) uses a nonnormal fine ultrafilter. One can keep the owner's entire low data and the order of several high owners while the first coordinates themselves temporarily occupy cuts. This proves a strong-compactness bound under the closure condition of that paper. An equality test against a newly activated row can invalidate an earlier failure certificate in the unrestricted problem.
* [Partial assignments on any ordinal segment](shared-models.md) gives a simultaneous extension property for arbitrary success and failure feedback. No compactness at the size of that segment is required. The outstanding issue is a single extension with all the marked conditions.

Here is a general warning about the second approach. Replace the records by a single unary label on high vertices taking values strictly below $a=\kappa$, and require distinct values for distinct vertices. For each infinite $\nu<\kappa$ the partial injections of size at most $\nu$ have exactly the indicated extension property, on high sets of any cardinality. One can always use fresh values. Yet in a hypothetical coloring of the pairs $\{a,h\}$ by these labels, any three high marks would violate the marked bound for $d=2$. Thus an argument using only the abstract extension property, without additional information on how the prices arise, cannot prove the original marked conclusion. This example is not asserted to be a Team Prices rule.

A separate warning concerns the high owner construction. In a negative test a hypothetical new row can use records from different lower heights. Correctness of each selected positive offer on the finite restriction is insufficient to rule it out. This is the reason for the monotonicity hypothesis in that paper.

## 4. Why common-source Exact can come down much further

Both common-source formulations follow from the regressive $\omega$-Erdős hypothesis stated in [the Cover proof](source-cover.md). The normal-measure proof there places it strictly below a measurable in consistency strength. In particular, assuming consistency, neither common-source formulation implies the consistency of ZFC with a measurable cardinal over ZFC.

The [independent reflection argument](source-reflection.md) explains a limitation of the older approach. Even a certain two-mark instance of its genuine hereditary-size embeddings would give a transitive model with a supercompact. The newer approach uses elementary maps between **ground** structures that become available in a generic extension. What has to be true in the final board is preservation of a finite list of scores and graph tests. The exact inverse is present in this board because graphs generated by a collapse are allowed at a sufficiently high level. The maps at earlier heights are handled by separate finite forcing decisions. The delicate points are joint realization of those decisions and preserving undefinedness on points added after deciding the scores. See [the Exact proof](source-exact.md) for both steps.

This method has a specific limitation for Team Prices. In the map problem the test ignores the identity of a letter, so a fresh copy of a letter with the same graph is harmless. Shared requires a **single** chosen token for each listed player on a given face. Several later records can refer to that same choice. Treating differently realized choices as independent copies would change the question.

## 5. Which comparisons survive?

The finite Shared question implies Private by restricting the admissible offers to a player's own tokens. Team membership then makes the private negative test exactly the shared negative test on that rule. For common-source copies Exact implies Cover by definition. The common-source lower reduction to the original return maps is given in [the original note](common-source.md). The original and Team Prices reductions to [Friedman's Lemma 5.3](https://arxiv.org/pdf/math/9811187#page=38) use the plain part. The use of the downstream published proof to obtain consistency of the recursive finite-subtlety scheme is specified in [Strength, §6](Strength.md).

These are paper proofs. No claim of equality with the arithmetic upper bounds or separation of the two suffixes is intended.
