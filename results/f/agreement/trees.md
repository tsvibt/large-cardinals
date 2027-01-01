> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-agreement/trees.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# A common set of splitting levels for trees of reflecting approximations

Use the [open-rank factorization][F] and the [trace lemma][T]. Assume $i:V\to M$ is the set-derived factor with critical point $r$, $i(r)=a$, $i(a)=\sigma$, $V_\sigma\subseteq M$ and $S=i\,''a$ cofinal in $\sigma$. Write $h=i|V_a$. Let $\mu$ be any normal measure on $a$. We assume $a$ is inaccessible, as are $r$ and $\sigma$ in the corresponding source and target models. Work with families $B\subseteq\mathcal P_r(a)$ belonging to **every** normal fine $r$-complete measure there. This suffices for the weak reflection question by [T, §1][T] when $r$ is supercompact up to $a$, as in the application.

## 1. Statement

There exist a normal measure $D$ on $r$, a set $L\in D$ of inaccessibles, and a nonempty downward closed tree $T$ of strictly increasing sequences of ordinals below $a$, of length less than $r$, satisfying all four properties.

1. Every node extends in $T$ to every higher length below $r$.
2. Whenever $s\in T$ has length $\delta\in L$, its range belongs to $B$.
3. At every such $s$ the set of $\xi<a$ with $s^\frown\langle\xi\rangle\in T$ belongs to $\mu$.
4. There is no order-preserving map into a tree of height $r$ and size $<a$ with no cofinal branch, provided the map takes the entire level $\alpha$ to heights at least $g(\alpha)$ for some $g:r\to r$ tending to $r$. Here equality of images is allowed for comparable nodes. In particular no strictly order-preserving map to such a tree exists.

The tree, normal measure on $r$, and levels can depend on $B$ and $\mu$. There is no assertion of closure under unions. The same conclusions hold with a common tree for any family of fewer than $r$ predicates $B$ by taking their intersection.

If $T$ has a cofinal branch $e:r\to a$, then $x=\operatorname{ran}(e)$ is a bounded reflecting point for $B$. For any finitary closure test on $x$ pull back to $r$. Club many $\delta<r$ are closed under this test, so some such $\delta$ belongs to $L$. Property 2 gives a closed witness inside $x$. In particular a failure of the inclusion in [the agreement note][A] would supply a **branchless** tree of the indicated kind, by applying this construction to a nonreflecting set belonging to all the indicated measures, as supplied by [T, §1][T]. The latter need not be the same witness as the one chosen in [the agreement note][A].

## 2. A diagonal bound for all internal assignments

Let $p_\delta=\langle h(\xi):\xi<\delta\rangle$ for $\delta<a$. Each $p_\delta$ is in $V_\sigma$. The measure $\mu$ and every subset of $a$ belong to $M$. The trace lemma gives
$$
 L_0=\{\delta<a:\operatorname{ran}(p_\delta)\in i(B)\}\in\mu.
$$
We may intersect $L_0$ with the set of inaccessibles throughout.

For any assignment in $M$ sending each strictly increasing sequence $s$ of length $<a$ in $\sigma$ to a member $F(s)$ of $i(\mu)$,
$$
           \{\delta<a:h(\delta)\in F(p_\delta)\}\in\mu.          \tag{1}
$$

Represent $F=i(f)(u)$ at a seed $u\in V_{h(\alpha)}$ for some $\alpha<a$, arranging that each $f(z)$ for $z\in V_\alpha$ sends all increasing sequences of length $<r$ in $a$ to members of $\mu$. Off the representing large set use the constant assignment with value $a$. By $a$-completeness, for each such sequence $t$ the intersection $Z_t=\bigcap_{z\in V_\alpha} f(z)(t)$ belongs to $\mu$. By normality the set
$$
 H=\{\eta<a:\eta\text{ is inaccessible above }r,\alpha,\quad
              (\forall t\in V_\eta\text{ in the domain})\ \eta\in Z_t\}
$$
belongs to $\mu$. Indeed enumerate $V_a$ in type $a$ and use the diagonal intersection on the enumeration, restricted to the club of $\eta$ at which the enumeration covers $V_\eta$ before $\eta$. For each $\delta\in H$, $h(\delta)\in i(H)$ is inaccessible in $M$, above $a$ and $h(\alpha)$. The sequence $p_\delta$ is bounded below $h(\delta)$ and lies in $V_{h(\delta)}$. Thus $i(H)$ gives $h(\delta)\in i(f)(u)(p_\delta)$, as required.

## 3. Prune all possible level sets before choosing one

Work in $M$. Start with the tree $T_0$ of increasing sequences of length $<a$ in $\sigma$ whose prefixes at all lengths in $L_0$ up to and including the current length have ranges in $i(B)$. All $p_\delta$ belong to it.

For every candidate $K\subseteq L_0$ run a decreasing recursion on subtrees starting with $T_0$. At each successor stage retain nodes for which both of the following tests hold at **every prefix**, including the node itself, in the previous tree.

* There are extensions to all higher lengths below $a$.
* At lengths in $K$ the immediate successor set belongs to $i(\mu)$.

Use intersections at limits. The recursion stabilizes because it is decreasing on a set. Do this uniformly for all $K$, using one common ordinal bound greater than the cardinality of $T_0$. If a node $s$ first disappears for a candidate $K$ at a step where its own immediate successor set fails the required measure test, record the complement of that successor set at the preceding stage. Otherwise record $\sigma$. These are members of $i(\mu)$. For each $s$ intersect the recorded sets for all candidates $K$ to define $F(s)$, using $\sigma$ also for sequences outside $T_0$. This intersection belongs to $i(\mu)$ since $(2^a)^M<\sigma$ and $i(\mu)$ is $\sigma$-complete in $M$.

Return to the ambient universe and use (1) to choose
$$
           K=\{\delta\in L_0:h(\delta)\in F(p_\delta)\}\in\mu .
$$
This $K$ is itself in $M$, so was one of the candidates. No $p_\delta$ disappears from its pruning. Otherwise choose the least stage at which a prefix of the external branch disappears, and the shortest prefix $p_\delta$ disappearing then. In the preceding tree all the external prefixes were present, so the first test holds at every one. A failed splitting test must occur at $p_\delta$ itself by minimal length, with $\delta\in K$. Then $h(\delta)$ belongs to the recorded complement there, contradicting presence of $p_{\delta+1}$ at the preceding stage.

The stabilized tree and $K$ therefore witness the first three properties in $M$ at $(a,\sigma)$ with level measure $\mu$ and successor measure $i(\mu)$. They also witness property 4. Indeed recode any proposed target tree of size below $\sigma$ in $M$ on an ordinal $\beta<\sigma$. The images of the $p_\delta$ form a chain cofinal in height, since the lower bound function tends to $a$. The chain, although constructed externally, is a subset of $\beta$, so belongs to $V_\sigma\subseteq M$. This is a contradiction. Strict order preservation implies the indicated height bound with the identity function by the length of the predecessor chain. All four properties are first order. Elementarity gives the assertion at $(r,a)$.

## 4. Why this much splitting alone is insufficient

Here is a purely combinatorial comparison. There is a branchless tree of increasing sequences in $a$ of length $<r$ with extensions to every higher length and **all** sufficiently large immediate successors at **every** node. We do not assert this example arises from §3 or witnesses nonreflection.

Start with the tree of continuous strictly increasing sequences of ordinals below $r$ avoiding inaccessibles, with the extra requirement that at nonzero limit lengths the supremum also avoid inaccessibles. Every node extends to arbitrary greater lengths below $r$. At a limit start by appending the prescribed supremum if needed. Then continue in a long enough interval starting with a successor cardinal above both the previous range and the desired length. That interval contains no inaccessibles. A branch of length $r$ would give a club avoiding the inaccessibles, impossible by measurability.

Fix a function from the ordinals of cofinality $\omega$ below $a$ onto $r$ whose every fiber is unbounded. This is possible by splitting this set of size $a$ into $r$ sets of size $a$. For an increasing sequence in $a$ read the function on the supremum of each complete consecutive block of length $\omega$, ignoring any unfinished finite block. Admit the sequence exactly when the resulting list belongs to the preceding tree. This gives a tree because the earlier supremum condition is hereditary by continuity. Every sufficiently large next ordinal is allowed since a single successor step never finishes a block. Every prescribed next code can be realized over a finite unfinished block by continuing cofinally to a suitable larger ordinal in its fiber. Thus extensions to arbitrary higher lengths exist. A branch of length $r$ would produce $r$ completed blocks and therefore a forbidden branch through the original tree.

The common splitting levels in §1 are therefore useful only in conjunction with further information. In particular this example violates property 4. Reading the completed blocks is an order-preserving map into the initial tree of size $r$, and the number of completed blocks tends to $r$ with the length. Retaining that additional information at limits appears important.

## 5. Coherent measures with prescribed products

Now assume also that $a$ is supercompact as in [F, §5][F]. The following strengthens property 4. Write $T_\delta$ for the level at length $\delta$ and $\pi^\gamma_\delta$ for restriction from length $\gamma$ to length $\delta$.

The tree can be chosen with a coherent family $\langle W_\delta:\delta<r\rangle$ of $a$-complete ultrafilters on its levels. In detail
$$
  (\pi^\gamma_\delta)_*W_\gamma=W_\delta\qquad (\delta<\gamma<r).
$$
Moreover we can take $L\in D$ so that on **every** $\delta\in L$ the immediate next measure is the product
$$
 A\in W_{\delta+1}\quad\Longleftrightarrow\quad
 \{s\in T_\delta:\{\xi<a:s^\frown\langle\xi\rangle\in A\}\in\mu\}\in W_\delta
 \qquad(A\subseteq T_{\delta+1}).                                 \tag{2}
$$
Such coherence implies property 4 by choosing the unique almost constant value on each level of a proposed map to a set of size $<a$. The values form a chain by coherence.

**Proof.** Use the stabilized tree in $M$, denoted by $Q$, and keep its levels $K$ as in §3. In $M$, $\sigma=i(a)$ is supercompact. Take as a set $J$ of tests both all tagged subsets of levels of $Q$ and all assignments $F$ in (1). For $z\in\mathcal P_\sigma(J)^M$ we can simultaneously do the following in $M$.

* Decide membership or nonmembership for every tagged set in $z$, so that at each level $\gamma<a$ some node in $Q_\gamma$ realizes all decisions on its restrictions to levels $\le\gamma$.
* Choose $K_z\subseteq K$ with $K_z\in\mu$ so that the same nodes realize all tests $s(\delta)\in F(s|\delta)$ for assignments in $z$ and $\delta\in K_z\cap\gamma$.

Indeed intersect the assignments pointwise, which still gives an assignment by $\sigma$-completeness in $M$. Apply (1) externally and intersect the resulting set of levels with $K$. Use this set for $K_z$ and make the decisions along the external prefixes $p_\gamma$. The set of levels belongs to $M$ by rank. The decisions also belong to $M$ by coding them as a subset of an ordinal below $\sigma$ using an enumeration of $z$ in $M$. Each realizing node individually belongs to $M$. This proves the two requirements there without needing the entire sequence of realizing nodes to be in $M$.

Continue inside $M$. Choose witnesses for each $z$. Average the decisions by a fine $\sigma$-complete ultrafilter $U$ on $\mathcal P_\sigma(J)$, taking a set to be large just when its positive decision is $U$-large. This yields $\sigma$-complete ultrafilters on the levels, coherent under restriction. Indeed fewer than $\sigma$ decisions and tests can be simultaneously imposed by fineness and completeness. A failed ultrafilter law, completeness or coherence would then contradict their common realization at a single level (the highest of two for coherence, the given level for the other laws).

Since $2^a<\sigma$ in $M$, there is a single $K_*$ taken as $K_z$ on a $U$-large set. For any $\delta\in K_*$ and assignment $F$, the set of $s\in Q_{\delta+1}$ with $s(\delta)\in F(s|\delta)$ is large for the averaged ultrafilter. Otherwise impose its negative decision together with $F$ and $K_z=K_*$. To see the product law for a set $A$ at this level, let $F$ at each predecessor choose the fiber of $A$ when it belongs to $i(\mu)$ and its complement in $\sigma$ otherwise. On the resulting large set membership in $A$ agrees with membership of the predecessor in the set of large fibers. Coherence gives (2) in the target notation. Transfer the assertion back by elementarity, using $K_*$ as the possibly reduced set of distinguished levels.

A cofinal branch does not follow just by intersecting the level measures. At a limit level coherence controls each bounded restriction, but does not say that a choice of nodes through all preceding levels has its union in the tree. In particular, the construction supplies no measure on a level of length $r$.

[F]: ../rank-and-extensions/factor.md
[T]: ../selector-lists/reflection.md
[A]: ../bounded-reflection/agreement.md
