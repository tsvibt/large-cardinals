> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-lift-barriers/system.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# An old system of comparison maps would suffice

Use the hypotheses of [Commuting comparison maps][C]. Write $S_\xi=V_{\xi+1}$ for the **single successor rank** at an inaccessible $\xi$. We use elementary maps of these ranks only. The longer maps there restrict to maps of this kind by definability of the smaller ranks.

Let $H:B_a\to B_b$ be the covering under consideration, $h=H|V_a$, $r=\operatorname{crit}(h)$, $h(r)=a$, and $\sigma=\sup h\,''a<b$. An old relation on $V_a$ means one with a code in $B_a$. Higher truth transfers the assertions below, including satisfaction for the indicated set structures, and on individual objects in $V_a$ the map is $h$.

## 1. Stationary systems with no prescribed mark

Suppose a single old relation codes an unbounded set $T\subseteq a$ of inaccessibles and elementary maps
$$
 t_{\xi\eta}:S_\xi\to S_\eta,\qquad
 \operatorname{crit}(t_{\xi\eta})=\xi,\qquad t_{\xi\eta}(\xi)=\eta
                       \qquad(\xi<\eta\text{ in }T).
$$
Require $t_{\eta\zeta}t_{\xi\eta}=t_{\xi\zeta}$ for all triples in order. There is no specified map to $S_a$ and no parameter carried by assumption. Section 5 handles the systems of [C, §1][C] on **arbitrary unbounded thinnings**, using their additional maps to $S_a$.

**Proposition.** If $T$ is stationary in $a$, then $W(r,\xi)$ holds for every $\xi\in T$ above $r$. If $T$ belongs to some normal measure on $a$, then $W(r,a)$ holds.

**Proof.** Assume $W(r,\xi_0)$ fails at some such $\xi_0$ and take any counterexample $P_{\xi_0}$ there. For $\eta>\xi_0$ in $T$ put
$$
                      P_\eta=t_{\xi_0\eta}(P_{\xi_0}).
$$
By elementarity these are counterexamples at $(r,\eta)$. The family, local points, individual closure tests and witnesses can all be coded by subsets of the open rank, and their properties checked in the successor rank. Commutation gives $t_{\xi\eta}(P_\xi)=P_\eta$ for $\xi_0\le\xi<\eta$ in $T$. In particular
$$
                   P_\eta\cap V_\xi=P_\xi
$$
since the transition fixes $V_\xi$ pointwise. Write $P$ for the union of the $P_\eta$. It is weakly stationary on $\mathcal P_r(a)$. Given $d:[a]^{<\omega}\to a$, choose $\eta\in T$ above $\xi_0$ closed under $d$ by stationarity. Apply weak stationarity of $P_\eta$ to the restricted test.

Let $T',t'$ be the moved system at $b$. Pick any $\theta\in T'$ above $\sigma$. For each of the indicated $\eta$ define
$$
 u_\eta=t'_{h(\eta),\theta}\circ(h|S_\eta):S_\eta\to S_\theta.
$$
These maps are elementary and $u_\eta(r)=a$. For $\xi<\eta$ one has $h(t_{\xi\eta})=t'_{h(\xi),h(\eta)}$ by oldness. Consequently $u_\eta t_{\xi\eta}=u_\xi$. Hence
$$
                    Q=u_\eta(P_\eta)
$$
is independent of $\eta$ and is a counterexample at $(a,\theta)$. Every $y\in P$ belongs to some $P_\eta$, and
$$
           u_\eta(y)=h(y)=h\,''y\in Q.
$$
Indeed $h(y)\in V_{h(\eta)}$ and $|y|<r$. Pulling a test on $h\,''a$ back along $h|a$ now proves that $Q$ reflects on this set of order type $a$, a contradiction.

If $T$ belongs to a normal measure on $a$, it is stationary. Apply the ultrapower by that measure to the first conclusion and evaluate at $a$ in the moved set of lengths. The critical point is $a$, so $r$ is fixed. Closure under $a$-sequences gives the correct $V_{a+1}$, hence the correct $W(r,a)$. $\square$

In particular, under failure of $W(r,a)$, **no** unmarked system supplied by [C, §1][C] at $a$ can have an old code for its lengths and its transitions, even after restricting the latter to single successor ranks. This applies also to any thinning of those lengths remaining in one normal measure. It is the transition data below the top that matter here.

## 2. How much of the system needs to be old?

Here is a version in which the chosen chain may be external. Suppose an old relation codes a partially ordered set of nodes in $V_a$, with a strictly increasing label $\ell(s)<a$ along strict comparisons, taking inaccessible values. For $s<t$ it gives an elementary map
$$
             k_{st}:S_{\ell(s)}\to S_{\ell(t)}
$$
of critical point $\ell(s)$ sending $\ell(s)$ to $\ell(t)$, with composition on triples. A tree is a special case. Suppose an actual chain $D$ has stationary set of labels. Write $\mathcal T'$ for the moved partially ordered set.

**Upper bound criterion.** If $h\,''D$ has a strict upper bound $z$ in $\mathcal T'$, then $W(r,\ell(s))$ holds for all $s\in D$ with $\ell(s)>r$. If the labels of $D$ belong to some normal measure on $a$, then $W(r,a)$ holds.

Indeed $k'_{h(s),z}\circ(h|S_{\ell(s)})$ replaces $u_\eta$ in §1. The only relation needed from the old code is $h(k_{st})=k'_{h(s),h(t)}$ on comparable pairs of the external chain. The proof is unchanged. Neither $D$ itself nor the propagated family needs to belong to an old predicate family.

Each of the following suffices for the upper bound.

* Every increasing chain of length $<a$ in the old order has an upper bound. The moved order has that property for lengths $<b$. The chain $h\,''D$ has order type $a<b$ and no maximum.
* There are cofinally many $\tau<a$ such that some set $L$ of fewer than $r$ nodes above label $\tau$ covers all nodes of label below $\tau$ by extension. In the moved assertion choose $\tau>\sigma$ and the corresponding set of fewer than $a$ nodes. Each $h(s)$ for $s\in D$ has an extension in that set. Regularity of $a$ gives one node above cofinally many of them, hence above all. In a pruned tree it suffices to have cofinally many levels of width $<r$ to which every earlier node extends.

If the stationary labels are only known to meet the set of $\xi>r$ where $W(r,\xi)$ fails, the first conclusion alone gives the contradiction. Thus, for example, failure of $W(r,a)$ rules out such a tree with an external chain whose labels belong to any one normal measure on $a$.

## 3. The issue for merely unbounded lengths

For an arbitrary unbounded $T$, the argument of §1 still shows that **every** propagated counterexample family has weakly nonstationary union. Indeed if the union were weakly stationary the very same terminal map argument would apply. More generally this holds on any cofinal chain having the upper bound of §2.

The union of any such coherent family still has no reflection at order type $r$, since each such point is bounded in $a$. If a global test excludes the union, its club of closure ordinals misses the entire tail of lengths on which the family is defined. The individual local stationarity assertions concern tests taking their values in the corresponding lengths. Without stationarity of the lengths a restriction of the global test can fail that requirement. A cofinal chain in an arbitrary old tree also need not come with the upper bound used in §2. Neither of these two extensions follows from the argument given here.

## 4. A correctness test on an unbounded chain

There is a precise way to replace the stationary-label assumption while retaining the terminal upper bound. Use an unbounded chain as in §1 or §2, and index its ranks and transitions by the labels $T$. For $X\in S_\xi$ put
$$
 j_\xi(X)=\bigcup_{\eta\in T,\ \eta>\xi}t_{\xi\eta}(X),\qquad
 L=\bigcup_{\xi\in T} j_\xi\,''S_\xi .
$$
Each $j_\xi(X)$ is a subset of $V_a$, so $L\subseteq V_{a+1}$. Commutation and pointwise fixation give
$$
 j_\xi(X)\cap V_\eta=t_{\xi\eta}(X)\qquad(\xi<\eta\text{ in }T).
$$
In particular equality of two outputs is equivalent to equality at a common later stage. The maps $j_\xi$ preserve and reflect membership. Indeed if the output on the left of a membership comparison belongs to the output on the right, the former lies in $V_a$, so at all sufficiently late stages it is already fixed and the comparison holds there. Conversely, membership at a common stage forces the left-hand member to lie in that stage's open rank, whence it is fixed thereafter and belongs to the output on the right. Thus $L$ with actual membership is the elementary direct limit, by the elementary chain theorem applied to the images. It is transitive, contains $V_a$ pointwise and as an element, and $j_\xi(\xi)=a$.

In this notation the propagated union $P$ is $j_{\xi_0}(P_{\xi_0})$. Hence $L$ thinks $P$ is weakly stationary at $(r,a)$. The existence of a test excluding $P$ is existential over $V_{a+1}$ with bounded matrix and parameters $V_a,a,P$. One quantifies over a graph contained in $V_a$, using codes for pairs. The test for being a function on the finite subsets, and the failure of closure on every $y\in P$, use only bounded quantifiers, with finite-sequence computations bounded by $V_a$.

Consequently **$L\prec_{\Sigma_1}V_{a+1}$ suffices** for the first conclusion of §1 on this chain, even with merely unbounded labels. It suffices in fact that the inclusion reflects just the displayed class of existential tests with propagated parameters. In the old single-system case each element of $L$ is old, by its displayed definition from the transition code and a bounded parameter. That observation alone gives no such correctness. Under failure at a length, the terminal upper bound provides an explicit instance of failure of this correctness, by §3.

## 5. Any unbounded thinning of a system with maps to the endpoint

For the systems actually constructed in [C, §1][C] there is no stationarity requirement on a thinning. We have the following stronger criterion.

**Theorem.** Suppose an external chain in the old order of §2 has unbounded labels $T$ and the upper bound required there. Suppose also that in the ambient universe there are elementary maps
$$
 f_\xi:S_\xi\to S_a,\qquad
 \operatorname{crit}(f_\xi)=\xi,\qquad f_\xi(\xi)=a,\qquad
 f_\eta t_{\xi\eta}=f_\xi\qquad(\xi<\eta\text{ in }T),
$$
where $t_{\xi\eta}$ denotes the transition on the chain. Then $W(r,a)$ holds.

**Proof.** For $X\in S_\xi$ and $\eta>\xi$ in $T$ we have $f_\xi(X)\cap V_\eta=t_{\xi\eta}(X)$ by the factorization through $f_\eta$. Consequently $f_\xi(X)=j_\xi(X)$ in the notation of §4. Thus $L$ is the union of the increasing elementary submodels $\operatorname{ran}(f_\xi)\prec S_a$. In particular $L\prec S_a$, so §4 gives $W(r,\xi)$ for $\xi\in T$ above $r$. Any one corresponding $f_\xi$ transfers this to $W(r,a)$. $\square$

In the single old system case of §1 the upper bound is automatic. Hence if $W(r,a)$ fails, no unbounded thinning of a system from [C, §1][C] at $a$ can have old transition data, even on the single successor ranks. More generally, it cannot occur as a chain in an old order satisfying either sufficient condition in §2. To apply this last assertion, one only needs the maps on comparable pairs of the chain to agree with the restricted transition maps. The chain, maps to the endpoint and any parameter choices can all be external.

[C]: coherent.md
