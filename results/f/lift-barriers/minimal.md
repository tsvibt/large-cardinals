> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-lift-barriers/minimal.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 7 links remapped. Not peer reviewed.

# A nonreflecting family with simultaneous bounded realizations

The construction takes place in ZFC. It starts from the same input as [the common parameter argument][C] but changes the choice of critical point and embedding. The new map is **not asserted to be a covering map**. We get a counterexample to a proposed inference from bounded lifts. We do not deduce failure of reflection for any of the original covering maps.

## 1. The statement

Assume $a$ is supercompact and there is one covering $H_0$ at $(a,b)$ as in [C], with open map $h_0$, critical point $r_0$ and $h_0(r_0)=a$. Then there are a supercompact $r<a$, a cofinal elementary
$$
                 h:V_a\to V_\sigma,\qquad
                 \operatorname{crit}(h)=r,\quad h(r)=a,
$$
and its derived normal measure $\nu$ on $r$ such that **$W(r,a)$ fails** and the following hold. We say a family is a counterexample at $(s,t)$ if it is weakly stationary on $\mathcal P_s(t)$ and reflects weakly at no subset of $t$ of order type $s$. We use closure under single-valued functions on finite subsets.

For **every** counterexample $B$ at $(r,a)$, for $\nu$-almost every $q<r$, we can fix a counterexample $P$ at $(q,r)$ and sets $J\subseteq J^1\subseteq(q,r)$ of inaccessible lengths with $V_\delta\prec V_r$. Here $J^1$ belongs to every normal measure on $r$, and $J$ belongs to every normal measure projected from $r$-supercompactness at $|V_{r^++\omega}|$. For every $\delta\in J^1$, $P_\delta=P\cap V_\delta$ is a counterexample at $(q,\delta)$.

For every $\beta<r$ there is one elementary
$$
              g:V_r\to V_a,\qquad
              \operatorname{crit}(g)=q,\quad g(q)=r
$$
with the following properties.

1. At **every** $\delta\in J^1$ up to $\beta$ there is an elementary $u_\delta:V_{\delta+1}\to V_{a+1}$ extending $g|V_\delta$, taking $\delta$ to $a$ and $P_\delta$ to $B$. On $J$ we can use $V_{\delta^+}\to V_{a^+}$ instead. The long maps can be chosen to commute with a fixed family of comparison maps as in [commuting comparisons](coherent.md).
2. At **every** $\delta\in J^1$, including the lengths above $\beta$, there is a transitive $K_\delta\prec_{\Sigma_1}H_{\delta^+}$ of size $\delta$ containing $V_\delta\cup\{\delta\}$ as a subset and a **$\Sigma_1$-elementary** map $K_\delta\to H_{a^+}$ extending $g|V_\delta$ and taking $\delta$ to $a$. No mark is required here.

Nevertheless, **no increasing $e:r\to a$** takes $P$ pointwise into $B$ in the sense $e\,''y\in B$ for all $y\in P$. Even with different preimages, no one $g$ can hit $B$ at stationarily many lengths by the fully elementary correct lifts of [the original criterion][L].

Here $H_{t^+}$ denotes hereditary size at most $t$. The distinction in clause 2 is important. We do not claim the full unmarked conclusion of [C] for this example. [The second obstruction](obstruction.md) has full unmarked lifts but uses families reflecting everywhere.

## 2. A prefix condition preserved by correct collapse

For inaccessible $s<t$ define $R_{s,t}\subseteq V_t$ to consist of triples $(p,u,L)$ with $p<s$, $L\subseteq(p,s)$ consisting of inaccessibles $\delta$ with $V_\delta\prec V_s$, for which there is an elementary $f:V_s\to V_t$ of critical point $p$ sending $p$ to $s$, with
$$
                    u=f|V_\eta\quad\text{for some }\eta<s,
$$
admitting all the unmarked maps of clause 2 on $L$, with $s,t,f$ in place of $r,a,g$. There is no measure test on $L$ in this relation.

**Upward preservation.** Suppose $D$ is a transitive collapse of an elementary substructure of $H_\theta$ for sufficiently large regular $\theta$, $V_t\cup\{t\}\subseteq D$, and $D$ is $\Pi_1(V_{t+1})$-upwards correct. Suppose it sees $s,t$ as inaccessible and contains $s$. Then
$$
                          R_{s,t}^D\subseteq R_{s,t}.
$$

Indeed $H_{t^+}^D\prec_{\Sigma_1}H_{t^+}$. To check this, an existential statement with bounded matrix and parameters of internal hereditary size at most $t$ can use parameters coding their transitive closures by membership relations on subsets of $t$, with distinguished nodes. These codes lie in $D\cap V_{t+1}$. Add existential variables for the transitive decodings and the isomorphisms. The checks are bounded, and uniqueness of transitive collapse identifies the parameters in $D$. Thus an external witness gives a witness in $D$. Internally it can be taken in $H_{t^+}^D$ by the usual small hull and collapse argument, valid by elementarity of the original substructure. The other direction uses transitivity and the size bound. We take $\theta$ large enough that the hereditary-size structures in question are elements and all these assertions hold.

The witness $f$ in $D$ is genuinely elementary on the two open ranks, both correct. All source models and the checks of their correctness are below $t$. Compose the individual maps in $D$ with $H_{t^+}^D\prec_{\Sigma_1}H_{t^+}$. This proves upward preservation. Full elementarity of that last inclusion is precisely what this proof does not give.

## 3. Minimize the height, allowing the critical point to change

For a cofinal elementary $h:V_a\to V_\sigma$ of critical point $r$ sending $r$ to $a$, write $A^h=\bigcup_{\alpha<a}h(A\cap V_\alpha)$ for $A\subseteq V_a$. Require the existence of $L$ belonging to every normal measure on $a$ with
$$
                   (r,h|V_\eta,L)\in (R_{r,a})^h
                          \qquad(\eta<a).                         \tag{1}
$$

There is at least one candidate. Restrict the target of $h_0$ to the height $\sup h_0\,''a$. This rank is elementary in $V_b$ by the witness bound argument below. The relation $R_{r_0,a}$ is old by higher definability. For the original $h_0$ into $V_b$, [L, §2][L] supplies unmarked fully elementary lifts on a single set $L$ belonging to every normal measure on $a$. Thus $h_0$ itself witnesses membership of the triples in $H_0(R_{r_0,a})$. Each triple has rank below $\sup h_0\,''a$, where this predicate agrees with $(R_{r_0,a})^{h_0}$ by restriction to the ranks of heights $h_0(\alpha)$.

Choose **the least $\sigma$** possible under (1), allowing $r$ to vary, and take a witness $r,h,L$. Its [cofinal factor][F] $i:V\to M$ satisfies
$$
 i|V_a=h,\quad i(a)=\sigma,\quad V_\sigma\subseteq M,\quad
 {}^{<a}M\subseteq M,\qquad i(A)=A^h\quad(A\subseteq V_a).
$$
Here $r$ is inaccessible. The critical point gives a nonprincipal $r$-complete measure on the actual subsets of $r$ by testing at $r$, and it is uncountable by elementarity. It is supercompact by the [trace lemma][R]. For any sufficiently large $\Lambda$, trace a normal fine measure on $\mathcal P_a(\Lambda)$ by testing $i\,''z\in i(X)$ for $X\subseteq\mathcal P_r(\Lambda)$. Closure puts the individual seeds in $M$, and a selection on such a seed pulls back to a selection on $z$, proving normality.

**Claim.** $W(r,a)$ fails.

Suppose otherwise. In $M$, $W(a,\sigma)$ holds, $a$ is supercompact and $\sigma$ is inaccessible. Apply [weak exactness][E] there with target $H_\theta^M$ for very large regular $\theta$. This gives an elementary
$$
 j:D\to H_\theta^M,\qquad |D|^M=a,\qquad
 \operatorname{crit}(j)=s,\quad j(s)=a,\quad j(a)=\sigma
$$
with $D$ transitive, containing $V_a\cup\{a\}$ as a subset and $\Pi_1(V_{a+1})$-upwards correct in $M$. The map $k=j|V_a:V_a\to V_\sigma$ belongs to $M$. Moreover, **this very $k$** has fully elementary lifts of [L] in $M$ at lengths in some $K$ belonging to every normal measure on $a$ in $M$. For detail, restrict $j$ to $H_{a^+}^D\prec_{\Sigma_1}H_{a^+}$, as in §2. Enumerate this transitive structure in order type $a$. On a club, the initial parts of length $\delta$ are elementary, intersect $V_a$ in $V_\delta$ and contain $a$. For each normal measure on $a$ their collapses are $\Sigma_1$-correct for almost all $\delta$, since the collapse at index $a$ in the ultrapower is the original transitive structure. Its $\Sigma_1$-correctness persists there by transitivity, as in [L, §1][L]. Compose the inverse collapses with $j$ and restrict to inaccessible $\delta>s$ with $V_\delta\prec V_a$. This proves the assertion, with a single set of successful lengths. Consequently
$$
               (s,k|V_\eta,K)\in R_{a,\sigma}^M\qquad(\eta<a).     \tag{2}
$$

Now return to $V$. The set $K$ belongs to every actual normal measure on $a$, since all these measures and the tests for them have rank below $\sigma$. Likewise §2 gives
$$
                 \bar R=R_{s,a}^D\subseteq R_{s,a}
$$
first in $M$ and then in $V$, since computation at $(s,a)$ takes place below $\sigma$. By definition $j(\bar R)=R_{a,\sigma}^M$. The ordinal $\lambda=\sup k\,''a$ is strictly below $\sigma$ by regularity in $M$. In the actual universe $V_\lambda\prec V_\sigma$. For each existential formula, Collection in $V_a$ bounds witnesses for all true instances on tuples in $V_\alpha$ by one $V_\beta$ with $\beta<a$. Transfer by $k$ and let $\alpha$ increase to $a$ to verify Tarski–Vaught. So $k$ with target restricted to $V_\lambda$ is cofinal elementary.

For every $\alpha<a$ the set $\bar R\cap V_\alpha$ belongs to $V_a$, and
$$
           k(\bar R\cap V_\alpha)=R_{a,\sigma}^M\cap V_{k(\alpha)}.
$$
All the tuples of (2) have rank below $\lambda$. Hence they belong to $\bar R^k\subseteq (R_{s,a})^k$. This is (1) for $s,k,K$ at height $\lambda$, a contradiction. $\square$

## 4. The bounded realizations at the minimizer

Fix any counterexample $B$ at $(r,a)$. In $M$ use the source parameter $B$ and the target parameter $i(B)$. On a set of lengths in every normal measure on $a$ there are elementary $V_{\delta+1}\to V_{\sigma+1}^M$ extending $h|V_\delta$ and taking $B\cap V_\delta$ to $i(B)$ and $\delta$ to $\sigma$. This is exactly [C, §4][C] up to its use of oldness. The diagonal estimate and normal averaging there only use the cofinal factor. For the longer maps choose the system at $a$ for $B$ in [commuting comparisons, §1](coherent.md). If $t_\delta$ denotes one of its maps, use $i\circ t_\delta$ in $M$. Each such graph belongs to $M$ by closure under sequences of length below $a$. These maps commute with the same source comparisons and extend $h|V_\delta$, since $t_\delta$ fixes $V_\delta$ pointwise. All the source data and the tests of largeness are correct by rank agreement.

Intersect the short set with $L$ from (1), and the long set with the result. Restrict further so that $B\cap V_\delta$ is a counterexample at $(r,\delta)$. This holds for every normal measure on $a$ by evaluating in its ultrapower at $a$, where the restriction of the moved family is $B$ and the computation of $H_{a^+}$ is correct.

By (1), each $h|V_\eta$ has a full extension in $M$ with the unmarked requirement on all of $L$. This one extension works with the marked lifts at every indicated length through $\eta$. The bounded list of those lifts is in $M$ by closure. This proves the image assertion at index $r$ for $i$, hence §1 for $\nu$-almost every $q$. One may also fix any bounded initial restriction of the open map in advance of all the bounds, using the corresponding restriction of $h$ in $M$.

For the lower choices of [the original agreement problem][A], the same proof allows $B=h(\vec C)(r)$ and $P=C_q$, since $i(\vec C)(r)=B$. The upper choice is a counterexample by elementarity into $V_\sigma$ and correctness below $\sigma$. For any proposed inclusion pull an arbitrary test on $e\,''r$ back along $e$. A closed member of $P$ gives a closed member of $B$, contradicting nonreflection. For stationary recurrence with varying preimages use [L, §1][L], applied to this single $B$. This completes the proof.

[A]: ../bounded-reflection/agreement.md
[C]: ../common-parameter/full.md
[E]: ../agreement-branches/exactness.md
[F]: ../bounded-reflection/rank.md
[L]: ../agreement-branches/lifts.md
[R]: ../selector-lists/reflection.md

## 5. Stationarily many failures, with unbounded targets

Assume now that $a$ admits $P_*(a,b)$ for unboundedly many $b$, as in [the original factorization][O]. For **every set $z$**, stationarily many supercompact $r<a$ have all of the following properties.

* $W(r,a)$ fails.
* For a single $y\in V_a$ there are arbitrarily high $\sigma$ with a cofinal elementary $h:V_a\to V_\sigma$ satisfying $h(y)=z$, $\operatorname{crit}(h)=r$, $h(r)=a$, and (1).
* One may keep the derived $\nu$ and the set $L$ of (1) fixed while varying $\sigma$. For that $\nu$ the bounded conclusions of §1 hold for every counterexample as stated there.

**Proof.** Given any club $C\subseteq a$ and any ordinal $\zeta$, add the requirements
$$
                       C,z,\zeta\in\operatorname{ran}(h)
$$
to the minimization in §3. The range requirement here means the three individual memberships. Start with a large enough $b$ and a covering hitting their tuple in $V_b$. Thus the initial candidate still exists. Each candidate has $r\in C$. Indeed the preimage of $C$ is club in $r$ by elementarity, and its elements are fixed, so it is contained in $C$.

In the descending step $C,z,\zeta$ all belong to $V_\sigma$, hence to $M$. Apply weak exactness there hitting the same tuple. The preimages belong to $V_a$ because $j(a)=\sigma$, the source has the correct $V_a$, and the indicated elements lie in the target open rank. Thus $k$ still hits the three parameters after restricting its target to $V_\lambda$. All the proof of §3 goes through. This produces a failure with $r\in C$ and $\sigma>\zeta$.

For the fixed $C,z$ there are only set many possibilities for $(r,y,\nu,L)$. If each had a bound on its possible heights, taking the supremum of their least bounds would contradict the preceding paragraph. Thus one tuple works unboundedly often. Vary the club. $\square$

In particular, even the extra freedom of taking arbitrarily high second images for the **same** critical point and first image, while hitting any one prescribed parameter as in [O, §3][O], does not force $W$ at that pair. The predicates and the higher truth available on the original covering maps have not been reproduced at the minimizers.

[O]: ../rank-and-extensions/factor.md

## 6. One normal measure works for every parameter

In fact stationarity in §5 can be substantially strengthened. There is a **single** normal measure $\mu$ on $a$, projecting from supercompactness at every ordinal, such that

$$
 \text{for every set }z,\quad\text{for }\mu\text{-almost every }r<a,
$$

all conclusions of §5 hold for $z$, with the additional requirement that **all the maps witnessing the unbounded heights send their derived measure $\nu$ to $\mu$**. Only $\mu$ is fixed before $z$. This includes $\{r<a:\neg W(r,a)\}\in\mu$.

**Proof.** Consider the whole class of maps satisfying (1) and $\neg W(r,a)$ with the indicated critical data. This class collectively hits every set by §5. For each such $h$ let $\nu_h$ be its derived measure and put $\mu_h=h(\nu_h)$. This is an actual normal measure on $a$ by rank correctness.

First fix **one** $\mu$ so that the subclass with $\mu_h=\mu$ still hits every set. If this were impossible, for each normal measure $m$ on $a$ choose a missed parameter $z_m$. This is a set-indexed choice, using Collection followed by Choice, since the map conditions are first order. Let $Z$ be the function $m\mapsto z_m$ and take a map $h$ hitting $Z$. Its range also contains $\mu_h=h(\nu_h)$. Evaluating the preimage of $Z$ at $\nu_h$ shows that $Z(\mu_h)$ is hit by that very map, a contradiction.

Given $T\in\mu$, require a map in this subclass to hit $T$ as well. Then $T=h(\bar T)$ with $\bar T\in\nu_h$, by $\mu=h(\nu_h)$. By definition of the derived measure this says $r\in T$. Hit the tuple $(T,z,\zeta)$ for arbitrary ordinals $\zeta$. The set-sized pigeonhole argument of §5 now gives a single $r\in T$ with fixed $y,\nu,L$ and unbounded heights. This holds for every $T\in\mu$, giving the measure-one assertion.

Finally, $\nu_h$ projects from supercompactness of $r$ at every $\Lambda\ge a$. Indeed in the trace construction of §3 the $a$-measure concentrates on $z$ containing $r$ as a subset, by fineness and $a$-completeness. Hence $(i\,''z)\cap i(r)=r$, so projection of the traced measure is exactly $\nu_h$. Projection to smaller index sets is immediate. In $V_a$ this holds for every index in $[r,a)$. Transfer by $h$ to see that $\mu$ projects at every index in $[a,\sigma)$ in $V_\sigma$. For any prescribed index choose a map of the fixed subclass of sufficiently high target rank, so all tests at that index are correct. This proves the assertion. $\square$

The diagonal argument also applies to any subclass of cofinal maps with these critical data which collectively hits every set. For example, using the actual coverings restricted to their cofinal target ranks, the same conclusion about a common normal measure holds **without imposing failure of $W$**. If $W(a,b)$ holds at unboundedly many of the original covering pairs, restrict to those pairs. Higher truth then gives $W(r,a)$ for their critical points. In this case two distinct normal measures on $a$, each projecting at every height, concentrate on opposite answers to $W(r,a)$. Nothing in this argument identifies the two measures.

