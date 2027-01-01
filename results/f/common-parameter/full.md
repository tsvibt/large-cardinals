> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-common-parameter/full.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# Full rank lifts through the next cardinal

Here $V_{t^+}$ means the rank of height the next **cardinal** after $t$. This is much larger than $H_{t^+}$ or $V_{t+1}$. We can get the partial lifts on full ranks of this height. The argument uses normal fine measures with a larger index set in the trace calculation. Section 4 gives a different proof through $V_{t+1}$, with more possible measures on the lengths.

## 1. Measures on lengths

Keep the notation $r,a,b,H,h,i,M,\sigma,\nu$ of [paired](paired.md). Supercompactness of $a$ and the [trace lemma][R] give supercompactness of $r$. All measures below are nonprincipal. For an inaccessible $t$ put
$$
     \Lambda_t=|V_{t^++\omega}|,\qquad
     \mathcal D_t=\{D: D\text{ projects from a normal fine }
       t\text{-complete measure on }\mathcal P_t(\Lambda_t)\}.
$$
The projection is $z\mapsto z\cap t$ on the measure-one set where this is an ordinal, with a default elsewhere. It gives a normal measure on $t$. Both $\mathcal D_r$ and $\mathcal D_a$ are nonempty. We do not assume all normal measures have such extensions.

For $g:V_r\to V_a$ elementary, $q=\operatorname{crit}(g)$ with $g(q)=r$, and $p\in V_{a^+}$, say $\delta$ is good for $(g,p)$ if $q<\delta<r$ is inaccessible, $V_\delta\prec V_r$, and an elementary map exists
$$
 u_\delta:V_{\delta^+}\longrightarrow V_{a^+},\qquad
 u_\delta|V_\delta=g|V_\delta,\quad u_\delta(\delta)=a,\quad
 p\in\operatorname{ran}(u_\delta).
$$
It follows that $u_\delta(q)=r$. Restriction to $H_{\delta^+}$ gives the required lift of [L] §1 when $p\in H_{a^+}$. Indeed these hereditary-size structures are computed correctly inside the displayed ranks, and the preimage of $p$ then belongs to $H_{\delta^+}$. If a size-$\delta$ domain is desired, restrict this map further to a transitive elementary submodel of $H_{\delta^+}$ of size $\delta$ containing the preimage, $\delta$ and $V_\delta$ pointwise. One can require closure under sequences shorter than $\delta$.

**Theorem.**

1. For an old $p\in B_a$, one can fix a single $g$ whose good lengths for $p$ belong to every $D\in\mathcal D_r$. The possible ordinal ranges include a member of the old seed measure in the sense that the set of such ranges is old and seed-large.
2. Fix **any** $p\in V_{a^+}$ and any old set $G$ of permissible full open maps as in [coherent](coherent.md), with $h\in j(G)$. For $\nu$-almost every $q$ there is a single $J$ in every $D\in\mathcal D_r$ such that for each $\beta<r$ some $g\in G$ of critical point $q$ has every $\delta\in J\cap(\beta+1)$ good for $(g,p)$. For $p\subseteq V_a$ there is even a **fixed** $P\subseteq V_r$ such that all these maps $u_\delta$ may be required to send $P\cap V_\delta$ to $p$.

The proof of either clause allows a finite tuple in place of the single parameter. An arbitrary counterexample to $W(r,a)$ could be used in clause 2.

## 2. One test family

Choose a bijection $w:a\to V_a$, with an old code when proving clause 1. Define $A_p\subseteq\mathcal P_r(a)$ as follows. For $z\in A_p$, require $\delta=\operatorname{otp}(z)$ inaccessible and require an elementary
$$
     u:V_{\delta^+}\to V_{a^+},\qquad u(\delta)=a,\quad
          u\,''V_\delta=w\,''z,\qquad p\in\operatorname{ran}(u).
$$
For an old parameter, $A_p\in B_a$ by definable closure. The definition, including satisfaction for the ranks in it, is computed correctly in the designated higher rank.

**Claim.** For every $D\in\mathcal D_a$,
$$
                    \{\xi<a:h\,''\xi\in i(A_p)\}\in D.             \tag{1}
$$

Choose a witnessing measure $W$ on $\mathcal P_a(\Lambda_a)$. The trace formula gives a normal fine $r$-complete measure $U$ on $\mathcal P_r(\Lambda_a)$ by
$$
  X\in U\quad\Longleftrightarrow\quad
     \{z:i\,''z\in i(X)\}\in W .
$$
For clarity, closure of $M$ under sequences shorter than $a$ gives $i\,''z\in M$. Completeness follows since $i$ fixes indices below $r$. For normality, a selected element of $i\,''z$ has form $i(t_z)$ with $t_z\in z$, so normality of $W$ fixes $t_z$ almost everywhere.

Let $v:V\to N$ be the ultrapower by $U$. It is closed under $\Lambda_a$-sequences. In fact its identity seed is $v\,''\Lambda_a$, and an indexed family of representatives can be recovered by evaluating the moved family at the enumerated image indices and then evaluating the representatives at that seed. Hence
$$
 V_{a^+}^N=V_{a^+},\qquad v|V_{a^+}\in N .
$$
For rank agreement one can induct using the size bound on every earlier rank and closure, which also gives the correct successor cardinal of $a$. For the graph, collect all pairs using the same size bound. In $N$ this graph is elementary into $V_{v(a)^+}^N$ by preservation of set satisfaction. It witnesses
$$
                          v\,''a\in v(A_p),
$$
because $v(w)\,''(v\,''a)=v\,''V_a$ and $v(p)$ is in the range. Thus $\{y:y\cap a\in A_p\}\in U$. Unwinding the trace formula uses $(i\,''z)\cap i(a)=i\,''(z\cap a)$, and gives (1). This proof needs the longer index set to collect the full graph at the seed.

## 3. Two different uses of (1)

Intersect the set in (1) with the club of $\xi$ for which $w\,''\xi=V_\xi$ and $V_\xi\prec V_a$, discarding $\xi\le r$. Call the result $J_0$. It belongs to every $D\in\mathcal D_a$. The set $J_0$ and all objects needed to compute $\mathcal D_a$ belong to $V_\sigma$. The computation is correct in $M$ since $\sigma$ is inaccessible in $M$ and $V_\sigma$ is correct. In particular $J_0$ belongs to every such measure there.

At $\xi\in J_0$, the witness for $h\,''\xi\in i(A_p)$ in $M$ has open range
$$
             i(w)\,''(h\,''\xi)=h\,''V_\xi.
$$
Two isomorphisms from the transitive $V_\xi$ onto this range agree by uniqueness of collapse. Thus the map on $V_\xi$ is $h|V_\xi$. For $p\subseteq V_a$, the preimage of $i(p)$ is precisely $p\cap V_\xi$, by testing membership on $V_\xi$.

For clause 2, for each $\eta<a$ there is a full map of critical point $r$ in $i(G)$ extending $h|V_\eta$, by [coherent §2](coherent.md). The same witnesses just constructed work for that map at every $\xi\in J_0\cap(\eta+1)$. In the subset case take $p$ itself as the fixed source predicate in $M$. This verifies the image at index $r$ of the assertion in clause 2. Pull back along $i$ to conclude.

For clause 1 use oldness. Since $A_p\in B_a$, $H(A_p)$ and $i(A_p)$ agree below $\sigma$. By higher truth $H(A_p)$ has the defining property with $H(w),H(p),a,b$ in place of $w,p,r,a$. Thus for the same lengths $\xi\in J_0$ there are actual maps
$$
                     V_{\xi^+}\longrightarrow V_{b^+}
$$
extending $h|V_\xi$ and hitting $H(p)$. Again use the equality of ranges and uniqueness of collapse. The property that an ordinal range admits a map working at lengths in every indicated measure is old, by the same higher-rank definability. Its upper version holds at $S=h\,''a$ with the single map $h$. This proves clause 1 by the old seed calculation. $\square$

## 4. Through one successor rank at every normal measure

For both clauses one may replace $\mathcal D_r$ by **all** normal measures on $r$ if the ranks are reduced to $V_{\delta+1},V_{a+1}$ and $p\subseteq V_a$. In this case $H_{\delta^+}$ is not a subset of $V_{\delta+1}$, so the literal restriction argument from §1 is unavailable. The statements here concern rank embeddings. One can also pass to hereditary sizes by interpreting well-founded extensional codes on the open rank, or use [coherent](coherent.md) for the original lift requirement.

We prove the analogue of (1) for the corresponding family $A_p$ defined using the shorter ranks. Fix any normal measure $\mu$ on $a$. For each $\xi<a$ put $s_\xi=h|V_\xi$. Work with the following assignment in $M$ on pairs $(\xi,s)$ where $s:V_\xi\to V_\sigma$. Let $E(\xi,s)$ consist of inaccessibles $\zeta<\sigma$ for which there is an elementary
$$
          v:V_{\xi+1}\to V_{\zeta+1}
$$
extending $s$, sending $\xi$ to $\zeta$ and $p\cap V_\xi$ to $i(p)\cap V_\zeta$. Here $p$ is in $M$ by rank agreement. Set $F(\xi,s)$ to the complement of $E(\xi,s)$ in $\sigma$ if that complement belongs to $i(\mu)$, and to $\sigma$ otherwise.

For $\mu$-almost every $\xi<a$,
$$
                        h(\xi)\in F(\xi,s_\xi).                   \tag{2}
$$
This is the diagonal bound of [trees §2][T] for maps on ranks. For details, represent $F=i(f)(u)$ with $u\in V_{h(\alpha)}$ and domain $V_\alpha$ for $f$, $\alpha<a$. Off the large set use constant assignments so every $f(z)$ gives $\mu$-large answers on the corresponding source inputs. Give invalid inputs the full set as default. For each input intersect all answers over $z\in V_\alpha$. By normality of $\mu$, on a measure-one set of inaccessible $\eta>\alpha,r$, $\eta$ belongs to all those intersections for inputs in $V_\eta$. This follows by enumerating $V_a$ in type $a$ and taking the club of closure points for the enumeration and inverse. Apply $i$ to this assertion. At $h(\xi)$ for $\xi$ in that measure-one set, $(\xi,s_\xi)$ has rank below $h(\xi)$ since the image of $V_\xi$ is bounded in rank there by regularity of $h(\xi)$. The seed $u$ also lies below that rank. This proves (2).

For these $\xi$, $h(\xi)$ belongs to $E(\xi,s_\xi)$, witnessed by $h|V_{\xi+1}$, using
$$
             h(p\cap V_\xi)=i(p)\cap V_{h(\xi)}.
$$
It follows that $E(\xi,s_\xi)\in i(\mu)$. Inside $M$ choose one witnessing $v_\zeta$ per good $\zeta$ and average by $i(\mu)$ in its normal ultrapower $m$. The source $V_{\xi+1}$ is fixed pointwise, so the averaged map there is elementary from this source into $V_{\sigma+1}^{\operatorname{Ult}(M,i(\mu))}$, sends $\xi$ to $\sigma$ and extends $s_\xi$. The last agreement uses $\operatorname{crit}(m)=\sigma$. The ultrapower is closed under $\sigma$-sequences in $M$ and computes $V_{\sigma+1}$ correctly there, since $|V_\sigma|^M=\sigma$. The moved predicate value is $m(i(p))\cap V_\sigma=i(p)$, by the same fixation. The averaged map thus witnesses the required lift in $M$. Intersect with the two club requirements of §3 to conclude (1) for $\mu$. The rest of §3 works without change.

## 5. Putting both quantifiers on the same full ranks

Here is the consequence for the original problem. Suppose $B$ is **any prescribed actual counterexample** at $(r,a)$. For $\nu$-almost every $q$ one can fix a counterexample $P$ at $(q,r)$, put $P_\delta=P\cap V_\delta$, and fix a single set $J$ in every $D\in\mathcal D_r$ with the following properties.

* Every $\delta\in J$ is an inaccessible above $q$ with $V_\delta\prec V_r$, and $P_\delta$ is a counterexample at $(q,\delta)$.
* For every $\beta<r$ there is one elementary $g:V_r\to V_a$ with critical point $q$, $g(q)=r$, and for **all** $\gamma\in J$ elementary maps
$$
 u_\gamma:V_{\gamma^+}\to V_{a^+},\qquad
 u_\gamma|V_\gamma=g|V_\gamma,\qquad u_\gamma(\gamma)=a.
$$
The images $B_\gamma=u_\gamma(P_\gamma)$ are counterexamples at $(r,a)$. We can require $B_\gamma=B$ for every $\gamma\in J$ with $\gamma\le\beta$.
* For $\delta<\gamma$ in $J$ there is an elementary $v_{\delta\gamma}:V_{\delta^+}\to V_{\gamma^+}$ with critical point $\delta$, sending $\delta$ to $\gamma$ and $P_\delta$ to $P_\gamma$. The same holds with $\gamma=r$ and $P_r=P$. No commutation of these comparison maps is claimed.

**Proof.** Use clause 2 with $p=B$ and take as $G$ the old set of full maps satisfying clause 1 with the empty parameter. More precisely these are the maps whose unmarked full lift lengths belong to every $D\in\mathcal D_r$. The upper proof of clause 1 verifies $h\in H(G)=j(G)$. In the transfer for clause 2 require that the source predicate be a counterexample at the lower pair. In $M$ the source predicate is $B$ itself, which has this property at $(r,a)$ by rank agreement. This gives the desired $P$ and the bounded choices of $g$.

To verify the comparison property, let $E_t(Q)$ be the set of inaccessible $\delta<t$ admitting a map $V_{\delta^+}\to V_{t^+}$ with critical point $\delta$ sending $\delta$ to $t$ and $Q\cap V_\delta$ to $Q$. Write $E=E_r(P)$. For any $D\in\mathcal D_r$ choose a witnessing supercompactness ultrapower $m:V\to N$. We have $m|V_{r^+}\in N$ with full actual domain. This is a witness to $r\in m(E)$, so $E\in D$. Furthermore
$$
               \{\gamma<r:E\cap\gamma\subseteq E_\gamma(P_\gamma)\}
                  \in D .
$$
Indeed $m(E)\cap r=E$, $m(P)\cap V_r=P$, and $E_r(P)$ is computed correctly in $N$ by closure under $\Lambda_r$-sequences, including all the graphs in the test. Intersect $J$ with $E$ and the last displayed set. The comparison with $r$ implies the first bullet concerning $P_\delta$, by elementarity and correctness of the counterexample test in the two ranks.

There is a quantifier issue with the unmarked lifts. Their good set could initially depend on the chosen $g$. In the proof of clause 2 inside $M$, the unmarked requirement on the **full** extensions need not come with a uniform set. We resolve this by including that set in the prefix relation. At the original upper map $h$ let $J_h$ be its unmarked full good lengths below $a$, belonging to every $D\in\mathcal D_a$. Modify the old relation $R$ in §2 of [coherent](coherent.md) by adding a coordinate $L'\subseteq r$ and requiring the full extension to have unmarked lifts on all of $L'$. This relation is old by higher truth, using the definition itself over the designated higher rank. Every $(r,s_\eta,J_h)$ lies in its $H$-image and has rank below $\sigma$, so lies in its $i$-image. Thus we can intersect $J_0$ with the single $J_h$ before transferring. This proves the second bullet. $\square$


**Agreement through regular ranks.** For $\delta<\gamma$ in $J$ restrict $v_{\delta\gamma}$ to $V_{\delta+1}$ and take its image under $u_\gamma$. This graph has rank below $\gamma^+$. It gives
$$
 e_{\delta\gamma}:V_{g(\delta)+1}\longrightarrow V_{a+1},\quad
 \operatorname{crit}(e_{\delta\gamma})=g(\delta),\quad
 e_{\delta\gamma}(g(P_\delta))=B_\gamma.
$$
The domain height here is one successor above $g(\delta)$. In particular
$$
        B_\gamma\cap V_{g(\delta)}=g(P_\delta),\qquad
        (V_{g(\delta)},g(P_\delta))\prec(V_a,B_\gamma).
$$
The latter follows by relativizing each formula to the rank and predicate. This also yields agreement of any two later images $B_\gamma$ on all formulas in $V_{a+1}$ with the predicate as an element and additional parameters from $V_{g(\delta)}$. In fact one can obtain agreement over $V_{a^+}$ by forming the truth set on $V_\delta^n$ for a given formula in $V_{\delta^+}$ with parameter $P_\delta$, transporting to $V_{\gamma^+}$ via $v_{\delta\gamma}$, then via $u_\gamma$. Explicitly, let $S_\delta\subseteq V_\delta^n$ be that set, using codes for the finite tuples, and let $S_\gamma$ be the analogous one. Then $v_{\delta\gamma}(S_\delta)=S_\gamma$ and $S_\gamma\cap V_\delta^n=S_\delta$ because every tuple in $V_\delta^n$ is fixed. Applying $u_\gamma$ to this last equality shows that the target truth set restricted to $V_{g(\delta)}^n$ is $g(S_\delta)$, independent of $\gamma$.

The eventual common restriction to $\lambda=\sup g\,''r$ is
$$
                         B^\dagger=\bigcup_{\delta\in J}g(P_\delta).
$$
For a test on $g\,''r$ pull it back to $r$ and take a closed $y\in P$. The set $g(y)=g\,''y$ belongs to $B^\dagger$, since $|y|<q$ and $y$ is bounded in $r$. Thus $B^\dagger$ reflects there. No bounded subset of $\lambda$ of order type $r$ can reflect it, since below $g(\delta)$ it agrees with a later $B_\gamma$. In particular one cannot conclude that the fixed $B$ agrees with $B^\dagger$ through $\lambda$ by the bounded comparison alone.


## 6. Unbounded recurrence already suffices in this system

One may keep the same $q,P$ and enlarge the lengths in §5 to a set $J^1\supseteq J$ in **all** normal measures on $r$, using the shorter rank maps $V_{\gamma+1}\to V_{a+1}$ for $\gamma\in J^1\setminus J$. This version retains the first two bullets. To see this, use the two prefix tests together, with the two sets of unmarked good lengths as extra coordinates in the old relation in the last paragraph of the proof. At the upper map both tests work by §§3–4. In $M$ both still have the same source predicate $B$ in the bounded part of the argument. Intersect the longer-rank set with the shorter-rank set, which preserves membership in every indicated projection measure. For any normal measure on $r$, almost every $\gamma$ has $P_\gamma$ a counterexample. Indeed its ultrapower at $r$ has $m(P)\cap V_r=P$ and computes $H_{r^+}$ correctly. Intersect $J^1$ with this set and shrink $J$ correspondingly. The counterexample assertion transfers under each shorter rank map, since families, points, tests and witnesses are subsets of the open rank or are coded by such subsets, with the properties of the codes expressible in the successor rank.

For any $\delta<\gamma$ in $J^1$ we still have
$$
                B_\gamma\cap V_{g(\delta)}=g(P_\delta)
$$
directly by applying $u_\gamma$ to $P_\gamma\cap V_\delta=P_\delta$. The comparison maps between source ranks are unnecessary for this equality.

It follows that it would suffice to have $B_\gamma=B$ **unboundedly often** for a single $g$ in this construction. Then $B$ extends $B^\dagger$ and reflects on $g\,''r$. There is no need for stationarity in this last step, because the inverse images of $B$ are the prescribed restrictions of the same weakly stationary $P$. In fact if $B$ fails to reflect there, take an excluding test and pull it back to $r$. Choose a closed $y\in P$. At every length $\gamma$ above $\sup y+1$, $g(y)=g\,''y\in B_\gamma\setminus B$, which witnesses permanent disagreement with $B$.

[L]: ../agreement-branches/lifts.md
[R]: ../selector-lists/reflection.md
[T]: ../agreement/trees.md

