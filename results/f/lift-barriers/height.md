> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-lift-barriers/height.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 7 links remapped. Not peer reviewed.

# Arbitrary target ranks with commuting comparisons

Use the setting of [full ranks](../common-parameter/full.md) and [coherent measures](../common-parameter/coherent.md). Fix $h:V_a\to V_b$ from a covering, $r=\operatorname{crit}(h)$, $h(r)=a$, with $a$ supercompact. The open factor $i:V\to M$ has $i|V_a=h$, $i(a)=\sigma$, $V_\sigma\subseteq M$ and $M^{<a}\subseteq M$. Write $\nu$ for the normal measure derived at $r$. Fix an old set $G$ of allowed elementary maps $g:V_r\to V_a$, with $g(\operatorname{crit}(g))=r$ and $h\in H(G)$ as in [coherent §1](../common-parameter/coherent.md).

The target of the bounded common-parameter construction can be **any sufficiently high full rank**. The source heights need to be chosen along with the maps. The maps between source ranks now commute, and the lifts to the target commute with them. Even the whole sequence of open maps, one per bound, can be kept unchanged across a proper class of target heights. This does not make the open map independent of the bound.

## 1. Statement

Fix $B\subseteq V_a$ and any set $p$. Take $\theta>a+\omega$ with $B,p\in V_\theta$. For $\nu$-almost every $q<r$ there are the following data.

* A set $P\subseteq V_r$ and a set $J\subseteq(q,r)$ belonging to a normal measure on $r$ as specified in §2. Each $\delta\in J$ is inaccessible and $V_\delta\prec V_r$.
* For $\delta\in J$, a height $\delta+\omega<\tau_\delta<r$ and a parameter $x_\delta\in V_{\tau_\delta}$. Write $P_\delta=P\cap V_\delta$.
* For $\delta<\gamma$ in $J$, $\tau_\delta<\gamma$ and there is an elementary
  $$
            v_{\delta\gamma}:V_{\tau_\delta}\longrightarrow V_{\tau_\gamma}
  $$
  of critical point $\delta$ taking $(\delta,P_\delta,x_\delta)$ to $(\gamma,P_\gamma,x_\gamma)$. These maps commute, so $v_{\gamma\epsilon}v_{\delta\gamma}=v_{\delta\epsilon}$ for $\delta<\gamma<\epsilon$.
* For every $\beta<r$ there is $g_\beta\in G$ of critical point $q$ and there are elementary maps for **all** $\delta\in J\cap(\beta+1)$
  $$
    u_{\beta\delta}:V_{\tau_\delta}\longrightarrow V_\theta,
    \qquad u_{\beta\delta}|V_\delta=g_\beta|V_\delta,\qquad
    u_{\beta\delta}(\delta,P_\delta,x_\delta)=(a,B,p).
  $$
  For $\delta<\gamma$ in this bounded set,
  $$
                        u_{\beta\gamma}v_{\delta\gamma}=u_{\beta\delta}.
  $$

If $B$ is a counterexample to $W(r,a)$, we can require $P$ to be one at $(q,r)$, and all $P_\delta$ are then counterexamples at $(q,\delta)$. If $B=h(\vec C)(r)$ for a given sequence $\vec C$ in $V_a$, one can require $P=C_q$. When $\theta$ is inaccessible the $\tau_\delta$ can all be required inaccessible. More generally the source ranks inherit every first-order assertion true of the target rank with the indicated constants.

## 2. Measures and the choice of the covering

For a supercompact $t$, let $\mathcal D_t(\Lambda)$ consist of the normal measures on $t$ obtained by projecting a normal fine $t$-complete measure on $\mathcal P_t(\Lambda)$ via $z\mapsto z\cap t$, for an ordinal $\Lambda\ge t$. Let
$$
                    \mathcal D_t^\infty=\bigcap_{\Lambda\ge t}\mathcal D_t(\Lambda).
$$
The classes in the intersection are decreasing by projection. There is an ordinal $L(t)$ such that $\mathcal D_t(L(t))=\mathcal D_t^\infty$. For each normal measure that eventually drops out, take its first failure, then take a common upper bound. Consequently this intersection is nonempty. Both $a$ and $r$ are supercompact here, the latter by the trace argument in [full §2](../common-parameter/full.md).

For a fixed covering and any one fixed $r\le\Lambda<a$, we can require $J$ to belong to **some** member of $\mathcal D_r(\Lambda)$. For the stronger conclusion
$$
                     J\in D\qquad(D\in\mathcal D_r^\infty)
$$
it suffices to choose the covering with $\sigma>L(a)+\omega$. This is available from the unbounded supply of second images in [factor §3](../rank-and-extensions/factor.md). The stronger conclusion then works for all target heights with that same covering. We do not identify the internal and external classes of measures projecting at arbitrarily high ordinals.

## 3. A nested system at the upper critical point

First suppose $\theta$ is a regular cardinal above $a$. Work in $V$. At each $\xi\in(r,a)$ try to choose an elementary
$$
          w_\xi:V_{t_\xi}\longrightarrow V_\theta,\qquad
          \xi+\omega<t_\xi<a,\qquad
          \operatorname{crit}(w_\xi)=\xi,\qquad w_\xi(\xi)=a,
$$
with $B,p$ in the range. Require $\xi$ inaccessible, $V_\xi\prec V_a$, and for **every earlier successful stage** $\zeta$ require
$$
       t_\zeta<\xi,\qquad
       \operatorname{ran}(w_\zeta)\subseteq\operatorname{ran}(w_\xi),
       \qquad w_\zeta\in\operatorname{ran}(w_\xi).
$$
Skip a stage exactly when no candidate exists. One well-order of the set of potential witnesses suffices to make the recursion. Let $J_0$ be the set of successful stages.

**Claim.** $J_0$ belongs to every $D\in\mathcal D_a^\infty$.

Realize $D$ as the projection of a supercompactness measure with index at least $|V_{\theta+\omega}|$. Its ultrapower $m:V\to N$ is closed under sequences of this length, computes $V_\theta$ correctly and contains $m|V_\theta$. At stage $a$ of the moved recursion this graph is a candidate, with source height $\theta<m(a)$. It sends $a$ to $m(a)$, hits $m(B),m(p)$, and $V_a\prec V_{m(a)}^N$ by restriction. For each earlier success $\zeta$, the earlier map in the moved recursion is $m(w_\zeta)$. Its entire domain is fixed pointwise, so
$$
                   m(w_\zeta)=(m|V_\theta)\circ w_\zeta .
$$
Also $w_\zeta\in V_\theta$ by regularity of $\theta$ and $|V_{t_\zeta}|<a$. This checks both range requirements. Thus $a\in m(J_0)$, which proves the claim.

Put $y_\xi=w_\xi^{-1}(p)$. The preimage of $B$ is $B\cap V_\xi$ since $w_\xi$ maps $V_\xi$ to $V_a$ and fixes its elements. For $\xi<\eta$ in $J_0$ put
$$
                  d_{\xi\eta}=w_\eta^{-1}\circ w_\xi .
$$
This map is elementary by inclusion of the ranges. It fixes $V_\xi$ pointwise, sends $\xi$ to $\eta$, and carries both preimages to the corresponding later ones. The maps commute. In fact $d_{\xi\eta}\in V_{t_\eta}$ and $w_\eta(d_{\xi\eta})=w_\xi$, by the last range requirement and $t_\xi<\eta$.

For general $\theta$ do this at a larger regular cardinal, with $\theta$ itself as a further marked element. Restrict each $w_\xi$ to the rank whose height is the preimage of $\theta$, and use these new heights as $t_\xi$. The range inclusions survive restriction since the ranges are intersected with $V_\theta$. The assertion that earlier graphs are elements of later ranges need not survive this step. The comparisons are still elementary and commute. The lower bounds on the heights follow from $\theta>a+\omega$.

## 4. Transfer of the whole system

All the source data $J_0,t_\xi,y_\xi,d_{\xi\eta}$, including the indexed collections of them, belong to $V_\sigma$. This uses $t_\xi<a$, even when $\theta$ is much greater than $\sigma$. For each $\xi\in J_0$ the map
$$
                  U_\xi=i\circ w_\xi:V_{t_\xi}\longrightarrow V_{i(\theta)}^M
$$
belongs to $M$ by closure under sequences shorter than $a$. Indeed its domain has size less than $a$, and an enumeration of that domain is in $V_a$. It is elementary by preservation of set satisfaction and the correctness of its domain in $M$. It agrees with $h$ on $V_\xi$, sends $(\xi,B\cap V_\xi,y_\xi)$ to $(\sigma,i(B),i(p))$ and satisfies $U_\eta d_{\xi\eta}=U_\xi$. Every bounded subfamily belongs to $M$ by the same closure.

For any $\alpha<a$, the prefix $h|V_\alpha$ has a full extension of critical point $r$ in $i(G)$ inside $M$, by [coherent §2](../common-parameter/coherent.md). This single extension and the bounded family of $U_\xi$ for $\xi\le\alpha$ verify the required assertion at that bound in $M$. Use $B$ as the fixed source predicate. Its counterexample status, when required, is correct in $M$ by rank agreement. The additional preimage clause follows from $i(\vec C)(r)=B$.

For the first measure conclusion of §2 take any external $D\in\mathcal D_a^\infty$. It belongs to $M$ and witnesses $J_0\in D$ there with $D\in\mathcal D_a(i(\Lambda))^M$, since $i(\Lambda)<\sigma$ and $M$ computes the relevant bounded ranks correctly. For the stronger conclusion, any $D\in(\mathcal D_a^\infty)^M$ projects in $M$ at $L(a)$. If $L(a)+\omega<\sigma$, that witness remains correct in $V$, so $D\in\mathcal D_a^\infty$ externally and $J_0\in D$.

This proves the moved assertion at index $r$. Pulling back by $i$ proves §1. The indexed collection of *all* $U_\xi$ was never needed inside $M$.

## 5. How much can be fixed at once?

For any definable unbounded class of allowed $\theta$, the same $q,P,J$, all source heights, marked preimages and comparisons, and even the **entire sequence** $\langle g_\beta:\beta<r\rangle$ work for unboundedly many $\theta$, for $\nu$-almost every $q$. Only the maps into the target rank may then have to vary.

Indeed for each $q$ with bounded successful heights take a bound. Above the supremum of this set of bounds, §1 implies that the remaining $q$ form a $\nu$-large set. For any such $q$ there are only set many possibilities for all the displayed data together. If each worked only boundedly often, the same argument with the least bounds would contradict unboundedness for this $q$. The proof also allows $p=p_\theta$ to depend definably on $\theta$, keeping all its preimages fixed. This is a scheme for definable classes, requiring no class choice.

There is a separate way of getting **specified** target ranks simultaneously. Given a sequence $\langle (\theta_j,p_j):j<r\rangle$ with $\theta_j>a+\omega$ and $B,p_j\in V_{\theta_j}$, use the whole sequence as $p$ at a higher target. For $j<q$ each bounded lift fixes $j$. Restricting it at the preimage of $\theta_j$ yields the conclusions for $(\theta_j,p_j)$ with the same $g_\beta,P,J$. The source heights and parameters for that coordinate are read from $x_\delta(j)$ and are respected by the comparisons. Thus any prescribed list of length less than $r$ works in full for $\nu$-almost every $q$.

## 6. Larger critical points inside the same bounded family

For regular cardinal $\theta>a$ the earlier-graph requirement of §3 gives an additional conclusion. With the notation of §1, $v_{\delta\gamma}\in V_{\tau_\gamma}$ and $v_{\gamma\epsilon}(v_{\delta\gamma})=v_{\delta\epsilon}$ for $\delta<\gamma<\epsilon$. In §3 this follows by applying the common map $w_\epsilon$ to the two sides. It transfers with the source data.

Fix $\beta$ and $\delta<\gamma$ in $J\cap(\beta+1)$. Then
$$
 e_{\beta\delta}=u_{\beta\gamma}(v_{\delta\gamma}):
 V_{g_\beta(\tau_\delta)}\longrightarrow V_\theta
$$
is elementary with critical point $g_\beta(\delta)$ and sends
$$
          (g_\beta(\delta),g_\beta(P_\delta),g_\beta(x_\delta))
                   \longmapsto (a,B,p).
$$
The graph is independent of the later $\gamma$ by the two commutation identities. For elementarity of the graph one may transfer the graph identity itself from §3, where $U_\eta(d_{\xi\eta})=i(w_\xi)$ is elementary into $V_{i(\theta)}^M$. This avoids needing a satisfaction predicate for a rank inside itself.

If $B$ is a counterexample, one fixed $g$ working through unboundedly many bounds would give $g\,''y\in B$ for every $y\in P$ by choosing a successful length above the rank of $y$. This contradicts nonreflection on $g\,''r$ as in [full §6](../common-parameter/full.md). Fixing the target parameter and commuting across all shorter lengths at each bound still leaves precisely this dependence on the bound.
