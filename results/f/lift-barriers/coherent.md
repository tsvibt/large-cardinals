> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-lift-barriers/coherent.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Commuting comparison maps on full ranks

We work under the embedding hypotheses of [Full ranks][F]. Write
$$
 R_t=V_{t^+},\qquad \Lambda_t=|V_{t^++\omega}|
$$
for inaccessible $t$. The height of $R_t$ is the successor **cardinal**. Let $\mathcal D_t$ be the projections to $t$ of normal fine $t$-complete measures on $\mathcal P_t(\Lambda_t)$. Call a set of lengths large at $t$ if it belongs to every member of $\mathcal D_t$. We use this only at $t=r,a$, both supercompact.

The comparison maps in [F, §5][F] can be chosen to commute on their **entire domains**. There is also one fixed system on the target side. Every bounded part of the source system can be mapped to the target system, with a prescribed target parameter, by a single open map depending on the bound. We describe separately what remains true with the open map fixed.

## 1. A recursive choice of nested ranges

Fix $p\in R_t$ and, optionally, any list $d:t\to R_t$. On a set $T$ large at $t$ one can choose elementary
$$
 t_\eta:R_\eta\longrightarrow R_t,\qquad
 \operatorname{crit}(t_\eta)=\eta,\qquad t_\eta(\eta)=t
$$
such that $p\in\operatorname{ran}(t_\eta)$, $d\,''\eta\subseteq\operatorname{ran}(t_\eta)$, and
$$
 \operatorname{ran}(t_\xi)\subseteq\operatorname{ran}(t_\eta)
                 \qquad (\xi<\eta\text{ in }T).
$$
The lengths are inaccessible and $V_\eta\prec V_t$.

**Proof.** Use a well-order of the possible graphs. At each inaccessible $\eta<t$ with $V_\eta\prec V_t$, try to choose the first map satisfying the conditions for that length and containing every earlier successful range as a subset of its range. Skip a length if the choice is impossible. Let $T$ consist of the successes.

For any $D\in\mathcal D_t$, take the associated supercompactness ultrapower $m:V\to N$. Closure under $\Lambda_t$-sequences gives $R_t^N=R_t$ and $m|R_t\in N$ as in [F, §2][F]. The latter graph is elementary into $R_{m(t)}^N$. We also have $V_t\prec V_{m(t)}^N$ since $m$ fixes $V_t$ pointwise. At stage $t$ of the moved recursion the graph $m|R_t$ hits $m(p)$ and all of $m(d)\,''t$. Earlier successes are indexed by $m(T)\cap t=T$. At such an index $\xi$ the moved graph is $m(t_\xi)$ and
$$
 \operatorname{ran}(m(t_\xi))=m\,''\operatorname{ran}(t_\xi)
                       \subseteq m\,''R_t,
$$
since $|R_\xi|<t$. Thus there is a candidate at stage $t$, irrespective of which candidates were used earlier. This gives $t\in m(T)$, proving the claim. $\square$

Write $t_t=\mathrm{id}_{R_t}$. For $\xi<\eta$ in $T\cup\{t\}$ put
$$
 t_{\xi\eta}=t_\eta^{-1}\circ t_\xi,\qquad
 p_\eta=t_\eta^{-1}(p).
$$
Each transition is elementary, fixes $V_\xi$ pointwise and takes $\xi$ to $\eta$. It takes $p_\xi$ to $p_\eta$. We have $t_{\eta\zeta}t_{\xi\eta}=t_{\xi\zeta}$, with composition read from right to left. If $p\subseteq V_t$, then $p_\eta=p\cap V_\eta$ by testing membership on the fixed open rank. For general $p\in R_t$ we only use the preimage.

A useful rank check is that $t_{\xi\eta}\in R_\eta$. Its domain has cardinality less than $\eta$, so the ranks of all values are bounded in the regular cardinal $\eta^+$. In particular $t_{\xi\eta}\in V_t$ when $\eta<t$. Also, for $\xi<\eta<t$, the whole earlier top map is recovered by $t_\eta(t_{\xi\eta})=t_\xi$. Here $t_\eta$ fixes the source $R_\xi$ pointwise and takes it to itself.

## 2. One prescribed target system

Use $H:B_a\to B_b$, $h=H|V_a$ with critical point $r$ and $h(r)=a$. The open factor satisfies
$$
 i:V\to M,\qquad i|V_a=h,\quad i(a)=\sigma=\sup h\,''a,
 \quad V_\sigma\subseteq M,\quad {}^{<a}M\subseteq M .
$$
Write $\nu=\{A\subseteq r:r\in i(A)\}$. Let $G$ be any old set of admissible full maps as in [Coherent measures, §1][C], with $h\in H(G)$.

Fix **any** $p\in R_a$. Prescribe a system $(T,(t_\eta)_{\eta\in T})$ as in §1 for $t=a$ and this $p$, optionally with the list $d$. Neither the system nor $p$ needs to be old. The result applies to any system satisfying the stated properties, regardless of how it was chosen.

**Theorem.** For $\nu$-almost every $q<r$ one can fix $P\in R_r$ and a system $(J,(v_\delta)_{\delta\in J})$ as in §1 at $r$ with parameter $P$, where $J\subseteq(q,r)$. Write $v_r=\mathrm{id}_{R_r}$, $v_{\delta\gamma}=v_\gamma^{-1}v_\delta$ and $P_\delta=v_\delta^{-1}(P)$. For each $\beta<r$ there is an elementary $g:V_r\to V_a$ in $G$ of critical point $q$ with $g(q)=r$ satisfying, for $\delta<\gamma$ in $J\cap(\beta+1)$,
$$
 \begin{aligned}
 g(\delta)&\in T, & g(P_\delta)&=p_{g(\delta)},\\
 g(v_{\delta\gamma})&=t_{g(\delta),g(\gamma)} .
 \end{aligned}
$$
The first line holds for **every** $\delta\in J\cap(\beta+1)$, including a possible last length.

On this block the simultaneous elementary lifts are given by
$$
 u_\delta=t_{g(\delta)}\circ (g|R_\delta):R_\delta\to R_a .
$$
They extend $g|V_\delta$, take $\delta$ to $a$, satisfy $u_\delta(P_\delta)=p$ and commute by $u_\gamma v_{\delta\gamma}=u_\delta$. For each $\rho<r$ one can fix the initial restriction $g|V_{|\rho|^++\omega}$ in advance of all bounds. This fixes the indicated $u_\delta$ for $\delta\le\rho$ whenever they are required.

If a list $d:a\to R_a$ is prescribed as above, the source system can carry a single list $c:r\to R_r$ with $c\,''\delta\subseteq\operatorname{ran}(v_\delta)$ and
$$
 u_\delta(v_\delta^{-1}(c(\xi)))=d(g(\xi))\qquad(\xi<\delta)
$$
throughout each block.

**Proof.** Work at index $r$ in $M$. Use the given system at $a$ as the source, $p$ as the source parameter and $d$ as the source list. Discard lengths $\le r$ from the source. These data and the checks of largeness at $a$ are correct in $M$ by rank agreement below $\sigma$. The target system is $i((t_\eta)_{\eta\in T})$ on $i(T)$, with target parameter $i(p)$ and list $i(d)$.

Fix $\rho,\beta<a$. Choose $\theta<a$ high enough to include $V_\rho$, the ranks $R_\gamma$ for the relevant lengths through $\beta$, all corresponding transition graphs between those lengths, and $V_{|\rho|^++\omega}$ in $V_\theta$. In particular take $\theta$ above the successor cardinals of all these lengths. The prefix argument in [C, §2][C] gives a full $g'\in i(G)$ in $M$ of critical point $r$ extending $h|V_\theta$. In that argument the old relation on pairs $(q',s)$ asks if $s$ extends to a full map in $G$ of critical point $q'$. Its $H$-image contains $(r,h|V_\theta)$ by the witness $h$, and its $i$-image agrees there by restricting the old relation below successive open ranks.

Now $g'(\gamma)=i(\gamma)$ for all the indicated lengths. The moved system at this index has top map $i(t_\gamma)$. The displayed identities of the theorem follow since the preimages and transition graphs in question lie in $V_\theta$ where $g'=i$. In particular the lift at $\gamma$ is
$$
 i(t_\gamma)\circ(g'|R_\gamma)=i\circ t_\gamma.
$$
The left side defines the graph in $M$, even though the whole family of restrictions of $i$ need not be there. The list equality follows by evaluating this composition on $t_\gamma^{-1}(d(\xi))$. The prefix through $\rho$ came from $h$ and is independent of $\beta$. This verifies the moved assertion at $r$, giving the theorem by the definition of $\nu$. For clarity, in the original statement $g|R_\delta$ is elementary into $R_{g(\delta)}$ by preservation of set satisfaction. Commutation follows by applying $g$ to evaluation of $v_{\delta\gamma}$ and using the transition identity. $\square$

For a prescribed counterexample $B$ at $(r,a)$ take $p=B$. We can require $P$ to be a counterexample at $(q,r)$, because the source $B$ has this property at $(r,a)$ in $M$. If $B=h(\vec C)(r)$, impose $P=C_q$ in the same transfer, using $i(\vec C)(r)=B$. The counterexample test is computed correctly on these full ranks, so each $P_\delta=P\cap V_\delta$ is a counterexample at $(q,\delta)$.

## 3. All bounded parts with one open map

One may additionally arrange that **each** of the maps $g$ supplied for a bound in §2 admits unmarked elementary lifts
$$
 w_\gamma:R_\gamma\to R_a,\qquad
 w_\gamma|V_\gamma=g|V_\gamma,\qquad w_\gamma(\gamma)=a
                         \qquad(\gamma\in J)
$$
on the **same** set $J$, with $w_\gamma=u_\gamma$ through the bound. To see this, intersect the source lengths at index $r$ in $M$ with the unmarked full lift lengths $J_h$ of $h$ from [F, §3][F], large at $a$. In the old prefix relation include a coordinate for the set of lengths on which the extension must have unmarked lifts. The upper witness is $h$ for the extra coordinate $J_h$, and $J_h\in V_\sigma$. This is precisely the uniformity argument of [F, §5][F]. Restricting the source system preserves all its identities.

Fix such a $g$. The system below $r$ gives transition maps $g(v_{\delta\epsilon})$ between ranks $R_{g(\delta)}$ and $R_{g(\epsilon)}$ for $\delta<\epsilon$ in $J$. They commute by elementarity. At **any** $\gamma\in J$ put
$$
 e_{\delta\gamma}=w_\gamma(v_{\delta\gamma})\qquad (\delta\in J\cap\gamma).
$$
These maps are elementary
$$
 e_{\delta\gamma}:R_{g(\delta)}\to R_a,\qquad
 \operatorname{crit}(e_{\delta\gamma})=g(\delta),\qquad
 e_{\delta\gamma}(g(\delta))=a .
$$
Indeed the graph $v_{\delta\gamma}$ belongs to $R_\gamma$ by the rank check in §1. For each fixed formula $\varphi$, the assertion
$$
 \forall\vec x\in (R_\delta)^n\,
 [\varphi^{R_\delta}(\vec x)\ \longleftrightarrow \varphi(v_{\delta\gamma}(\vec x))]
$$
holds in $R_\gamma$, using coordinatewise evaluation. Transfer each such assertion separately by $w_\gamma$. This avoids needing a truth predicate for $R_\gamma$ inside itself. The critical point and endpoint properties transfer directly.

For $\delta<\epsilon<\gamma$ in $J$ we get
$$
 e_{\epsilon\gamma}\circ g(v_{\delta\epsilon})=e_{\delta\gamma},
 \qquad e_{\delta\gamma}(g(P_\delta))=w_\gamma(P_\gamma).
$$
Here $v_{\delta\epsilon},P_\delta\in V_\gamma$, so $w_\gamma$ acts there by $g$. At a marked terminal length $\gamma\le\beta$ one has the stronger identity
$$
 e_{\delta\gamma}=t_{g(\delta)} .
$$
Indeed $w_\gamma=t_{g(\gamma)}\circ(g|R_\gamma)$ and §1 recovers the earlier top map from the transition. Thus for a fixed $g$, all bounded parts of its transported system have commuting maps into the actual full target rank. On the marked block they are the very maps of the prescribed target system. The maps to the target for different terminal lengths beyond the block need not agree.

## 4. A sufficient condition involving only the transitions

Suppose $P$ is a counterexample as in §2. For **one** $g$ it would suffice to have an unbounded $I\subseteq J$ with $g\,''I\subseteq T$ and
$$
 g(v_{\delta\gamma})=t_{g(\delta),g(\gamma)}
                          \qquad(\delta<\gamma\text{ in }I).
$$
No equations on the marks are required. Indeed the composites of §2 on $I$ commute, so all the $u_\delta(P_\delta)$ are the same counterexample $B'$ at $(r,a)$. For every $y\in P$, choose $\delta\in I$ above its rank. Then $g\,''y=g(y)=u_\delta(y)\in B'$ because $|y|<q$. Pulling any closure test on $g\,''r$ back to $r$ proves reflection there, a contradiction.

More generally, it suffices to find a single family of elementary maps $e_\delta:R_{g(\delta)}\to R_a$ fixing $V_{g(\delta)}$ pointwise, taking $g(\delta)$ to $a$, and satisfying $e_\gamma g(v_{\delta\gamma})=e_\delta$ on an unbounded set of lengths. Composing with $g|R_\delta$ gives the same proof. Section 3 supplies such families on all bounded sets with one $g$, without compatibility between the choices for different bounds. The passage to an unbounded set remains open.

[F]: ../common-parameter/full.md
[C]: ../common-parameter/coherent.md
