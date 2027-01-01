> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-agreement-branches/lifts.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# A fixed elementary map with many correct partial lifts

Use the hypotheses of [hull](hull.md) with $r<a$ inaccessible and $r$ supercompact up to $a$. Write $H_{t^+}$ for the sets of hereditary size at most $t$. Correctness below always means correctness in the ambient universe.

## 1. An equivalent test with no coherence at successor rank

Consider an elementary
$$
                g:V_r\to V_a,\qquad q=\operatorname{crit}(g),\qquad g(q)=r .
$$
For $p\in H_{a^+}$ let $L(g,p)$ consist of the inaccessible $\delta\in(q,r)$ with $V_\delta\prec V_r$ such that there is a transitive $K_\delta$ of size $\delta$ satisfying
$$
  V_\delta\cup\{\delta\}\subseteq K_\delta,\qquad
  K_\delta\prec_{\Sigma_1}H_{\delta^+}
$$
and an elementary
$$
     k_\delta:K_\delta\to H_{a^+},\qquad
     k_\delta|V_\delta=g|V_\delta,\qquad
     k_\delta(\delta)=a,\qquad p\in\operatorname{ran}(k_\delta).
$$
In particular $k_\delta(q)=r$. We use ordinary stationarity on the regular cardinal $r$ in the following test.

**Theorem.** The following are equivalent.

1. $W(r,a)$.
2. For each $p\in H_{a^+}$ there is a $g$ as above with $L(g,p)$ in every normal measure on $r$.
3. For each $p\in H_{a^+}$ there is a $g$ as above with $L(g,p)$ stationary in $r$.

In (2) the witnesses can even be taken from an increasing continuous chain of elementary submodels on the target side, using its good stages. In (3) one need not impose any compatibility on the lifts beyond agreement with $g$ on their open ranks.

**Proof of 1 implies 2.** Use [hull §1](hull.md) with a prescribed $T$ containing $p$, requiring $p\in Z$. Let $k:K\to H_{a^+}$ uncollapse $Z$. It has critical point $q$, maps $q$ to $r$ and $r$ to $a$, and $V_r\subseteq K$ by correctness. Thus $g=k|V_r$ works on the open ranks.

Choose a bijection $c:r\to K$. Put $U_\delta=c\,''\delta$. For club many $\delta<r$ we have
$$
 U_\delta\prec K,\quad U_\delta\cap V_r=V_\delta,\quad
 U_\delta\cap r=\delta,\quad V_\delta\prec V_r,\quad
 r,k^{-1}(p)\in U_\delta .
$$
For the second condition close under bounds on ranks of enumerated elements in $V_r$ and bounds on the indices of each $V_\alpha$ for $\alpha<r$. The bounds exist by inaccessibility. The elementary conditions use finitary Skolem functions.

Fix any normal measure $D$ on $r$ with ultrapower $m:V\to M$. At index $r$ of the moved sequence, $m(c)\,''r=m\,''K$. Its collapse is $K$. As $K\prec_{\Sigma_1}H_{r^+}\prec_{\Sigma_1}V$, this collapse is $\Sigma_1$-correct also in $M$, because existential witnesses in $M$ work in $V$ and witnesses in $K$ work in $M$. And $r$ is inaccessible in $M$. By Łoś, for $D$-almost every $\delta$, the transitive collapse of $U_\delta$ is $\Sigma_1$-correct and $\delta$ is inaccessible. On the club above, the inverse collapse followed by $k$ has all the required properties. Its range is $k\,''U_\delta$.

The implication from 2 to 3 uses measurability of $r$.

**Proof of 3 implies 1.** If $W(r,a)$ fails, take $p=B$ to be a weakly stationary counterexample. For each $\delta\in L(g,B)$ the preimage of $B$ under $k_\delta$ is externally weakly stationary on $\mathcal P_q(\delta)$. As in [exactness §2](exactness.md), an excluding test would be an existential witness with bounded verification, hence would exist in $K_\delta$. Pulling back any local test then gives a member of $B$ closed under it and contained in $g\,''\delta$, by pointwise transport of sets of size below $q$.

For any test on $x=g\,''r$, club many $\delta<r$ have $g\,''\delta$ closed under that test. At a good $\delta$ in this club, apply the preceding argument to the restriction. This makes $x$ a reflecting point for $B$, a contradiction. $\square$

## 2. The F hypotheses supply the lifts for old parameters

Now assume $P_*(a,b)$ at a supercompact $a$, with one fixed covering $H$, $h=H|V_a$, and critical point $r$ as in [lifting][J]. Let $U_0$ denote its seed measure testing old sets at $S=h\,''a$.

**Theorem.** For each $p\in B_a$ the following set belongs to $U_0$.
$$
  \{x\in I:\exists g\ [g\text{ as in §1},\ g\,''r=x,
          \ L(g,p)\text{ belongs to every normal measure on }r]\}.
$$
This includes the parameter-free statement. The ranges can therefore be restricted to any fixed old large set, for example the coding set of [agreement][A]. One can also hit together a prescribed list of fewer than $r$ old parameters by coding the list into one old parameter. The preimage of its length is the length, since the critical point can be required above this length by the old cone and the initial segment condition on $x$.

**Proof.** Fix a bijection $w:a\to V_a$ coded in $B_a$. A well-order in the family suffices by reordering by rank first. All references to functions of this size can be expressed with their tagged graphs. Define $B\subseteq\mathcal P_r(a)$ by requiring for $z\in B$, writing $\delta=\operatorname{otp}(z)$, that $\delta$ be inaccessible and that some $Z$ satisfy
$$
 \begin{gathered}
 Z\prec H_{a^+},\quad |Z|=\delta,\quad r,a,w,p\in Z,\quad Z\cap a=z,\\
 \operatorname{Coll}(Z)\prec_{\Sigma_1}H_{\delta^+}.
 \end{gathered}
$$
This definition takes place in the designated higher rank, so $B\in B_a$. It belongs to every normal fine $r$-complete measure on $\mathcal P_r(a)$. Indeed choose a transitive $T\prec H_{a^+}$ of size $a$ containing the named parameters and all ordinals below $a$. In the ultrapower by such a measure with map $u$, take $Z=u\,''T$ at $z=u\,''a$. It has size $a$ there, intersects $u(a)$ in $u\,''a$, and has collapse $T$, which is $\Sigma_1$-correct as in [hull §1](hull.md).

Apply the [trace lemma][R] to the open factor $i$ of $h$. For every normal measure on $a$, almost every $\delta<a$ satisfies
$$
                     h\,''\delta\in i(B)\quad\text{and hence}\quad
                     h\,''\delta\in H(B).
$$
For the last implication restrict $B$ to $V_\beta$ with $\delta<\beta<a$ sufficiently large. The restriction belongs to $V_a$, so both images agree below $h(\beta)$, above the rank of $h\,''\delta$. This is the calculation of [lift §1][L].

By higher truth, $H(B)$ has precisely the displayed definition with $a,b,H(w),H(p)$ replacing $r,a,w,p$. Intersect the good lengths with the club on which $w\,''\delta=V_\delta$ and $V_\delta\prec V_a$, and require $\delta>r$. For any witnessing $Z$ at $h\,''\delta$ we have
$$
           Z\cap V_b=H(w)\,''(h\,''\delta)=h\,''V_\delta .
$$
The first equality uses the bijection and its inverse in $Z$. Consequently the inverse collapse of $Z$ agrees with $h$ on $V_\delta$ and sends $\delta$ to $b$. Thus the upper analogue of $L(h,H(p))$ belongs to every normal measure on $a$.

Finally the set of $x$ in the theorem is itself an old predicate, definable over $V_{s(a)}$ from the allowed parameters. Higher truth carries its definition to the upper one, just verified at $S$ with witness $h$. The seed calculation proves the theorem. $\square$

## 3. What a failure must do

Fix any of the $g$ obtained in §2 without parameters. If $W(r,a)$ fails, each good partial lift hits **some** actual counterexample $B_\delta$, by elementarity into $H_{a^+}$ and the computation of $W$ there. Each reflects on $g\,''\delta$ by the proof of §1. Yet for each fixed actual counterexample $B$, the set $L(g,B)$ is nonstationary. Explicitly, an excluding test for $B$ on $g\,''r$ gives a club of lengths at which **no** such lift can hit $B$.

Hence for any list $\langle B_\xi:\xi<r\rangle$ of counterexamples, on a club of $\delta$ no allowed lift at $\delta$ hits any $B_\xi$ for $\xi<\delta$, by diagonal intersection. In particular no choice of lifts on a stationary set can select their counterexamples regressively from a fixed list. This holds even when the lifts and the list may be chosen after seeing $g$.

The missing step has a precise form. In the failure case, obtain a single counterexample in the ranges at stationarily many lengths, allowing the lifts themselves to vary. The calculation in §2 produces fixed open-rank maps and correct lifts but supplies this common parameter only for the old family. A counterexample cannot be old.

## 4. Long nested systems already exist

There is a normal measure $D$ on $r$ concentrating on measurable cardinals. Indeed take a supercompactness map up to $a$ and derive $D$ at $r$. The target sees $r$ measurable because it is closed under $a$-sequences, $2^r<a$, and it therefore contains a normal measure on $r$.

Take $g$ from §2. For $D$-almost every $\gamma<r$ we may take a lift $k_\gamma$ from §1 and $\gamma$ is measurable. Fix such a $\gamma$, put $Z_\gamma=\operatorname{ran}(k_\gamma)$, and name any finite tuple from $Z_\gamma$. There is an increasing continuous chain of submodels of $Z_\gamma$ whose union is $Z_\gamma$ and whose stages at a set of $\delta<\gamma$ large for **every** normal measure on $\gamma$ are themselves ranges of lifts as in §1, containing that tuple. More precisely, take a bijection $c:\gamma\to K_\gamma$ and the sets $k_\gamma\,''(c\,''\delta)$, starting where elementarity and the named constants hold and restricting to a club for the elementary chain. The proof of 1 implies 2 in §1 applies verbatim with $K_\gamma,k_\gamma$ in place of $K,k$. On the good stages the open maps agree with $g|V_\delta$ because $k_\gamma$ already extends $g|V_\gamma$.

Under failure, take a counterexample in $Z_\gamma$ as the named parameter. Thus one counterexample can already be shared along nested systems of arbitrarily large order type below $r$, even on measure-one subsets of many measurable $\gamma$. The parameter may depend on the upper endpoint of the system.

## 5. The same question inside a normal ultrapower

For a normal measure $D$ on $r$ write $m:V\to M$ for its ultrapower. We have $m(a)=a$ by inaccessibility. Each ordinal below $m(a)$ is represented by a function $r\to a$ with bounded range, and $m(\beta)<a$ for $\beta<a$ by the cardinality bound on representatives. Moreover $H_{r^+}^M=H_{r^+}$ by closure under $r$-sequences and coding by relations on $r$.

For fixed $g,p$ as in §1, $L(g,p)\in D$ is equivalent to the existence **in $M$** of an elementary
$$
 k_*:K_*\longrightarrow H_{a^+}^{M},\qquad
 k_*(q)=m(r),\quad k_*(r)=a,\quad m(p)\in\operatorname{ran}(k_*),
$$
where $K_*$ is transitive of size $r$, contains $V_r\cup\{r\}$ as a subset, $K_*\prec_{\Sigma_1}H_{r^+}$, and
$$
                     k_*|V_r=m\circ(g|V_r).
$$
Indeed these are exactly the requirements at $r$ of $m(L(g,p))$. The moved open map agrees with the displayed composition on $V_r$ since $m$ fixes $V_r$ pointwise. Also $V_r\prec V_{m(r)}^M$ by the same pointwise fixation. In particular the correctness of $K_*$ is genuine in the ambient universe. The target and critical image have changed.

Under failure, with $g$ from §2, every such $k_*$ hits a counterexample $B_*$ in $M$ for the moved pair $(m(r),a)$. Every one of these counterexamples has the following external trace property. Define
$$
              B^- = \{y\in\mathcal P_r(a): m(y)\in B_*\}.
$$
Then $B^-$ reflects at $x=g\,''r$. Indeed $k_*^{-1}(B_*)$ is externally weakly stationary on $\mathcal P_q(r)$ by correctness. Pull tests back from $x$ to $r$. For each resulting small closed witness $y$, we have $y\in V_r$ and
$$
                   m(g\,''y)=m(g(y))=k_*(y)\in B_* .
$$
So $g\,''y$ works. In particular no such $B_*$ can be $m(B)$ for a ground counterexample $B$. Even containment of $B^-\cap\mathcal P_r(x)$ in any one ground counterexample is impossible. Merely finding an internal counterexample in the range of $k_*$ does not give that containment.

[A]: ../bounded-reflection/agreement.md
[J]: ../normality/lifting.md
[R]: ../selector-lists/reflection.md
[L]: ../bounded-reflection/lift.md
