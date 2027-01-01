> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-common-parameter/paired.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# The same source, with either the map or the parameter held fixed

The two bounded constructions can use **the same transitive model, enumeration, elementary chain, critical point and marked counterexample in the domain**. When the parameter is fixed on the target side, one enumeration of a transitive elementary submodel specifies all the images in the chain.

Use the setting of [partial lifts][L] §2. Write $H:B_a\to B_b$ for one fixed covering, $h=H|V_a$, $r=\operatorname{crit}(h)$, $h(r)=a$, and assume $a$ supercompact. The open factor is $i:V\to M$ with $i|V_a=h$, $i(a)=\sigma=\sup h\,''a$, $V_\sigma\subseteq M$. Put $\nu=\{A\subseteq r:r\in i(A)\}$.

Suppose $W(r,a)$ fails. This assumption lets us name an actual counterexample. Under $W(r,a)$ the ordinary common-parameter problem is already settled by [L] §1. A counterexample at $(s,t)$ means a weakly stationary family on $\mathcal P_s(t)$ with no weak reflection at order type $s$.

## 1. Statement

For $\nu$-almost every $q<r$ there are fixed data of the following form.

* A transitive $K\prec H_{r^+}$ of size $r$, containing $V_r\cup\{r\}$ as a subset and closed under sequences of length $<r$. There is a counterexample $P\in K$ at $(q,r)$.
* A transitive $T\prec H_{a^+}$ of size $a$, containing $V_a\cup\{a\}$ as a subset and closed under sequences of length $<a$. There is a counterexample $B\in T$ at $(r,a)$.
* Bijections $c:r\to K$ and $d:a\to T$, with $c(0)=P$, $d(0)=B$.
* A set $L$ belonging to **every** normal measure on $r$. For $\delta\in L$, $q<\delta<r$ is inaccessible, $V_\delta\prec V_r$, and
$$
 U_\delta=c\,''\delta\prec K,\quad U_\delta\cap V_r=V_\delta,
 \quad q,r,P\in U_\delta,\quad
 K_\delta=\operatorname{Coll}(U_\delta)\prec H_{\delta^+}.
$$
Here $K_\delta$ contains $V_\delta\cup\{\delta\}$ as a subset and is closed under sequences of length $<\delta$.

For $\beta<r$ set
$$
 D_\beta=c\,''\beta\ \cup\ V_{\beta+\omega}\ \cup\ \{q,r,P\}.
$$
These are subsets of $K$. Call $g:V_r\to V_a$ admissible if it is elementary, has critical point $q$, sends $q$ to $r$, and satisfies the following requirement.

**With $g$ fixed**, for every $\gamma<r$ there exists a partial elementary map
$$
 F:D_\gamma\longrightarrow H_{a^+}
$$
relative to $K$, with $F(r)=a$ and $F(v)=g(v)$ for $v\in D_\gamma\cap V_r$. Partial elementarity compares the truth of every formula on finite tuples in the full structures $K,H_{a^+}$. In particular $F(P)$ is an actual counterexample. Its value may vary with $\gamma$.

The extra conclusion about these same data is as follows.

**With $B$ fixed**, for every $\beta<r$ there is an admissible $g$ for which the assignment
$$
                F^0_g(c(\xi))=d(g(\xi))\qquad(\xi<r)             \tag{1}
$$
restricted to $D_\beta$ is a partial elementary map as above, taking $r$ to $a$ and agreeing with $g$ on $D_\beta\cap V_r$. Thus $F^0_g(P)=B$. For each $\rho<r$ one can fix $g|V_\rho$ in advance of **all** choices of $\beta$ here, with the prefix allowed to depend on $\rho$.

In particular, for each $\beta$ and this single $g$, **every** $\delta\in L\cap(\beta+1)$ admits a lift hitting the very same $B$. These lifts have nested ranges $d\,''(g\,''\delta)$ and use the same preimages of the marked objects via the collapses. For arbitrary lengths beyond $\beta$, this $g$ still has the first kind of witnesses, with possibly changing counterexample.

## 2. Proof

The [regular-rank construction](regular.md) supplies the fixed-map part at the upper pair $(a,b)$ with the specific map $h$. The higher truth comparison implies $W(a,b)$ fails, since every individual test, family and candidate reflecting point is computed correctly in the two higher ranks. By [L] §2 with the strengthened requirements in [regular](regular.md), $h$ has partial lifts at lengths large in every normal measure on $a$, with full elementary, short-sequence-closed collapses. Apply the normal ultrapower argument there to $h$. In the ultrapower at index $a$ take a preimage of a counterexample under the resulting lift. This gives
$$
 K^*\prec H_{a^+},\qquad P^*\in K^*,\qquad c^*:a\to K^*
$$
as in the source part of the statement with $r,a$ in place of $q,r$. In particular $P^*$ is a true counterexample at $(r,a)$, $c^*(0)=P^*$, and $h$ admits the indicated realizations for every bounded domain from $K^*$. For the domain version use a sufficiently long stage of the chain containing the desired domain as a subset. All of $K^*,P^*,c^*$ have hereditary size at most $a$ and belong to $V_\sigma$.

Here is the needed use of higher truth. Form the relation $R$ on codes
$$
                     (q',K',P',c',s)
$$
of rank below $a$. It says that the data on the source side of §1 have the required model, counterexample and enumeration properties at $(q',r)$ and that **some full admissible map** for those data at $(q',r,a)$ extends the partial map $s$. Admissibility uses only the fixed-map requirement, with no mention of $T,d$ or (1). This relation belongs to $B_a$ by definable closure. The definition uses set satisfaction and the parameters $r,a$. All the tests are computed correctly in $V_{s(a)}$. In particular one may quantify over all required partial realizations there.

The relation $H(R)$ is given by exactly this definition with $a,b$ replacing $r,a$. For every $\eta<a$ it contains
$$
                   (r,K^*,P^*,c^*,h|V_\eta),                     \tag{2}
$$
as witnessed by $h$ itself. The tuple has rank below $\sigma$. For any old predicate $R\subseteq V_a$, $H(R)$ agrees with $i(R)$ on $V_\sigma$, by first restricting it to $V_\alpha$ and then using $\sup_{\alpha<a}h(\alpha)=\sigma$. Thus (2) belongs to $i(R)$.

Work now in $M$. The same $K^*,P^*,c^*$ have all the source properties there by rank agreement. Use as **target** data in $M$
$$
                  T^*=i(K^*),\quad B^*=i(P^*),\quad d^*=i(c^*).
$$
These have the required properties by elementarity of $i$ on the ambient universe. In particular $T^*\prec H_{\sigma^+}^M$. This is where full elementarity of $K^*$ in the actual $H_{a^+}$ matters.

Fix $\beta,\rho<a$. Choose $\eta<a$ so large that $\eta>\rho$ and every element of $D^*_\beta\cap V_a$ and every index under $c^*$ of an element of $D^*_\beta$ is in $V_\eta$. Here $D^*_\beta$ denotes $D_\beta$ formed with the starred source data and endpoint $a$. This uses regularity of $a$ and $|D^*_\beta|<a$. By (2), there is a full admissible map in $M$ extending $h|V_\eta$. Call it $g'$. For $u=c^*(\xi)\in D^*_\beta$ we have
$$
                 d^*(g'(\xi))=i(c^*)(i(\xi))=i(u).
$$
For $u\in D^*_\beta\cap V_a$ this equals $g'(u)$. This restricted assignment is elementary relative to $K^*$ and $H_{\sigma^+}^M$ by elementarity into $i(K^*)$ and the preceding elementary inclusion. It is a set in $M$ by its displayed definition using $g',d^*,c^*$. All these checks are absolute for the set structures in $M$. We have never required $i|K^*$ or $h$ to belong to $M$.

For each $\rho$, $h|V_\rho$ is in $M$ and works for all $\beta$. The good set of chain stages in $M$ can be computed from $K^*,c^*$ as in [regular](regular.md), by testing the collapse using each normal measure on $a$. This proves the statement in $M$ at the index $r$ for the moved pair $(a,\sigma)$. Elementarity gives the conclusion for $\nu$-almost all $q$.

Finally, for $\delta\in L\cap(\beta+1)$, the restriction of (1) to $U_\delta$ composed with its inverse collapse takes $\delta$ to $a$, agrees with $g$ on $V_\delta$ and hits $B$. This proves the last assertion. $\square$

## 3. How much of the two images already agrees?

Fix a map $g$ working at bound $\beta$ in (1). In the fixed-map condition take a realization $F$ for any $\gamma\ge\beta$ and put $B'=F(P)$. Then
$$
                        B'\cap V_{g(\beta)}=B\cap V_{g(\beta)}.
$$
Indeed $P\cap V_\beta\in V_{\beta+\omega}$ belongs to $K$. Both maps send this restriction to $g(P\cap V_\beta)$.

The same argument gives agreement on **every formula about the parameter over $H_{a^+}$ using any tuple from $V_{g(\beta)}$**. For a formula $\varphi$ with $n$ other variables form the set
$$
         S=\{u\in V_\beta^n:K\models\varphi(P,u)\}.
$$
It lies in $V_{\beta+\omega}$ and hence in $K$. Both partial realizations carry it to $g(S)$. In each target it is precisely the set of tuples from $V_{g(\beta)}^n$ satisfying the corresponding formula with the realized parameter, by partial elementarity. This works simultaneously for all formulas. The later image may still change above this rank.

## 4. The missing simultaneous choice

A single $g$ realizing (1) at unboundedly many $\beta$ would make (1) elementary on all of $K$. Even dropping (1) and merely requiring $F(P)=B$ at unboundedly many bounds for one admissible $g$ suffices. Every $\delta\in L$ would then have a lift hitting $B$, contradicting nonreflection by [L] §1. Thus under failure every $g$ has its own bound. Section 1 shows these bounds are unbounded even when a common arbitrarily long initial segment of $g$ is specified as there.

[L]: ../agreement-branches/lifts.md
