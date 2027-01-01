> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-common-parameter/regular.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# Coherent domains and agreement on full regular ranks

Work in ZFC under the covering and supercompactness hypotheses of [partial lifts §2][L]. We keep one map on the open rank. Its partial lifts have elementary domains with a common direct limit. Compatibility of their images at the limit remains open.

## 1. Statement and notation

Use inaccessible $r<a<b$, the fixed covering $H:B_a\to B_b$ with $h=H|V_a$, $\operatorname{crit}(h)=r$ and $h(r)=a$, and the seed measure $U_0$ on old subsets of $I=\{x\subseteq a:\operatorname{otp}(x)=r\}$. Assume $a$ supercompact. In particular $r$ is supercompact up to $a$ by [the trace lemma][R]. Call parameters in $B_a$ old. Normal measures on a cardinal are taken to be nonprincipal and complete up to that cardinal.

Write $\mathcal P_p(t)=\{y\subseteq t:|y|<p\}$. A family there is weakly stationary if for each function $d:[t]^{<\omega}\to t$ some member is closed under $d$. A **counterexample** at $(p,t)$ is such a family failing to be weakly stationary on every $x\subseteq t$ of order type $p$ after restriction to subsets of $x$. Its existence is $\neg W(p,t)$. At inaccessible $p<t$, $H_{t^+}$ decides this correctly. Each individual family, test, point and witness has hereditary size at most $t$. One can quantify over them individually.

**Theorem.** Fix an old $p\in B_a$. One can take
$$
          g:V_r\longrightarrow V_a\text{ elementary},\qquad
          q=\operatorname{crit}(g),\qquad g(q)=r
$$
with $q$ above any prescribed bound below $r$ and $g\,''r$ in any prescribed member of $U_0$. There are a transitive $K_*\prec H_{r^+}$ of size $r$ containing $V_r\cup\{r\}$ as a subset and closed under sequences of length below $r$, a bijection $c:r\to K_*$, and a set $L$ belonging to **every normal measure on $r$** with the following properties.

* For each $\delta\in L$, $\delta>q$ is inaccessible, $V_\delta\prec V_r$, and the inverse collapse $u_\delta:K_\delta\to K_*$ of $c\,''\delta$ is elementary. It fixes $V_\delta$ pointwise and sends $\delta$ to $r$. Its domain $K_\delta\prec H_{\delta^+}$ is transitive of size $\delta$, contains $V_\delta\cup\{\delta\}$ as a subset and is closed under sequences shorter than $\delta$.
* There are elementary $k_\delta:K_\delta\to H_{a^+}$ extending $g|V_\delta$ with $k_\delta(\delta)=a$ and $k_\delta(p_\delta)=p$, where $u_\delta(p_\delta)=p_*$ for one $p_*\in K_*$. Every bounded part of the elementary diagram of $K_*$ has a simultaneous realization in $H_{a^+}$ with the indicated action on the open rank and the named elements. Section 3 states this precisely.
* For $\delta<\gamma$ in $L$ there are elementary maps
$$
         e_{\delta\gamma}:g(K_\delta)\longrightarrow H_{a^+}
$$
fixing $V_{g(\delta)}$ pointwise and sending $g(\delta)$ to $a$. For each fixed $\gamma$ they commute along the transition maps of §4. The transitive domain $g(K_\delta)$ is elementary in $H_{g(\delta)^+}$, and $g(\delta)$ is inaccessible in $V$.

If $W(r,a)$ fails, there are counterexamples $C\in K_*$ at $(q,r)$ and $B_\gamma\in\operatorname{ran}(k_\gamma)$ at $(r,a)$ such that for **every** $\delta<\gamma$ in $L$,
$$
    (V_{g(\delta)},g(C\cap V_\delta))\prec (V_a,B_\gamma).
$$
Thus the witnesses agree on entire regular ranks, including parameters outside the range of $g$. The limiting predicate reflects, as described in §5.

## 2. Strengthening the individual lifts

Let $L^+(g,p)$ be the set of lengths in [partial lifts §1][L] where in addition $K_\delta\prec H_{\delta^+}$ and $K_\delta$ is closed under sequences shorter than $\delta$. One can require $L^+(g,p)$ to belong to every normal measure on $r$ in [partial lifts §2][L]. Here is the argument.

Take a bijection $w:a\to V_a$ coded in $B_a$. For $z\in\mathcal P_r(a)$ of inaccessible order type $\delta$ require a $Z\prec H_{a^+}$ of size $\delta$ containing $r,a,w,p$ as elements, with $Z\cap a=z$, whose transitive collapse is elementary in $H_{\delta^+}$ and closed under sequences shorter than $\delta$. The resulting family $B$ is old by definable closure. It belongs to every normal fine $r$-complete measure on $\mathcal P_r(a)$. For the ultrapower $v:V\to P$ by one such measure choose a transitive $T\prec H_{a^+}$ of size $a$ containing $a\cup\{a,r,w,p\}$ as a subset and closed under sequences shorter than $a$. Use $a^{<a}=a$ and closure under Skolem functions. Transitivity follows by taking surjections in $T$ from $a$ onto its nonempty elements. In $P$ use $Z=v\,''T$ at the seed $v\,''a$. Its collapse is $T$, and $H_{a^+}^P=H_{a^+}$ by closure of $P$ under $a$-sequences and coding by relations on $a$. Thus the collapse has both strengthened properties in $P$.

By [the trace lemma][R] for the open factor $i$ of $h$, $h\,''\delta\in i(B)$ for almost every $\delta<a$ in every normal measure on $a$. Membership there agrees with membership in $H(B)$ by restricting $B$ first to $V_\beta$ for $\delta<\beta<a$ sufficiently large. Both maps agree on the restriction and the point has rank below $h(\beta)$. Higher truth gives the same definition of $H(B)$ at $a,b,H(w),H(p)$. On the club where $w\,''\delta=V_\delta$ and $V_\delta\prec V_a$, the witnessing $Z$ has
$$
             Z\cap V_b=H(w)\,''(h\,''\delta)=h\,''V_\delta .
$$
Hence its inverse collapse extends $h|V_\delta$ and takes $\delta$ to $b$. The assertion about the existence of $g$ with the strengthened lengths and specified ordinal range is definable over the designated higher rank. At the upper seed $h\,''a$ it holds by this calculation with $h$ itself. Therefore the set of possible ranges $g\,''r$ is in $U_0$. Intersect it with the specified old large set and with the cone at any desired ordinal $\xi<r$. Since $(g\,''r)\cap r=q$, this forces $q>\xi$. The same construction hits a fixed list of fewer than $r$ old parameters jointly by coding the list as one old parameter and taking $q$ above its length.

## 3. One domain controlling all bounded diagrams

Fix such a $g$, choose any normal measure $D$ on $r$, and let $m:V\to M$ be the ultrapower. At index $r$ of $m(L^+(g,p))$, we have in $M$ an elementary
$$
 k_*:K_*\longrightarrow m(H_{a^+}),\qquad
 k_*(r)=m(a),\qquad k_*(p_*)=m(p),\qquad
 k_*|V_r=m\circ g .
$$
Here $p_*$ is the preimage of $m(p)$. In particular $k_*(q)=m(r)$. The target is generally different from $H_{a^+}$. By $r$-sequence closure, $H_{r^+}^M=H_{r^+}$ and the hypotheses on $K_*$ in §1 are true externally.

**Bounded diagrams.** For any $A\subseteq K_*$ of size $<r$ and any $\eta<r$ there is a partial elementary map from $K_*$ to $H_{a^+}$ on
$$
               A\cup V_\eta\cup\{r,p_*\}
$$
agreeing with $g$ on its intersection with $V_r$, sending $r$ to $a$ and $p_*$ to $p$. In fact if $k_*(t)=m(y_t)$ on any additional specified set of $<r$ elements of $K_*$, we may include them and prescribe these $y_t$ as well. To see this, enumerate the domain by fewer than $r$ labels. Its complete first-order diagram on those labels belongs to $V_r$, hence is fixed by $m$. For designated outputs record the label and desired target value. The moved conditions have precisely the corresponding $m$-images as values because the labels and index lengths are fixed. In $M$ the values of $k_*$ on the original labeled list realize that diagram and those conditions. The list belongs to $M$ by closure. Elementarity of $m$ proves the assertion.

Choose any bijection $c:r\to K_*$. Name $p_*,r$ and any fixed finite tuple in $K_*$. In the failure case include the preimage $C$ of a counterexample in the range of $k_*$, which exists by elementarity. Since $K_*\prec H_{r^+}$, $C$ is an actual counterexample at $(q,r)$.

For a club of $\delta<r$, $c\,''\delta\prec K_*$ contains the named tuple, $(c\,''\delta)\cap V_r=V_\delta$, and $V_\delta\prec V_r$. Close under Skolem functions and bounds on the indices of the elements of each $V_\xi$ and the ranks of enumerated members of $V_r$. Write $u_\delta:K_\delta\to K_*$ for the inverse collapse of this submodel. Restrict to inaccessibles $\delta>q$ on the club for which $K_\delta\prec H_{\delta^+}$ and $K_\delta$ is closed under sequences shorter than $\delta$. This gives the promised $L$.

Indeed take **any** normal measure on $r$ with ultrapower $n:V\to N$. At index $r$ of the moved enumeration the submodel is $n(c)\,''r=n\,''K_*$ and its collapse is $K_*$. It has the required properties in $N$ by $H_{r^+}^N=H_{r^+}$ and closure, and $N$ sees $r$ inaccessible. This proves $L$ belongs to that measure. No identification of the normal measures internal to $M$ is necessary.

Apply bounded diagrams to $c\,''\delta$ and compose with $u_\delta$. This gives $k_\delta$ as in §1 for every $\delta\in L$. In the failure case put $C_\delta=u_\delta^{-1}(C)=C\cap V_\delta$ and $B_\delta=k_\delta(C_\delta)$. The equality follows because $C\subseteq V_r$ and $u_\delta$ fixes all of $V_\delta$. The counterexample assertions hold by elementarity. One may discard any bounded initial segment of $L$ to accommodate further fixed lists of fewer than $r$ named elements.

## 4. The regular segments

For $\delta<\gamma$ in $L$ write $d_{\delta\gamma}=u_\gamma^{-1}u_\delta$. This is an elementary map $K_\delta\to K_\gamma$ fixing $V_\delta$ pointwise and taking $\delta$ to $\gamma$. Its graph belongs to $K_\gamma$. Indeed $K_\delta\in V_\gamma$ by size and transitivity, every graph pair belongs to $K_\gamma$, and closure under sequences shorter than $\gamma$ collects the graph.

Now put
$$
                         e_{\delta\gamma}=k_\gamma(d_{\delta\gamma}).
$$
It is elementary from $g(K_\delta)$ into $H_{a^+}$. For each formula the assertion that $d_{\delta\gamma}$ preserves it from $K_\delta$ into the surrounding universe holds in $K_\gamma$ and transfers by $k_\gamma$. The assertion that it fixes every member of $V_\delta$ transfers as well, so $e_{\delta\gamma}$ fixes all of $V_{g(\delta)}$. It sends $g(\delta)$ to $a$. By elementarity of $g$ on full ranks, $g(K_\delta)\prec H_{g(\delta)^+}$ and $g(\delta)$ is inaccessible. If $\delta<\epsilon<\gamma$ belong to $L$, then $d_{\delta\epsilon}\in V_\gamma$, hence
$$
           e_{\epsilon\gamma}\circ g(d_{\delta\epsilon})=e_{\delta\gamma}.
$$
These are the simultaneous maps for each bounded part of the system.

In the failure case $e_{\delta\gamma}(g(C_\delta))=B_\gamma$. Its action on $V_{g(\delta)}$ therefore gives
$$
                 (V_{g(\delta)},g(C_\delta))\prec(V_a,B_\gamma)
$$
by transferring satisfaction for set structures. In particular the predicates agree on that entire lower rank.

## 5. The singular limit

Write $\lambda=\sup g\,''r$ and $B^\dagger=\bigcup_{\delta\in L} g(C_\delta)$ under failure. The regular segments in §4 form an elementary chain, by comparing any two with the same later stage. Hence their union $(V_\lambda,B^\dagger)$ is an elementary extension of every one of them. At a limit point $\eta\in L$ of $L$, put $\lambda_\eta=\sup g\,''\eta$. Then
$$
 (V_{\lambda_\eta},B^\dagger\cap V_{\lambda_\eta})\prec(V_a,B_\eta),
 \qquad
 (V_{\lambda_\eta},B^\dagger\cap V_{\lambda_\eta})\prec(V_\lambda,B^\dagger).
$$
This agreement concerns sets of rank below $\lambda_\eta$. Since $\operatorname{cf}(\lambda_\eta)=\eta<r$, it need not by itself cover unbounded subsets of $\lambda_\eta$ of size below $r$.

The limit $B^\dagger\subseteq\mathcal P_r(\lambda)$ reflects on $x=g\,''r$. Pull back any test to $r$, take a closed $y\in C$, and use $g(y)=g\,''y$ since $|y|<q$. Every such $y$ lies in some $C_\delta$. No bounded subset of $\lambda$ of order type $r$ can reflect $B^\dagger$, since it would reflect some $B_\gamma$ by §4. Thus the limiting predicate cannot agree with any single counterexample at $(r,a)$ all the way to $\lambda$.

The direct limit of the systems $g(K_\delta),g(d_{\delta\gamma})$ can also be identified. Use the [open factor][F] $i_g:V\to M_g$ of $g$, so $i_g|V_r=g$, $i_g(r)=\lambda$ and $V_\lambda\subset M_g$. The maps $i_g(u_\delta)$ are a commuting family into $i_g(K_*)$. Their ranges cover it. Every element has the form $i_g(f)(z)$ with $f:V_\alpha\to K_*$ for some $\alpha<r$ and $z\in V_{g(\alpha)}$, allowing modification on unused inputs. Closure puts $f$ in $K_*$. Choose $\delta>\alpha$ with $f\in c\,''\delta$. Its preimage function under $u_\delta$ has domain $V_\alpha$ and values in $K_\delta$. Evaluation after applying $g$ gives the required preimage under $i_g(u_\delta)$. This identifies the limit as claimed.

If the bounded families $e_{\delta\gamma}$ could be replaced by a single commuting family to $H_{a^+}$ with the same fixed ranks and top images, all $g(C_\delta)$ would go to one counterexample, necessarily extending $B^\dagger$. This is impossible under failure. Bounded commutation alone has not supplied such a family.

## 6. A fixed map need not combine countably many old parameters

Here is a limitation involving just the old parameters, without assuming failure of $W$. For a fixed $g$ write $\lambda_g=\sup g\,''r$. Even for the weaker lifts of [L], if $p\subseteq V_a$ and $L(g,p)$ is unbounded, then
$$
               (V_{\lambda_g},p\cap V_{\lambda_g})\prec(V_a,p).
$$
Indeed at a good $\delta$ the map $g|V_\delta$ is elementary from $(V_\delta,k_\delta^{-1}(p))$ into $(V_a,p)$. For each formula and $\alpha<\delta$, all true existential instances with parameters in $V_\alpha$ have witnesses in some common $V_\beta$, $\beta<\delta$, by inaccessibility of $\delta$. Transfer this bound to obtain witnesses below $g(\beta)$ for all parameters in $V_{g(\alpha)}$. This proves elementarity at $\sup g\,''\delta$ by the witness test, and then at $\lambda_g$ by union.

Use $p_0=\varnothing$. Given $p_0,\dots,p_n$, form a tagged code $t_n$ of their finite list. Let $p_{n+1}$ be the set of graphs of maps $g$ of the specified open type with $L^+(g,t_n)$ in every normal measure on $r$. Each graph belongs to $V_a$ because $r<a$ and $a$ is regular. Definable closure gives $p_{n+1}\in B_a$. The tagged code $p_\omega$ of the countable list of the $p_n$ also belongs to $B_a$ by short sequence closure.

By §2 some $g$ works for $p_\omega$, hence belongs to $p_{n+1}$ for every $n$. Minimize $\lambda_g$ among maps belonging to every $p_{n+1}$. For this minimizer there are joint lifts hitting each prescribed finite part at lengths in every normal measure. Yet $L(g,p_\omega)$ is bounded. Otherwise the elementarity just proved would give in $V_{\lambda_g}$ a graph $g'$ satisfying
$$
               \forall n<\omega\quad (n+1,g')\in p_\omega
$$
by reflecting the existence of such a graph. Finite tagging is absolute at these limit ranks, so $g'$ belongs to all $p_{n+1}$, and $\lambda_{g'}<\lambda_g$, a contradiction.

In fact each bounded restriction $p_\omega\cap V_{g(\xi)}$, $\xi<r$, is in $g\,''V_r$. For each $n$ take a lift at length greater than $\xi$ hitting $p_n$. This puts $p_n\cap V_{g(\xi)}$ in $g\,''V_r$. Assemble the countably many preimages in $V_r$ and use that $g$ fixes $\omega$ pointwise. Reassemble the tagged relation and restrict its rank, using ordinary paired tags whose constituents have no greater rank. Thus even hitting each of these restrictions on a tail of the available lengths does not give an unbounded set of hits of the whole parameter for this fixed $g$. This leaves open choosing $g$ in response to the parameter, as permitted in §2.

[L]: ../agreement-branches/lifts.md
[R]: ../selector-lists/reflection.md
[F]: ../bounded-reflection/rank.md
