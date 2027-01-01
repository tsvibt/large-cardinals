> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-bounded-reflection/rank.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# Why rank agreement alone does not bound an external trace

Work under the open-rank hypotheses of [reflection §§3–4](../selector-lists/reflection.md). There is an obstruction for the version with a free auxiliary set of parameters. The obstruction uses the same kind of rank agreement and external measure trace, but the parameter set is **not** the pointwise image used in that note. Section 3 gives a restriction on the genuine image parameters that rules out a direct identification. This does not refute the desired reflection for $i(B)$.

## 1. Choosing the least cofinal target

Fix $r<a$ from one of the factorizations there. Take the least $\sigma$ for which there is a cofinal elementary
$$
             h:V_a\longrightarrow V_\sigma,
             \qquad\operatorname{crit}(h)=r,\quad h(r)=a .
$$
Cofinality here means $\sup h\,''a=\sigma$. Such a target exists by restricting the original factor to $V_a$. In particular $\operatorname{cf}^V(\sigma)=a$ and $V_\sigma$ satisfies ZFC.

The same extender construction as in the factorization note applies directly to $h$. Its seeds below $h(\alpha)$ for $\alpha<a$ generate $i:V\to M$ with
$$
       i|V_a=h,\qquad i(a)=\sigma,\qquad V_\sigma\subseteq M,
       \qquad {}^{<a}M\subseteq M .
$$
Indeed every countable sequence of seeds has bounded rank below $\sigma$, as does every sequence of length $<a$. Thus the product test for well-foundedness and the closure proof still work. Evaluation of representatives taking values in $V_a$ identifies the open target rank exactly as before. In $M$ the ordinal $\sigma$ is inaccessible.

Choose a bijection $w:a\to V_a$ and set $v=i(w):\sigma\to V_\sigma$. In particular $v(h(\alpha))=h(w(\alpha))$ for $\alpha<a$. Both $w$ and $v$ belong to $M$.

## 2. An internal family with an external club trace

Use a tagged copy of $a$ disjoint from $\sigma$ as auxiliary parameters, and write $(u,t)$ for a subset of $\sigma\sqcup a$ with ordinal part $u$ and parameter part $t$. In $M$ define $T\subseteq\mathcal P_a(\sigma\sqcup a)$ by the following requirements.

* $t$ is an ordinal $\delta$ with $r<\delta<a$, $w\,''\delta=V_\delta$, and $u$ has order type $\delta$.
* With $e_u:\delta\to u$ increasing, the map $w(\alpha)\mapsto v(e_u(\alpha))$ for $\alpha<\delta$ is elementary from $V_\delta$ into $V_\sigma$. Its ordinal action is $e_u$, fixing all ordinals below $r$ and sending $r$ to $a$.

All tests on individual small pairs are absolute by rank agreement and satisfaction for the two fixed set structures.

Let $S=h\,''a$. The external trace on $S\sqcup a$ contains
$$
                         (h\,''\delta,\delta)
$$
for club many $\delta<a$. Indeed use $V_\delta\prec V_a$ and $w\,''\delta=V_\delta$. The first holds on a club by reflection in the inaccessible rank and the second by closing under rank bounds for $w$ and $w^{-1}$. For such $\delta$ the displayed map is $h|V_\delta$. Thus the trace contains a club of initial pairs and is large for the normal fine measure transported from any normal measure on $a$. In particular it passes every ambient finite-argument closure test, even with outputs in either sort.

**No bounded trace.** Suppose $x\subseteq\sigma$ is bounded of order type $a$, with increasing enumeration $e_x:a\to x$. If its trace on $x\sqcup a$ passes all tests with outputs in $x$, for each $\eta<a$ test the function which sends the empty argument to $e_x(\eta)$ and a singleton tagged $\alpha$ to $e_x(\alpha)$, with an arbitrary default otherwise. A closed $(u,\delta)\in T$ has $e_x\,''\delta\subseteq u\subseteq x$. Since $u$ has order type $\delta$, it equals this initial segment. Consequently $\eta<\delta$.

The maps in the definition of $T$ now agree for unboundedly many such $\delta$, as they all use the same $e_x$ on the relevant initial segments. Their union $k:V_a\to V_\sigma$ is elementary. Indeed the maps into the common target show that the nested source ranks are elementary in one another, and their union is $V_a$. Its critical point is $r$, it sends $r$ to $a$, and its ordinal action is $e_x$.

Put $\gamma=\sup x<\sigma$. Then $V_\gamma\prec V_\sigma$. For a fixed existential formula and each $\alpha<a$, Collection in $V_a$ gives a rank bound $\beta<a$ on witnesses for all true instances with parameters in $V_\alpha$. Transfer this assertion by $k$. Every tuple of parameters from $V_\gamma$ lies in some $V_{k(\alpha)}$, and now has witnesses below $k(\beta)<\gamma$ whenever needed. This is the Tarski–Vaught test. Since the range of $k$ lies in $V_\gamma$, this contradicts the minimality of $\sigma$.

## 3. A restriction on genuine image parameters

For any set $P$ and any $c:i(P)\to a$ in the factor model $M$,
$$
                        \sup c\,''(i\,''P)<a .
$$
Indeed represent $c=i(F)(u)$ at a single seed $u\in V_{i(\alpha)}$, $\alpha<a$. Modify $F$ off a measure-one set so that each $F(z)$ is a function $P\to r$. For $p\in P$, the value $c(i(p))$ is represented at this same seed by $z\mapsto F(z)(p)$. There are at most $r^{|V_\alpha|}<a$ such functions by inaccessibility. Regularity gives boundedness. The proof works also for a map in $M$ on finite tuples from $i(P)$ since those pointwise-image tuples lie in the pointwise image of the corresponding source product.

Consequently one cannot label the actual pointwise image parameters by an unbounded set of indices below $a$ using a function in $M$. In particular the independent tagged copy used in §2 cannot be obtained this way. An internal label function would be needed to use the initial-segment requirement of that example directly in defining $T$. This caveat is separate from the additional requirement in the application that $T$ itself come from a source predicate $B$ belonging to all the indicated measures.

## 4. A bounded point meeting all old selector tests would already give hugeness

This part applies to the **original** factor $i$ without minimizing $\sigma$. Let $I=\{q\subseteq a:\operatorname{otp}(q)=r\}$, let $S=i\,''a$, and let $X$ be the fixed old model containing $V_a$ and $a$ from [lifting](../normality/lifting.md). The following uses only a list of $a$ selectors in $X$.

For each $\beta<a$ take every selector on $I\cap\mathcal P(\beta)$ and extend it to $I$ by the minimum elsewhere. Each such bounded restriction belongs to $V_a$. Its completion belongs to $X$ by definability, and the total list $L$ of completions has size at most $a$ in the ambient universe. The list itself need not belong to $X$. By the definable closure of the old predicate family the graphs of these completions also have codes there.

For each bounded $x\in i(I)$ there is $\beta<a$ with $x\subseteq i(\beta)$, by cofinality of $S$. It follows immediately that
$$
               \{i(f)(x): f\text{ any selector on }I\}
                      =\{i(g)(x):g\in L\}.                         \tag{1}
$$
Indeed replace $f$ by the completion of its restriction at this $\beta$. Even the indices in $x$ of all these selected points together are bounded below $a$ by §3, applied in $M$ to the function $t\mapsto\operatorname{otp}(x\cap t(x))$ on the image of the selector set.

**Proposition.** Suppose $x\in i(I)$ contains $i\,''(r+1)$ and $i(g)(x)\in S$ for every $g\in L$. Then $r$ is huge with a target strictly below $a$.

**Proof.** Form the $r$-complete ultrafilter $U_x=\{A\subseteq I:x\in i(A)\}$. It need not be fine on $a$. But (1) gives selector normality. For every $f$ its image at $x$ equals $i(\xi)$ for some $\xi<a$, so the fiber at $\xi$ belongs to $U_x$. Its supported ordinals are
$$
                A_x=\{\xi<a:i(\xi)\in x\}.
$$
This set is bounded in $a$ and its order type $\lambda$ exceeds $r$ by the prefix assumption. Almost every $q$ under $U_x$ is contained in $A_x$, since otherwise selecting a point of $q\setminus A_x$ on a large set contradicts selector normality. Transfer the measure by the increasing bijection $A_x\to\lambda$. The result is a fine normal $r$-complete measure on the subsets of $\lambda$ of order type $r$. Explicitly, in the ultrapower by $U_x$ the identity seed is exactly $j\,''A_x$ by selector normality and the definition of support. Thus $j(r)=\lambda>r$, whence the critical point is $r$ by completeness. The image of the bijection recovers $j\,''\lambda$ from this seed, giving the usual $\lambda$-closure by evaluation of representatives. $\square$

In particular, in the absence of huge cardinals, **every bounded candidate with this short prefix already fails at least one old selector test**. This is consistent with the fixed old measure handling all old selectors separately. The witnessing selector can vary with $x$. The local positive-set test in [reflection §4](../selector-lists/reflection.md) asks only for the selectors whose indices occur in the particular small challenge. Replacing that demand by all old selectors at a single point would suffice to finish the lower bound outright.

There is a sharper distinction if one asks for the **prescribed old values**. For $\beta<a$ let $g_\beta$ choose the second element on $q\subseteq\beta$ and the first elsewhere. The old lifted map $j$ gives $j(g_\beta)(S)=\min S$ since $S$ is not contained in $h(\beta)$. No bounded $x$ containing $0$ realizes all these values. Choose $\beta$ with $x\subseteq i(\beta)$, so $i(g_\beta)(x)$ is the second element of $x$, strictly above $0=\min S$. The proposition only asks that each value lie somewhere in $S$.
