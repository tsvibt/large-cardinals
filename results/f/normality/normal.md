> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-normality/normal.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# A one-point test for normality and a comparison of compositions

These are ZFC consequences of the hypotheses in [the factorization note](../rank-and-extensions/factor.md). They do not settle the huge lower bound.

## 1. The local test

Use the notation of §§2–5 there. In particular $i(r)=a$, $i(a)=\sigma$, $J=i(I)$ consists of the bounded subsets of $\sigma$ of order type $a$, $S=i\,''a$, and $W_0$ is the $<a$-intersection-closed family on $J$ from the predicate map. Let $F$ be the set of all selectors on $I$. Recall the index function
$$
 p_f(X)=\operatorname{otp}(X\cap i(f)(X))<a\qquad (f\in F,\ X\in J).
$$
Take $K=a\cup W_0\cup F$. Say $z\in\mathcal P_a(K)$ is good if $\delta=z\cap a$ is an ordinal and
$$
 \exists X\in J\quad
 X\in\bigcap(z\cap W_0)\quad\land\quad
 (\forall f\in z\cap F)\ p_f(X)<\delta.                              \tag{1}
$$
Here an empty intersection is $J$.

**Proposition.** The following are equivalent.

1. Some $a$-complete ultrafilter $W$ on $J$ extending $W_0$ gives a normal projection $U$ in §5 of the factorization note.
2. The good sets belong to some normal fine $a$-complete ultrafilter on $\mathcal P_a(K)$.
3. The good sets belong to every such ultrafilter.
4. For one sufficiently large $\Phi$ map $v$ with critical point $a$, there is $X\in v(J)$ such that
   $$
         X\in\bigcap v\,''W_0,\qquad
         (\forall f\in F)\quad v(p_f)(X)<a.                          \tag{2}
   $$
5. For every such $v$ there is such an $X$.

Here take the domain $V_c$ of $v$ above the ranks of all the displayed data, including $f\mapsto p_f$, and with $c=v(a)>|K|$. Such maps exist by hypothesis. They have full rank targets.

**Proof.** Assuming item 1, choose $g:F\to a$ with $p_f=g(f)$ modulo $W$, using the projection criterion and completeness. For any normal fine $D$ as in item 3, almost every $z$ has ordinal intersection with $a$ and is closed under $g$ on $z\cap F$. For closure, a failure on a large set would allow a regressive choice of an offending $f\in z$, constant on a large set by normality, contrary to fineness at $g(f)$. For the ordinal intersection use the same argument with an offending $\alpha\in z\cap a$ and use completeness to put all $\beta<\alpha$ in $z$ simultaneously. For each such $z$, $a$-completeness of $W$ allows all $z\cap W_0$ tests and the fewer than $a$ prescribed fibers of $p_f$ to be met at once.

Conversely choose a witness $X_z$ for each good $z$ and use an arbitrary fixed member of $J$ elsewhere. If the good sets are $D$-large, the pushforward of $D$ by this function extends $W_0$ by fineness. For each fixed $f$ we have $p_f(X_z)\in z$ on a large set, giving a constant value by normality. This proves item 1.

For every indicated $v$, the seed $v\,''K$ is in the target, has size less than $v(a)$ there and intersects $v(a)$ in exactly $a$. The seed defines a normal fine $a$-complete $D$ by testing membership in $v(A)$ for $A\subseteq\mathcal P_a(K)$. Testing goodness at this seed gives precisely (2), since $v\,''K\cap v(W_0)=v\,''W_0$ and likewise for $F$. This proves the remaining equivalences. $\square$

The search in (2) is nonempty if the index bounds are omitted. Indeed $v(W_0)$ has the transferred intersection closure and $v\,''W_0$ is small enough in the full rank target. Moreover, writing $\rho=\sup v\,''\sigma$, every $X$ satisfying the first part of (2) obeys
$$
             X\cap\rho=v\,''S .
$$
For each $\gamma<\sigma$ apply the transported cylinder at $v(\gamma)$ and use $|S\cap\gamma|<a$, so that $v(S\cap\gamma)=v\,''(S\cap\gamma)$. Thus $X$ starts with this prescribed segment of length $a$ and has total order type $v(a)$. The outstanding demand is that all the selectors in (2) choose in this initial segment. For selectors coded in $B_a$ the appropriate fiber of $p_f$ contains a member of $W_0$, by the old decision and the cylinder at $h(\xi)+1$ for its chosen value $h(\xi)$. This settles those selectors simultaneously for every candidate. The local version (1) explains why just adjoining arbitrary $<a$ many bounds is insufficient. The bounds must fit below $z\cap a$.

## 2. Larger first images by composition

For a fixed $a$ as in the factorization note, stationarily many $r<a$ have the following property. For every $b$ with $\Phi(a,b)$ there is an almost huge embedding $j:V\to P$ with critical point $r$ and $j(r)=b$. Moreover, if $l:V\to N$ is obtained by factoring the designated $\Phi(a,b)$ graph and $\tau=l(b)$, the target $P$ can be taken to include $V_\tau$. In particular these $r$ are super almost huge.

Indeed take $r$ with unbounded second images as in §3 of that note and choose the set-derived $i:V\to M$ with $i(r)=a$ and $i(a)=\sigma>b$. Form $j=l(i)\circ l=l\circ i$, where $l(i)$ is computed from the transported extender system inside $N$, and let $P=l(M)$ denote its transitive target there. This is a composition of elementary embeddings, with critical point $r$ and first image $b$. Internally to $N$, $P$ is closed under sequences of length less than $b$ and contains $V_{l(\sigma)}^N$. Since $N$ itself has the same closure externally and contains $V_\tau$, we have the asserted closure and containment. The closure assertions about definable classes can equivalently be applied to every rank restriction.

**Obstruction.** None of these compositions has $j\,''b\in P$. Indeed even $j\,''b\in N$ would recover $l\,''b$ there by taking its preimage under the set function $l(i|b)$. That would give a sequence of length $b$ cofinal in $\tau$, which is inaccessible in $N$. Also $j(b)>\tau$ here, so agreement up to $\tau$ is short of agreement up to the second image.

## 3. Varying strength while keeping the first image fixed

Write $Q(t)$ for the assertion that $P_*(t,c)$ holds for unboundedly many $c$. The assertion $P_*(t,c)$ is local given witnesses for the two heights $s(t),s(c)$. In particular an instance in an inaccessible rank is genuine, and every genuine instance holds in all sufficiently high inaccessible ranks. The tests of minimality, elementarity, definable closure and the family size bounds all take place on the specified sets and lower ranks, using set satisfaction.

Fix $b$ with unboundedly many $d$ satisfying $\Phi(b,d)\land P_*(b,d)$. For each such $d$, every covering $h:V_b\to V_d$ with $h(a)=b$ at its critical point $a$ gives $Q(a)$ in the universe. Indeed the graph for $\Phi(b,d)$ gives
$$
                       V_b\prec V_d\prec V_E
$$
for arbitrarily high extendible $E$. Its critical restriction gives the first inclusion, and transferring each instance of that inclusion gives the second. For every $\gamma<d$, sufficiently high such $V_E$ see a witness to $\exists c>\gamma\ P_*(b,c)$ by $Q(b)$. Thus $V_d\models Q(b)$. Transfer by $h$ to obtain $V_b\models Q(a)$, then by the inclusions to obtain $V_E\models Q(a)$ unboundedly often. The locality just proved gives the assertion in the universe. This argument drops the $\Phi$ conjunct when passing to $a$.

Now stationarily many $a<b$ admit both $Q(a)$ and embeddings $l:V\to N$ as in §2 with $l(a)=b$ fixed and $l(b)=\tau$ arbitrarily high. Use the club test of the factorization note §3 on the covering maps at $b$. For each such $a$, stationarily many $r<a$ similarly have an $i:V\to M$ with $i(r)=a$ and $i(a)>b$. This uses only $Q(a)$. We may even require $i(z)=b$ for some $z<a$, by including $b$ in the coverage test. Keep this $i$ fixed as $l$ varies. Then
$$
 j(r)=b,\qquad j(z)=\tau,\qquad V_\tau\subseteq P,\qquad {}^{<b}P\subseteq P,
$$
for $j=l\circ i:V\to P$ and arbitrarily high $\tau$. The missing seed argument in §2 still applies.
