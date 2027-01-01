> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-common-parameter/coherent.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# One arbitrary parameter at all bounded groups of lengths

Use [partial lifts][L], including its notation $L(g,p)$ for the set of good lengths. We can fix **any** $p\in H_{a^+}$, including a counterexample under failure of $W(r,a)$. The conclusion here allows the open map to vary when the bound on the lengths increases. It retains one set of lengths large for every normal measure, even when requiring the rank heights at these lengths to meet arbitrary clubs.

## 1. The statement

Use the fixed $j:X\to Y$, $h=j|V_a$, $r=\operatorname{crit}(h)$, $h(r)=a$, $j(a)=b$ of [fixed §1][F], with $a$ supercompact and the open factor
$$
   i:V\to M,\quad i|V_a=h,\quad i(a)=\sigma=\sup h\,''a,
                 \quad V_\sigma\subseteq M.
$$
Write $\nu=\{A\subseteq r:r\in i(A)\}$. Let $G\in X$ be any set of elementary maps $g:V_r\to V_a$ satisfying $g(\operatorname{crit}(g))=r$, with $h\in j(G)$. Each such graph is in $V_a$ by inaccessibility. One may require $g\,''r$ to belong to any fixed old seed-large set. One may also impose the old parameter conclusions of [partial lifts §2][L] for a fixed old tuple, since there $h$ itself satisfies the transferred condition and the set of good graphs is an old predicate by higher truth.

**Theorem.** Fix $p\in H_{a^+}$. For $\nu$-almost every $q<r$ there is a set $J\subseteq(q,r)$ in **every** normal measure on $r$ with the following properties. Define the level $T_\gamma$ for $\gamma<r$ by
$$
   T_\gamma=\{g|V_\gamma:g\in G,\ \operatorname{crit}(g)=q,
           \ J\cap(\gamma+1)\subseteq L(g,p)\}.
$$
These levels are nonempty, with coherent $a$-complete ultrafilters $W_\gamma$ under restriction. For $\delta\in J$, let
$$
                    \lambda_\delta(s)=\sup s\,''\delta
                       \qquad(s\in T_\gamma,\ \delta\le\gamma).
$$
Here we evaluate $s$ on ordinals. Then the following hold.

* For every club $C\subseteq a$, the set where $\lambda_\delta(s)\in C$ belongs to $W_\gamma$.
* For every $\alpha<\delta$ and every $f:T_\alpha\to a$, the set where $f(s|V_\alpha)<\lambda_\delta(s)$ belongs to $W_\gamma$.

In particular, given any $\eta<r$, **one full $g\in G$** hits $p$ by correct lifts at every length in $J\cap(\eta+1)$, with all the listed bounds and club requirements imposed simultaneously for any prescribed family of fewer than $a$ tests. Indeed take a node in the intersection at level $\eta$ and a full map witnessing membership. The quantifiers do not give a single full map for every $\eta$.

For any prescribed $\rho<r$ one may instead require $W_\rho$ principal, using levels $J$ above $\rho$. This permits a fixed first segment for all the bounded requests in that system.

## 2. The external family of prefixes

In the source take any bijection $w:a\to V_a$. Define $B_p\subseteq\mathcal P_r(a)$ by the test of [partial lifts §2][L]. For $z\in B_p$, writing $\delta=\operatorname{otp}(z)$, require $\delta$ inaccessible and some $Z\prec H_{a^+}$ of size $\delta$ containing $r,a,w,p$ as elements, satisfying $Z\cap a=z$ and
$$
                     \operatorname{Coll}(Z)\prec_{\Sigma_1}H_{\delta^+}.
$$
This family belongs to every normal fine $r$-complete measure there. For the seed proof, take a transitive elementary submodel $T$ of $H_{a^+}$ of size $a$ including the parameters and all ordinals below $a$. At the seed $u\,''a$ in such an ultrapower use $u\,''T$, whose collapse is $T\prec_{\Sigma_1}V$ and hence correct in the ultrapower. Neither $p$ nor $B_p$ needs to be old. We use only $i(B_p)$.

By the [trace lemma][R], the following set $J_0$ belongs to every normal measure on $a$.
$$
  J_0=\{\delta\in(r,a): h\,''\delta\in i(B_p),\quad
             w\,''\delta=V_\delta,\quad V_\delta\prec V_a\}.
$$
The last two tests hold on a club by closure under enumeration and rank bounds and by the elementary submodel criterion. The set $J_0$ belongs to $M$ by rank, as do all normal measures on $a$, and normality is computed correctly there.

For every $\gamma<a$, $s_\gamma=h|V_\gamma$ belongs to $V_\sigma$. It extends to a full map in $i(G)$ of critical point $r$ **inside $M$**. Indeed take in $X$ the old relation
$$
  R=\{(q',s):\exists g\in G\ [\operatorname{crit}(g)=q'
                      \land \exists\beta<r\ s=g|V_\beta]\}.
$$
Then $(r,s_\gamma)\in j(R)$ by $h\in j(G)$. Also $j(R)\cap V_\sigma=i(R)\cap V_\sigma$, by restricting $R$ first to ranks below $a$, on which $i$ and $j$ agree, and using cofinality of the image heights. This proves the extension claim.

For $\delta\in J_0$ the witnessing submodel $Z$ in $M$ at $h\,''\delta\in i(B_p)$ satisfies
$$
            Z\cap V_\sigma=i(w)\,''(h\,''\delta)=h\,''V_\delta .
$$
Use the bijection and its inverse in $Z$ for the first equality. The inverse collapse therefore extends $s_\delta$, sends $\delta$ to $\sigma$ and hits $i(p)$. In particular any of the full extensions of $s_\gamma$ in the preceding paragraph meets all the requirements at $\delta\in J_0\cap(\gamma+1)$. The condition at $\delta$ depends only on the restriction to $V_\delta$ once $q'=r$ is fixed.

This already proves the bounded assertion without the ultrafilters or the club and function tests. In $M$ take $J_0$ as witness and each $s_\gamma$ separately, then pull back at $r$ by $i$. The sequence of all $s_\gamma$ need not belong to $M$.

## 3. Coherence, clubs and bounds

We adapt the averaging in [trees §5][T]. In $M$ form the levels $Q_\gamma$ just as in §1, using $a,\sigma,r,i(G),i(p),J_0$ instead of $r,a,q,G,p,J$. Thus $s_\gamma\in Q_\gamma$. The levels here stay fixed until the very end. Take as tags in $M$ all subsets of each level with its index, all clubs of $\sigma$, and all functions $f:Q_\alpha\to\sigma$ tagged by $\alpha<a$.

For any collection $z$ of fewer than $\sigma$ tags in $M$, one can decide the subset tags in $z$ and choose $J_z\subseteq J_0$ in every normal measure on $a$ so that each level $\gamma<a$ has a node realizing the decisions on its restrictions and all the club and bound tests from $z$ at lengths $\delta\in J_z\cap(\gamma+1)$. To verify this, intersect the clubs in $z$ in $M$ to obtain a club $C_z$ in $\sigma$, using regularity there. At each $\alpha$ bound the tagged functions of that level pointwise by a single function $F_\alpha:Q_\alpha\to\sigma$, also by regularity there.

Externally, the map $\delta\mapsto\sup h\,''\delta$ on nonzero limits below $a$ is continuous, strictly increasing and cofinal in $\sigma$, which has external cofinality $a$. Thus its preimage of $C_z$ contains a club in $a$. Also choose $t(\alpha)<a$ with $F_\alpha(s_\alpha)<h(t(\alpha))$ for each $\alpha<a$. On the club of limit closure points $\delta$ of $t$, all the bounds for $\alpha<\delta$ are below $\sup h\,''\delta$. Intersect both clubs with $J_0$ to get $J_z$. Decide the subset tags by the $s_\gamma$'s. These decisions belong to $M$ by coding them on an ordinal below $\sigma$ using a bijection with $z$ in $M$. Also $J_z\in M$ by rank. The individual nodes $s_\gamma$ witness the assertion there.

Now in $M$ choose such decisions and sets for all small $z$. Average by a fine $\sigma$-complete ultrafilter on the $\mathcal P_\sigma$ of the tags, using supercompactness of $\sigma$ in $M$. There are fewer than $\sigma$ possibilities for $J_z$ in $M$, so fix its almost constant value $J_*$. Declare a subset of a level large if almost every $z$ decides it positively. As in [trees §5][T], any fewer than $\sigma$ decisions including a specified club or function test can be imposed together using fineness and completeness. Common realization at the given level proves the ultrafilter laws and completeness, and at the later of two levels proves coherence. For each $\delta\in J_*$ the required club and bound events are large, since a negative decision can be tested together with its corresponding tag and the requirement $J_z=J_*$.

Enlarge the levels to use only $J_*$ instead of $J_0$. Carry the measures along the inclusions. Bound tests on the enlarged levels restrict to tests already treated. For the optional principal level $\rho'<a$ in $M$, first retain only nodes comparable with $s_{\rho'}$ and discard lengths $\le\rho'$ from $J_0$ as distinguished lengths, keeping the full height. All external prefixes are still present. The same proof gives the principal measure there. These arguments verify the image assertion at $r$ in $M$, which suffices by the definition of $\nu$.

## 4. What a counterexample would require

Suppose $p=B$ witnesses failure of $W(r,a)$. At any indicated good length $\delta$ of an actual $g$ the family $B$ reflects on $z=g\,''\delta$, by [partial lifts §1][L]. But on $x=g\,''r$ there is a test $d_x:[x]^{<\omega}\to x$ excluding $B$.

Fix **any external** $F:[a]^{<\omega}\to a$. In §1 use the club of ordinals closed under $F$. For each $\eta<r$ one obtains a single $g$ such that at every $\delta\in J\cap(\eta+1)$, every choice of excluding $d_x$ has some $t\in[z]^{<\omega}$ with
$$
                     d_x(t)\ \ge\ \sup z\ >\ F(t).
$$
Indeed otherwise $d_x$ would restrict to a test on $z$, and $z$ is an initial segment of $x$ with no last member. Thus even arbitrary external upper bounds on finite inputs cannot cover one excluding test per point on any such old family. The escaping argument can vary with $\delta$.

One further limitation follows from the bound tests. In the direct limit of the coherent measures as in [fixed §3][F], write $k:V\to N$ for the limit map and $u_\gamma$ for the level representatives. The ordinal actions have union cofinal in $k(a)$, externally. Every $\zeta<k(a)$ is represented by a function at some level $\alpha$, and at any $\delta\in J$ above that level the bound test gives $\zeta<\sup u_\delta\,''\delta$. The limit is well-founded because a countable descent would already appear at a common later level. Since $N$ sees $k(a)$ regular, this cofinal union cannot be the desired internal branch.

[F]: ../agreement/fixed.md
[T]: ../agreement/trees.md
[L]: ../agreement-branches/lifts.md
[R]: ../selector-lists/reflection.md
