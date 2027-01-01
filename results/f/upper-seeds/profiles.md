> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-upper-seeds/profiles.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# A fine measure on the upper points and one extra selector

Work under [the covering hypotheses][O]. Fix $H:B_a\to B_b$, $h=H|V_a$, $r=\operatorname{crit}(h)$, $h(r)=a$, and assume $a$ supercompact. Set
$$
 \sigma=\sup h\,''a<b,\quad S=h\,''a,\quad
 I=\{x\subseteq a:\operatorname{otp}(x)=r\},\quad
 J=\{t\subseteq b:\operatorname{otp}(t)=a\}.
$$
Both $I$ and $J$ can be treated as predicates on the respective open ranks. Old means coded in the appropriate $B$. Use ordinary finite tags. For each old $A\subseteq I$ use the decision
$$
                            A\in U\iff S\in H(A).
$$
This is a fine normal seed ultrafilter on the old algebra. In particular if $f$ is an old selector on $I$, $H(f)(S)=h(\beta)$ for a unique $\beta<a$, and its fiber at $\beta$ belongs to $U$.

We construct a full fine $a$-complete ultrafilter $W$ on **$J$**. One $W$ will simultaneously lift all the old decisions, give the whole tower of [Tower, §1][T] by intersection with $\sigma$, and make every selector in a particular definable class constant almost everywhere. A single additional selector, using $h|a$ of rank $\sigma$, then tests $W(r,a)$ exactly. We use $W$ without arguments for the ultrafilter and $W(p,t)$ for the reflection assertion.

## 1. Moving the distributions of bounded functions

Call $f:I\to V_\gamma$ a bounded function here when its graph is old and $\gamma<a$. Define its distribution
$$
             D_f=\{A\subseteq V_\gamma:f^{-1}[A]\in U\}.
$$
Each such inverse image is old. The distribution is a genuine $r$-complete ultrafilter in $V_a$, since all the range subsets and the lists of fewer than $r$ of them belong to $V_a$ and the moved indices below $r$ are fixed. It is defined on the **whole** power set of the bounded range. We allow any specified rank bound and suppress it in $D_f$.

**Theorem.** There exists a fine $a$-complete ultrafilter $W$ on all subsets of $J$ with
$$
                         H(f)_*W=h(D_f)                              \tag{1}
$$
for every bounded function $f$ at once. In particular
$$
                        H(A)\in W\iff A\in U
                     \qquad(A\subseteq I\text{ old}).             \tag{2}
$$

**Proof.** For each $f$ impose every inverse image under $H(f)$ of a member of $h(D_f)$. Impose also every cone $\{t:\beta\in t\}$ for $\beta<b$. We verify intersection of fewer than $a$ demands.

Combine the bounded functions appearing in these demands into one old $g$ taking tuple values, using short sequence closure and a common rank bound. If there are no functions use a constant. Each component distribution is the projection of $D_g$ by the appropriate coordinate map in $V_a$, assigning defaults to malformed inputs. Thus each required set pulls back to a member of $h(D_g)$, using the **moved** coordinate of the tuple. Their intersection belongs to $h(D_g)$ by $a$-completeness.

Here is why the prescribed cone points, including those beyond $\sigma$, can also be imposed. For every $u\in\mathcal P_r(a)$,
$$
                  \{v:\exists x\in I\ (u\subseteq x\land g(x)=v)\}
                            \in D_g .
$$
Indeed the pullback contains the cone on $u$, which is in $U$ since $h(u)=h\,''u\subseteq S$. This universal assertion is expressible in the designated higher rank using the graph of $g$ and $D_g$. Transfer it using $H$. For **every** $u'\in\mathcal P_a(b)$, the set of values of $H(g)$ attainable on extensions of $u'$ belongs to $h(D_g)$. Take $u'$ to be the prescribed cone points, and intersect with the preceding member of $h(D_g)$. A realizing $t$ meets all demands.

Extend to a full $a$-complete ultrafilter by supercompactness. Explicitly, take a normal fine measure on the sets of fewer than $a$ demands, choose realizing points and push forward. This gives (1) since both sides are ultrafilters, and (2) by characteristic functions. $\square$

A useful bonus is that if an old relation codes any family $(A_v:v\in V_\gamma)$ of subsets of $I$, then for **all** $u\in V_{h(\gamma)}$
$$
              H(\vec A)_u\in W\iff
                 u\in h(\{v\in V_\gamma:A_v\in U\}).              \tag{3}
$$
Apply (1) to the function $x\mapsto\{v:x\in A_v\}$. Test its distribution by membership at $v$ and transfer this bounded calculation by $h$. Although the set of positive indices on the right was formed externally, it belongs to $V_a$ by the rank bound.

## 2. Normality with parameters below $\sigma$

Let $\mathcal C$ consist of the selectors on $J$ definable over $V_{s(b)}$ from $b,B_b$, finitely many $H$-images, and arbitrary finite parameters from $V_\sigma$. This includes every selector in the range of $H$.

**Theorem.** Every $W$ satisfying (1) makes each $p\in\mathcal C$ constant almost everywhere. Its value is below $\sigma$. The same $W$ works for the entire class.

**Proof.** Combine the extra parameters into one $u\in V_{h(\gamma)}$ with $\gamma<a$. Treat that argument as variable, and on the lower side use the defining formula for $p$ at each $v\in V_\gamma$. Use the uniquely specified selector $f_v$ when there is one and the minimum otherwise. Higher definability gives one old list of graphs. Its moved entry at $u$ is $p$.

Let $c(v)<a$ be the unique almost constant value of $f_v$ in $U$. The function $c:V_\gamma\to a$ belongs to $V_a$ because $|V_\gamma|<a$ and $a$ is regular. Apply (3) to
$$
                         A_v=\{x:f_v(x)=c(v)\}.
$$
Every lower answer is positive, so $p$ has constant value $h(c)(u)$ modulo $W$. This is below $h(\beta)$ for some bound $\beta<a$ of the range of $c$. $\square$

For example, if an old list of selectors at $b$ of length $\kappa<b$ is hit as a tagged tuple, then $\kappa=h(\gamma)<\sigma$ for some $\gamma<a$. Every one of its entries belongs to $\mathcal C$, including those indexed outside $h\,''\gamma$. More generally the proof works under the same assumptions for any one covering, with no need to choose it after the selectors in $\mathcal C$.

## 3. The moved tower is retained

Fineness at $\sigma$ gives $t\cap\sigma\in\mathcal P_a(\sigma)$ almost everywhere, because it is a proper initial segment of $t$ of order type less than $a$. Use an arbitrary default on exceptions and let $\overline W$ be the image under this intersection. This is a fine $a$-complete ultrafilter.

For $r\le\alpha<a$ use the bounded old function $x\mapsto x\cap\alpha$ with empty default if the intersection has size at least $r$. Its distribution, restricted to $\mathcal P_r(\alpha)$, is exactly
$$
                  U_\alpha=\{A\subseteq\mathcal P_r(\alpha):
                                         h\,''\alpha\in h(A)\}.
$$
Indeed $S\cap h(\alpha)=h\,''\alpha$. The default in the moved function is irrelevant by fineness at $h(\alpha)$. Thus $\overline W$ projects to $h(U_\alpha)$ at every $h(\alpha)$. In particular $\delta(t)=t\cap a$ is an ordinal almost everywhere and has distribution
$$
                     \lambda=h(\nu_h),\qquad
              \nu_h=\{A\subseteq r:r\in h(A)\}.
$$
To see the last identity directly use $x\mapsto x\cap r$ with an ordinal default, whose lower seed value is $r$.

For every $p\in\mathcal C$ selecting below $\delta(t)$ almost everywhere, the almost constant value must be below $a$. The fixed-base requirement of [Tower, §1][T] would need this constancy for arbitrary functions of $t\cap\sigma$ selecting below $\delta(t)$. The next section gives a specific additional function that suffices for reflection.


## 4. The one extra selector

Use the lower choices of [Tower, §2][T]. For each inaccessible $q<r$ choose a counterexample $C_q$ to $W(q,r)$ if there is one, and otherwise use $\mathcal P_q(r)$. Use empty defaults at other indices. Put
$$
                  D=h(\vec C),\qquad B=D_r .
$$
Here $D_\delta$ is a family on $\mathcal P_\delta(a)$, with the **first** cardinal varying. This is a different sequence from the one in [Decisions][D]. All the data $D,B$ are in $V_\sigma$. The point of allowing defaults is to give one test in both cases. In particular $B$ is weakly stationary in either case.

For a set $t\in J$ with $t\cap a=\delta$ inaccessible and $r<\delta<a$, let $e_t:\delta\to a$ be the least strictly increasing majorant of $\xi\mapsto\operatorname{otp}(t\cap h(\xi))$. Explicitly,
$$
      e_t(\xi)=\max\left(\operatorname{otp}(t\cap h(\xi)),
                                   \sup_{\zeta<\xi}(e_t(\zeta)+1)\right).
$$
Use this definition only when $|t\cap\sigma|<a$, as holds almost everywhere. Regularity of $a$ makes all the values less than $a$. Put
$$
 p_h(t)=\min\{\xi<\delta:\exists y\in B\
                  (y\subseteq\xi\ \land\ e_t\,''y\notin D_\delta)\}.    \tag{4}
$$
If there is no missed demand, use $0$. Off the specified domain use $\min t$. This is a selector on $J$ since every ordinal below $\delta$ is in $t$. On a measure-one set it depends only on $t\cap\sigma$. The only new parameter in its definition beyond those allowed in §2 is $h|a$, whose graph has rank exactly $\sigma$ by cofinality and the limit rank bound on each pair. The selector itself is old at $b$ by higher definability.

**Theorem.** For every $W$ satisfying (1) and fineness,
$$
\begin{aligned}
 W(r,a)&\ \Longrightarrow\ p_h=0\quad\bmod W,\\
 \neg W(r,a)&\ \Longrightarrow\
   \{\ t:\gamma<p_h(t)<t\cap a\ \}\in W\qquad(\gamma<a).
\end{aligned}                                                       \tag{5}
$$
In particular the ability to add this one old upper selector to the simultaneous conclusion of §2 is equivalent to $W(r,a)$, even if the ultrafilter may be chosen afresh subject to (1) and fineness.

**Proof.** Let $T$ be the set of inaccessible $q<r$ where $C_q$ is a counterexample. Then $r\in h(T)$ iff $W(r,a)$ fails, by correctness of the open target about the choices. Equivalently $h(T)\in\lambda$ iff $W(r,a)$ fails. Thus in the positive case $D_\delta$ is the full family almost everywhere, which proves the first assertion.

In the negative case, $D_\delta$ is a counterexample at $(\delta,a)$ almost everywhere. Also $B\cap V_\delta$ is weakly stationary on $\mathcal P_r(\delta)$ for $\lambda$-almost every $\delta$. Evaluate in the normal ultrapower at $a$. The restriction of the moved $B$ there is $B$, and the ultrapower has all the tests by closure under $a$-sequences. Hence (4) must have a missed demand almost everywhere. Otherwise $D_\delta$ reflects on $e_t\,''\delta$, by pulling any closure test back along $e_t$. Every $y\in B\cap V_\delta$ is bounded in $\delta$, since $r<\delta$ and $\delta$ is regular.

Fix now $\gamma<a$. Require $\delta>\gamma$ and $h\,''(\gamma+1)\subseteq t$, which hold almost everywhere by the base distribution, fineness and $a$-completeness. Through $\gamma$ the displayed order types are already strictly increasing, so the majorant does not change them. For any $y\in B$ with $y\subseteq\gamma$ the old predicate
$$
 A_y=\{x\in I:x\cap r\text{ is an ordinal below }r,\quad
           \{\operatorname{otp}(x\cap\xi):\xi\in y\}\in C_{x\cap r}\}
$$
belongs to $U$. Indeed the moved test at $S$ is exactly $y\in D_r$, since $h(y)=h\,''y$ and $\operatorname{otp}(S\cap h(\xi))=\xi$. By (2) $H(A_y)\in W$. There are fewer than $a$ such $y$ by inaccessibility. On their common intersection and the preceding large set,
$$
                    e_t\,''y\in D_\delta\qquad(y\in B,\ y\subseteq\gamma).
$$
Thus every first miss in (4) is strictly above $\gamma$. This proves (5). $\square$

The second implication actually only uses fineness, $a$-completeness, (2) and the base distribution. The bounded tests just used can also be computed from the projections of $\overline W$ by [Tower, §2][T].

**Consequences under failure.** There is no $p\in\mathcal C$ agreeing with $p_h$ on a $W$-large set. Even domination there by such a $p$ with $p(t)<t\cap a$ almost everywhere is impossible. In particular $h|a$ cannot be defined over the upper rank from finitely many $H$-images and parameters in $V_\sigma$. In the ultrapower by $W$ we have the explicit inequality
$$
                  a\le [p_h]_W<[t\mapsto t\cap a]_W
$$
with the usual convention of using ordinal defaults. The same inequality holds in the ultrapower by $\overline W$ for the corresponding function of the intersection. This identifies a single obstruction to keeping the base ordinal fixed.

## 5. An exact length at which the bounded tests stop

The proof gives a statement about actual points, independent of choosing a simultaneous representative in the ultrapower. For $\lambda$-almost every inaccessible $\delta>r$ and **every** $\gamma<\delta$, there is $t\in J$ with
$$
\begin{gathered}
 t\cap a=\delta,\qquad \sigma\in t,\qquad h\,''(\gamma+1)\subseteq t,\\
 e_t\,''y\in D_\delta \qquad(y\in B,\ y\subseteq\gamma).
\end{gathered}                                                       \tag{6}
$$
One can require in addition the first $\gamma$ tests of any fixed external list of $a$ members of $W$. For each $\gamma$ intersect the corresponding $W$-large sets from the proof and project to $t\cap a$. This gives a $\lambda$-large set. Diagonally intersect these sets by normality of $\lambda$.

Under failure, for $\lambda$-almost every such $\delta$, no one increasing map $\delta\to a$ satisfies the last line for **all** $\gamma<\delta$, by the same reflection argument. Under success all the last-line demands hold simultaneously at almost every $\delta$, and the first line for all $\gamma<\delta$ is attained by extending $\delta\cup h\,''\delta\cup\{\sigma\}$ to order type $a$ with points above $\sigma$. The optional external list is only asserted for the bounded requests.

[O]: ../rank-and-extensions/factor.md
[T]: ../comparison-codes/tower.md
[D]: ../lift-barriers/decisions.md

