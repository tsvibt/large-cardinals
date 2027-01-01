> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-lift-barriers/obstruction.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Bounded full lifts can fail even positive inclusion

Work with the covering $H$, its original open restriction $h_0$, and $r<a<b$ of [full ranks][F], with $a$ supercompact. We use both lengths of lift from that note. A long lift at $\delta$ is elementary $V_{\delta^+}\to V_{a^+}$ and a short lift is elementary $V_{\delta+1}\to V_{a+1}$. Both agree with the specified open map on $V_\delta$ and send $\delta$ to $a$. Write $\mathcal D_t$ for the normal measures on $t$ projected from normal fine $t$-complete measures on $\mathcal P_t(|V_{t^++\omega}|)$.

## 1. Statement

One can choose an old family $B\subseteq\mathcal P_r(a)$ and a normal measure $\nu$ on $r$ so that for $\nu$-almost every $q$ the cardinal $q$ is inaccessible and one can fix a family $P\subseteq\mathcal P_q(r)$ and sets $J\subseteq J^1\subseteq(q,r)$ with the following properties. Write $P_\delta=P\cap V_\delta$ and $P_r=P$.

* Both families are upward closed within their respective domains and contain every uncountable member of those domains. They are weakly stationary and reflect at every point of the required order type. The same applies to $P_\delta$ at $(q,\delta)$ for $\delta\in J^1$.
* $J$ belongs to every $D\in\mathcal D_r$, and $J^1$ belongs to every normal measure on $r$. Each $\delta\in J^1$ is inaccessible with $V_\delta\prec V_r$.
* For every $\beta<r$ there is one elementary $g:V_r\to V_a$ with critical point $q$ and $g(q)=r$ admitting lifts $u_\delta$ at **every** $\delta\in J^1$, long on $J$ and short elsewhere. At all $\delta\le\beta$ in $J^1$ one can require $u_\delta(P_\delta)=B$. At every length the image family is upward closed and contains all uncountable members of $\mathcal P_r(a)$.
* For $\delta<\gamma$ in $J\cup\{r\}$ there is an elementary $V_{\delta^+}\to V_{\gamma^+}$ of critical point $\delta$ sending $\delta$ to $\gamma$ and $P_\delta$ to $P_\gamma$.
* **No** increasing $e:r\to a$ with $e\,''r\cap r=q$ satisfies
$$
                     e\,''y\in B\qquad (y\in P).                  \tag{1}
$$

Consequently even allowing a new $g$ with these critical data, unbounded recurrence of the marked equalities is impossible. Indeed the ordinal action of $g$ would give (1), by choosing a successful length above the rank of $y$ and using $g(y)=g\,''y$ for $|y|<q$. This obstruction concerns prescribed preimages. It leaves open the question of hitting a parameter with varying preimages. The measure $\nu$ below comes from a minimization and need not be the measure of $h_0$.

## 2. Minimize with the prefix relation

Let $R\subseteq V_a$ consist of tuples $(q,s,L,L^1)$ with $L\subseteq L^1\subseteq(q,r)$ of inaccessible lengths $\delta$ satisfying $V_\delta\prec V_r$, such that some elementary $g:V_r\to V_a$ of critical point $q$ sending $q$ to $r$ extends $s=g|V_\eta$ for some $\eta<r$ and admits unmarked lifts at every length in $L^1$, long on $L$ and short elsewhere. This is the old relation of [F] §§5–6. Its higher-rank definition transfers under $H$. The length sets supplied as coordinates need no largeness test in $R$.

For any cofinal elementary
$$
        h:V_a\to V_\sigma,\qquad \operatorname{crit}(h)=r,\qquad h(r)=a,
$$
put $D^h=\bigcup_{\alpha<a}h(D\cap V_\alpha)$ for $D\subseteq V_a$. Take the **least** $\sigma$ admitting such an $h$ for which there are $L\subseteq L^1\subseteq a$, respectively in every member of $\mathcal D_a$ and every normal measure on $a$, with
$$
              (r,h|V_\eta,L,L^1)\in R^h\qquad(\eta<a).          \tag{2}
$$
The original $h_0$ with target restricted to $V_{\sup h_0\,''a}$ qualifies. By [F] §§3–6 it has the required unmarked lifts to the ranks at $b$ on one such pair of length sets. Thus each tuple belongs to $H(R)$, witnessed by $h_0$ itself viewed with target $V_b$. It has rank below $\sup h_0\,''a$, where $H(R)$ agrees with $R^{h_0}$ by restricting to the ranks $V_{h_0(\alpha)}$.

Fix a minimizer and its factor from [cofinal factorization][C],
$$
          i:V\to M,\qquad i|V_a=h,\qquad i(a)=\sigma,\qquad
          V_\sigma\subseteq M,\qquad {}^{<a}M\subseteq M .
$$
Thus $i(D)=D^h$ for every $D\subseteq V_a$. In $M$ the cardinal $\sigma$ is supercompact. Both $M$ and $V$ compute the normals on $a$ and $\mathcal D_a$ identically, since the entire tests have rank below $\sigma$. Put $\nu=\{Z\subseteq r:r\in i(Z)\}$.

## 3. Expanded elementary maps are impossible in the factor

Fix a bijection $w:a\to V_a$ with an old code. Write $A^+,A^1\subseteq\mathcal P_r(a)$ for the unmarked tests of [F] §§2 and 4. For $z$ of inaccessible order type $\delta$, these require respectively an elementary map on the long or short ranks sending $\delta$ to $a$ with open range $w\,''z$. There is no prescribed open map in these tests.

We use the following consequence of [F] §§2–4 for **any** cofinal elementary $k:V_a\to V_\lambda$ of critical point $r$ sending $r$ to $a$. Write $i_k:V\to M_k$ for its cofinal factor. Then
$$
 \{\delta<a:k\,''\delta\in i_k(A^+)\}\in D\quad(D\in\mathcal D_a),\qquad
 \{\delta<a:k\,''\delta\in i_k(A^1)\}\in D\quad(D\text{ normal on }a).       \tag{3}
$$
Indeed the long proof uses the measure trace from the cofinal factor, which has closure under sequences of length $<a$. The short proof uses the diagonal bound for representatives of that factor and averaging at $i_k(a)$. Neither uses oldness or a covering of $k$.

There is no $k\in M$ elementary
$$
         (V_a,\in,r,R,A^+,A^1,w)\longrightarrow
         (V_\sigma,\in,a,i(R),i(A^+),i(A^1),i(w))               \tag{4}
$$
with critical point $r$. Here $w$ is a graph predicate. Otherwise $\lambda=\sup k\,''a<\sigma$ by regularity in $M$. In $V$ the same map is elementary between these set structures. We have $V_\lambda\prec V_\sigma$ in the pure language. For a given existential formula and parameters in $V_\alpha$, Collection in $V_a$ gives a uniform rank bound on witnesses for all true instances. Transfer by $k$ and let $\alpha$ increase to $a$ to get the Tarski–Vaught criterion. Hence $k:V_a\to V_\lambda$ is cofinal elementary. For each predicate $D$ of (4) we have
$$
                i_k(D)=D^k=i(D)\cap V_\lambda.                   \tag{5}
$$
Indeed $k(D\cap V_\alpha)=i(D)\cap V_{k(\alpha)}$ by (4). The equality for $w$ uses its graph coded by ordered pairs.

Apply (3) and intersect with the club requirements $w\,''\delta=V_\delta$, $V_\delta\prec V_a$ and $\delta>r$. Intersect the long set also with the short one. Call the resulting sets $K\subseteq K^1$. They have the largeness required in (2) and belong to $M$ by rank. The sets $k\,''\delta$ have rank below $\lambda$, so (5) places them in the corresponding $i(A^+)$ or $i(A^1)$. In $M$ these tests supply actual lifts to the ranks at $\sigma$, since
$$
                     i(w)\,''(k\,''\delta)=k\,''V_\delta
$$
by (4), and uniqueness of transitive collapse identifies the open map with $k|V_\delta$. Thus **$k$ itself** witnesses in $M$ that
$$
                     (r,k|V_\eta,K,K^1)\in i(R)\qquad(\eta<a).
$$
Each tuple has rank below $\lambda$ by boundedness of $k|V_\eta$ and $K,K^1\subseteq a$. By (5) every tuple belongs to $R^k$. This contradicts minimality in (2).

## 4. Encoding (4) by positive membership

Fix a bijection $c:[\omega\cdot2,a)\to V_a$ with an old code, obtained by composing $w$ with the order isomorphism onto $a$. Add to the source structure of (4) a binary relation $T$ with
$$
                        T(c(\xi),c(\zeta))\iff c(\xi)=\zeta .
$$
Call the resulting set structure $\mathfrak A$. Enumerate by naturals $n$ all pairs $(m,\varphi)$ of a finite arity and a formula of this language with free variables among $m$ specified variables. This includes negations and all substitutions of variables. Form a family of countable sets
$$
      \omega\ \cup\ \{\omega+n\}\ \cup\ \{\xi_0,\ldots,\xi_{m-1}\},
      \qquad \omega\cdot 2\le\xi_0<\cdots<\xi_{m-1}<a,
$$
including such a set exactly when $\mathfrak A\models\varphi(c(\xi_0),\ldots,c(\xi_{m-1}))$. Let $B$ be the upward closure in $\mathcal P_r(a)$ of these sets together with all uncountable members. No two distinct potential countable codes contain one another, since their markers must agree and the marker fixes the arity.

The resulting $B$ belongs to $B_a$. Indeed $R,A^+,A^1,T$ and the satisfaction test for the displayed set structure are definable from old parameters over the designated higher rank. Consequently [F] §§1–4 separately give a single open map hitting $B$ at large sets of lengths when its preimages are unrestricted. Its critical point need not be among the $q$ of §1.

Suppose $e:a\to\sigma$ in $M$ is increasing, $e\,''a\cap a=r$, and $e\,''y\in i(B)$ for every $y\in B$. It fixes all ordinals below $r$, in particular all markers. The pointwise image of a countable code is a code with the same marker and the moved data indices. Positivity in $i(B)$ requires truth of the indicated formula in $i(\mathfrak A)$ by the antichain property. Hence
$$
                        k(c(\xi))=i(c)(e(\xi))
$$
defines in $M$ an elementary map between the expanded structures. All finite tuples are covered by sorting their distinct indices and substituting variables. For $\zeta\ge\omega\cdot2$, take $c(\xi)=\zeta$. Preservation of $T$ gives $k(\zeta)=e(\zeta)$. Smaller ordinals are fixed by both maps. Thus $k$ has critical point $r$, contradicting §3.

## 5. The same parameters have the bounded full lifts

Work at the index $r$ in $M$, with **source** family $B$ and **target** family $i(B)$. The entire source family is available there by rank agreement. The last bullet of §1 for this pair is proved in §4. For the bounded lifts use [F] §§2–4 with parameter $B$ and the minimizing $h$. This gives length sets in the two indicated filters on $a$ where $h|V_\delta$ has a lift in $M$ sending $B\cap V_\delta$ to $i(B)$. As in (3) only the cofinal factor is needed. Intersect these sets with the respective $L,L^1$ of (2), retaining nesting. Each prefix $h|V_\eta$ extends in $M$ to a full open map with unmarked lifts on both fixed sets, since $R^h=i(R)$. For $\delta\le\eta$ use the marked lift instead. This proves the bounded assertion in $M$. There is no need for the sequence of all prefixes to belong to $M$.

Transfer at $r$ by $i$ to obtain the assertions for $\nu$-almost all $q$. Shrink $J$ for the comparison maps as in [F] §5. Explicitly, for $E_t(Q)$ the lengths admitting the indicated comparison to $t$ with parameter $Q$, put $E=E_r(P)$. For each $D\in\mathcal D_r$, both $E$ and $\{\gamma<r:E\cap\gamma\subseteq E_\gamma(P_\gamma)\}$ belong to $D$, by testing at $r$ in a witnessing supercompactness ultrapower. Its closure gives the graph on $V_{r^+}$ and correctness for all the comparison tests there. Intersect $J$ with both sets.

One can also require the long comparisons to commute, including the comparisons to $r$, and have $u_\gamma v_{\delta\gamma}=u_\delta$ throughout each bounded marked block. Use [commuting comparisons](coherent.md) §§1–2 at $a$ with parameter $B$. Before transfer intersect the long length set with the success set there, and take those nested maps as the source system in $M$. The construction of the bounded lifts into the moved system works with the minimizing factor since (2) supplies the required full extension. For a given bound $\beta<a$, take the prefix far enough to include the ranks $V_{\delta^+}$ for $\delta\le\beta$. The same extension still supplies all unmarked lifts and the bounded short lifts.

The family properties pass to the restrictions and through every lift, since membership, size and countability on the relevant domains are correctly computed even in the short ranks. Weak stationarity on each required point follows by starting with $\aleph_1$ many elements and closing under the specified finitary test. Thus the obstruction is compatible with reflection everywhere. In fact the failure of (1) is already witnessed on countable codes, whose exact form is excluded by a closure test requiring all of $\omega\cdot 2$. No failure of weak stationary reflection follows. $\square$

[F]: ../common-parameter/full.md
[C]: ../bounded-reflection/rank.md
