> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-upper-seeds/cut.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Recovering the index and a fully normal projection

Use [Profiles](profiles.md) and [Comparison](comparison.md), assuming failure of $W(a,b)$. Fix **any** normal measure $\pi$ on $b$. Here and below normal measures on cardinals are nonprincipal. We retain the actual indices in a $\pi$-large set instead of renumbering after thinning.

There is a full fine $a$-complete ultrafilter $W_\infty$ on $J=[b]^{\operatorname{otp}=a}$ and a selector $q(t)\in t$ with the following properties.

1. $q_*W_\infty=\pi$. The image $M$ of $W_\infty$ under $t\mapsto t\cap q(t)$ is a **fully normal** fine $a$-complete ultrafilter on $\mathcal P_a(b)$. It has all the same bounded projections as $W_\infty$.
2. Every old selector $p$ on $J$ with $p<q$ modulo $W_\infty$ has a constant fiber. This can also be arranged for all such selectors in the fixed transitive lift $Y$ of Comparison §5. We make no oldness claim for $q$ itself.
3. For a freely prescribed $X\subseteq V_b$, one can simultaneously get an elementary $u:V_{\gamma+1}\to V_{b+1}$ with $r<\gamma<a$, $u(r)=a$, $u(\gamma)=b$, $X$ in the range, and
   $$
                         M=u^+(U_\gamma)
   $$
   for the extension $u^+$ specified in §4. Here $U_\gamma$ is the genuine lower normal measure derived from $u|V_\gamma$ at $u\,''\gamma$. If $X\subseteq\mathcal P_a(b)$ then
   $$
                     X\in M\quad\Longleftrightarrow\quad u\,''\gamma\in X.
   $$

The first two conclusions concern a particular choice of the average in Comparison. The normality conclusion here uses an external selector. It does not show that the normalization by a least unbounded selector **in** $Y$ from Comparison §5 is fully normal.

## 1. Keeping the indices

Enumerate the old upper selectors externally in length $b$. At inaccessible $i\in(a,b)$ choose a covering $H_i$ hitting a single tuple consisting of $i$, $X\cap V_i$, and the first $i$ selectors with their indices. This is allowed since $X\cap V_i\in V_b$ and the selector list is short at $b$. For the version with $Y$, use the lifted covering and the first $i$ selectors of $Y$ as in Comparison §5. Choose $W_i$ as there. Thus each listed selector with index below $i$ has a constant value modulo $W_i$.

Let $h_i=H_i|V_a$. We have $h_i(\gamma_i)=i$ for some $\gamma_i<a$, so $\sigma_i=\sup h_i\,''a>i$. The inaccessibles are $\pi$-large. Restrict to a $\pi$-large set where $\gamma_i=\gamma$, $r_i=r$, and the lower data and $P=D_r$ of Comparison §2 are fixed. This works by $b$-completeness since each choice has fewer than $b$ possibilities. In particular $r<\gamma$ since $h_i(r)=a<i$. We can hold the lower preimage of $X\cap V_i$ fixed, say $X_0\subseteq V_\gamma$. We can also hold $h_i|V_\gamma=g$ fixed. For each $v\in V_\gamma$ the value $h_i(v)$ lies in $V_i$. On a club of $i$ the elements of $V_i$ have codes below $i$ in a fixed enumeration of $V_b$ by $b$. Normality of $\pi$ fixes the code almost everywhere, and $|V_\gamma|<b$ allows simultaneous intersection.

Restrict further to a club of closure points of $k\mapsto\sigma_k$, with arbitrary defaults where needed. For remaining $k<i$ we have $\sigma_k<i$. Make the colors $R_{ki}$ constant, say $R$, on a $\pi$-large set of indices by the normal diagonal argument of Comparison §2 using $\pi$ itself. Call the resulting set $T$. Fix $y\in P\setminus R$ and set $E_i=H_i(A_y)$ for $i\in T$. Thus
$$
                  E_i\in W_i,\qquad E_k\notin W_i\quad(k<i\text{ in }T).
$$
For $k<i$ the test $E_k$ depends only on $t\cap i$. Indeed its formula uses $t\cap a$ and intersections with $h_k(\xi)$ for $\xi\in y$, all below $\sigma_k<i$.

## 2. One selector recovers the component

Define
$$
 q(t)=\min\{k\in t\cap T:t\in E_k\}
$$
with default $\min t$. Then **for every $i\in T$**,
$$
                          \{t:q(t)=i\}\in W_i.                      \tag{1}
$$
Fineness gives $i\in t$ almost everywhere, and $E_i$ is positive. If an earlier candidate occurred on a large set, the least earlier candidate would be a selector of $t\cap i$ depending only on $t\cap i$. The projection $W_i|i$ is normal since $i<\sigma_i$. It would fix some $k<i$ as candidate almost everywhere, contrary to $E_k\notin W_i$. This use of normality avoids intersecting $i$ many members of an $a$-complete ultrafilter.

Take $W_\infty=\sum_\pi W_i$, meaning $A\in W_\infty$ iff $\{i\in T:A\in W_i\}\in\pi$. It is fine and $a$-complete. Equation (1) proves $q_*W_\infty=\pi$ and gives disjoint sets concentrating the individual measures. If a listed selector $p$ is below $q$ modulo the average, its individual constants are below $i$ for $\pi$-almost all $i$. Normality of $\pi$ gives a common constant, as claimed.

## 3. A fully normal measure on small subsets

Since $q(t)\in t$ and $\operatorname{otp}(t)=a$, the cut $t\cap q(t)$ has size less than $a$. Equation (1) gives
$$
     M=(t\mapsto t\cap q(t))_*W_\infty
       =\sum_\pi (W_i|i),                                         \tag{2}
$$
viewing each component as concentrated on $\mathcal P_a(i)\subseteq\mathcal P_a(b)$. This is fine and $a$-complete. For **any** selector of a nonempty small subset, normality of $W_i|i$ gives a constant below $i$. Normality of $\pi$ now fixes that value. This proves full normality. Since $q(t)$ exceeds every fixed $\theta<b$ almost everywhere, $M$ and $W_\infty$ agree by intersection with every such $\theta$.

In fact after shrinking $T$ by a $\pi$-null set one has
$$
                     W_i|\theta=M|\theta\qquad(a\le\theta<i,\ i\in T).
$$
For fixed $\theta$ there are fewer than $b$ ultrafilters on $\mathcal P_a(\theta)$ by inaccessibility. Therefore the projection is constant almost everywhere in $i$, and that constant is $M|\theta$. Diagonally intersect. The same argument does not give equality at $\theta=i$.

For every $k\in T$, the particular tests $H_k(A^k_y)$ of Comparison §1, now allowing all $y\in\mathcal P_r(a)$, are evaluated on small sets by the same bounded formula. The set of accepted indices in $M$ is $R$, by (2) and the tail decisions. Thus even this fully normal extension of the averaged projections misses the required weakly stationary agreement with every component.

## 4. The common lower measure

Let $j:V\to N$ be the ultrapower by $\pi$, with $[i\mapsto i]_\pi=b$. Take
$$
                       u^+=[i\mapsto h_i]_\pi
                         :V_a\longrightarrow (V_{j(b)})^N
$$
using arbitrary defaults off $T$. By Łoś this is elementary, with $u^+(\gamma)=b$ and $u^+|V_\gamma=g$. The restriction $u=u^+|V_{\gamma+1}$ maps elementarily into the true $V_{b+1}$ because $N$ contains $V_b$ and is closed under $b$-sequences. Moreover
$$
                     u(X_0)=[i\mapsto X\cap V_i]_\pi
                            =j(X)\cap V_b=X.
$$
The same coding permits a $b$-indexed list of predicates by finite tags, with individual entries in the range at indices in $g\,''\gamma$.

The common lower measure is
$$
            U_\gamma=\{A\subseteq\mathcal P_r(\gamma):g\,''\gamma\in u(A)\}.
$$
Indeed $A\subseteq V_\gamma$ by regularity of $\gamma$, and $g\,''\gamma\in V_b$ is fixed by $j$. The seed test is the one for the common lower $U_\gamma$ in the individual coverings. Profiles §3 gives $W_i|i=h_i(U_\gamma)$. Thus $u^+(U_\gamma)=[i\mapsto W_i|i]_\pi$ is exactly $M$. To check the identification on any $A\subseteq\mathcal P_a(b)$, represent $A$ by $i\mapsto A\cap\mathcal P_a(i)$ since all elements of $\mathcal P_a(b)$ have rank below $b$. Testing membership gives precisely (2). If $X\subseteq\mathcal P_a(b)$, elementarity now gives
$$
                X\in M\iff X_0\in U_\gamma\iff g\,''\gamma\in X.
$$

The conclusion about $u$ and the abstract sum of the normal projections does not require failure of reflection. Failure provides the separation in §1 and the recovery of the index **from $t$ alone** in §2. The order type drops from $a$ to less than $a$ at the cut in (2). Normality after this drop is not normality on $J$.
