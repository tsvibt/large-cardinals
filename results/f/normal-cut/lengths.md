> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-normal-cut/lengths.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# Two thresholds and the intermediate Rudin–Keisler degrees

Use [Cut][C] under failure of $W(a,b)$. We can use the fixed output of [Measures §1](measures.md) as well. Write
$$
 j=j_\pi:V\to N,\quad d=j(b),\quad
 h=[i\mapsto h_i]_\pi,\quad \chi=[i\mapsto\sigma_i]_\pi,
 \qquad F=[i\mapsto W_i]_\pi .
$$
Here $\pi$ is the chosen normal measure on $b$, $h:V_a\to (V_d)^N$, $h(\gamma)=b$ and $\sigma_i=\sup h_i\,''a$. In particular
$$
                   b<\chi=\sup h\,''a<d.
$$
This follows by Łoś since $j$ fixes $a$ and its elements. Use $J=[b]^{\operatorname{otp}=a}$, $L=\mathcal P_a(b)$ and $W_\infty=\sum_\pi W_i$ on $J$.

At every length $\theta$ in $[b,d)$ choose $f:b\to b$ representing $\theta$ in $N$. Form a full ultrafilter on $L$ by
$$
              D_\theta=(t\mapsto t\cap f(q(t)))_*W_\infty ,
$$
where $q$ is the selector recovering the component $i$ almost everywhere for $W_i$. Use the empty default when the cut has size $a$. Fineness of each $W_i$ at $f(i)$ makes that exception null. The definition depends only on $\theta$. Write $D_d=W_\infty$ on its original domain. Each $D_\theta$ is fine and $a$-complete, since $f(i)\ge i$ for almost all $i$ and the components are fine and $a$-complete. All have the same bounded projections as $M=D_b$.

**The two thresholds.**

* $D_\theta$ is normal exactly at $\theta=b$.
* Every selector bounded modulo $D_\theta$ has a constant fiber exactly when $\theta<\chi$. At and above $\chi$ one can witness failure by a selector below $z\cap a$ almost everywhere, taking values of cofinality less than $r$ there.

For $b<\theta<\chi$ the measures thus retain constancy for all bounded selectors while admitting an unbounded selector with distribution $\pi$. They include a strictly increasing Rudin–Keisler chain of order type $\chi$, of external cardinality $2^b$. This chain continues strictly through $D_\chi$ and $D_d$.

## 1. Recovering the index from every longer cut

Recall the $\pi$-large set $T$ of Cut §1, with
$$
                k<i\text{ in }T\quad\Longrightarrow\quad \sigma_k<i .
$$
The tests $E_k$ there have the form of [Comparison §1][R] for one fixed lower $y\in\mathcal P_r(a)$. On inputs of arbitrary size, use their bounded formula with $z\cap a$ and the order types of $z\cap h_k(\xi)$ for $\xi\in y$, dropping the domain test for membership in $J$. The resulting test $\widehat E_k$ depends only on $z\cap\sigma_k$ and agrees with $E_k$ on $J$. Thus for $i\in T$ we have, simultaneously $W_i$-almost everywhere,
$$
        i\in t,\quad q(t)=i,\quad \widehat E_i(t),\quad
                \neg\widehat E_k(t)\quad(k\in t\cap T\cap i).
$$
Simultaneity for all earlier candidates follows from normality of $W_i|i$ applied to the least earlier candidate, as in Cut §2.

For $b<\theta\le\chi$ one has $i<f(i)\le\sigma_i$ almost everywhere. For $z=t\cap f(i)$, the component $i$ is then $\max(z\cap T)$ almost everywhere, by spacing alone. For $\chi<\theta<d$ the least $k\in z\cap T$ passing $\widehat E_k(z)$ recovers $i$ instead, since all the indicated tests through $i$ are preserved. Use any selector default on exceptional nonempty inputs. At $\theta=d$ use $q$ itself. Denote these selectors by $q_\theta$. We have
$$
         (q_\theta)_*D_\theta=\pi,\qquad
         (z\mapsto z\cap q_\theta(z))_*D_\theta=M .
$$
Thus normality fails at every $\theta>b$. The projections from any $\eta>\theta$ to $\theta$ are given by
$$
                   p_{\eta\theta}(z)=z\cap f(q_\eta(z)),
$$
using defaults as above. Take $f(i)=i$ at $\theta=b$. These maps commute modulo the respective measures, by evaluating in each component.

## 2. The exact threshold for bounded selectors

First allow the index as an extra input. For **any** $f:b\to b$, every selector of $t$ depending only on $(q(t),t\cap f(q(t)))$ and below $q(t)$ almost everywhere is constant modulo $W_\infty$ if and only if $[f]_\pi<\chi$. Dependence here and below is only required on a measure-one set.

Indeed, in the positive case, for $\pi$-almost all $i$ rewrite the selector in component $i$ as a function of $t\cap\max(i,f(i))$. It selects from that intersection almost everywhere since its value is below $i$. The projection at that height is normal by [Profiles §3][P] and further projection, since $\max(i,f(i))<\sigma_i$. Therefore the selector has a constant value below $i$ in this component. Normality of $\pi$ fixes the value in the average.

In the other direction combine the selectors of [Profiles §4][P],
$$
                          p(t)=p_{h_{q(t)}}(t).
$$
This is below $t\cap a$ and above each fixed ordinal below $a$ almost everywhere, with each lower bound tested separately. In component $i$ it depends only on $t\cap\sigma_i$ almost everywhere, so the stipulated pair suffices. On the large set where the first missed demand exists, its least ordinal is $\sup\{\xi+1:\xi\in y'\}$ for some witness $y'$ of size less than $r$. Hence its cofinality is less than $r$.

For $\theta>b$, §1 recovers the extra input from the cut. A selector bounded modulo $D_\theta$ automatically lies below $q_\theta$ almost everywhere. Conversely the displayed failure selector at $\theta\ge\chi$ can be read from the cut alone, and is in that cut almost everywhere. This proves the second threshold. At $\theta=b$ use normality of $M$ directly.

The same calculation shows that $p$ cannot even be dominated almost everywhere by a selector below $q$ which depends on one of the shorter pairs and is itself below $t\cap a$ almost everywhere. Without the last restriction a constant such as $a$, on the cone where it belongs to $t$, could dominate $p$.

## 3. Exact comparisons before the second threshold

Write $D\le_{\rm RK}D'$ when $D$ is a pushforward of $D'$. For $b<\theta<\eta<\chi$ write $\theta=[f]_\pi$, $\eta=[g]_\pi$. Then
$$
 D_\eta\le_{\rm RK}D_\theta
 \quad\Longleftrightarrow\quad
 \{i:|g(i)|\le|\mathcal P_a(f(i))|\}\in\pi
 \quad\Longleftrightarrow\quad
 N\models |\eta|\le|\mathcal P_a(\theta)|.
$$
Here $D_\theta\le_{\rm RK}D_\eta$ always holds by §1.

For necessity, a function preserving an ultrafilter is the identity almost everywhere. One proof colors the graph of its unequal input-output pairs with three colors. Every finite induced subgraph has at most as many edges as vertices, as does each of its subgraphs, so has a vertex of degree at most two in each nonempty subgraph and is three-colorable by induction. Compactness gives a coloring of the whole graph. A large color class and its inverse image have large intersection, on which the function must be the identity.

Consequently any reduction $k$ from $D_\theta$ to $D_\eta$ would satisfy $k p_{\eta\theta}=\mathrm{id}$ modulo $D_\eta$. In almost every component $i$ the image under $k$ of $\mathcal P_a(f(i))$ must then contain a large family for $W_i|g(i)$. By fineness the union of that family covers $g(i)$, and each point has size less than $a$. Since $g(i)>i>a$, this gives the cardinality bound.

Conversely choose injections $e_i:g(i)\to\mathcal P_a(f(i))$ where possible. Fix such an $i$ with $i<f(i)<g(i)<\sigma_i$. Under the normal measure $W_i|g(i)$ write $z$ for the point, $x=z\cap f(i)$ and $\delta=z\cap a=x\cap a$, an ordinal almost everywhere. We have
$$
             z=\{\xi<g(i): e_i(\xi)\subseteq x,\ |e_i(\xi)|<\delta\}
                    \qquad\text{almost everywhere}.                 \tag{1}
$$
If a member of $z$ violated the right side, choose one and use normality to fix it. Its image is then covered almost everywhere by fineness and $a$-completeness, and its fixed size is less than $\delta$ almost everywhere. For the opposite failure choose a missing member of the right side. The size of its code is in $\delta\subseteq z$, so becomes constant by normality. Enumerate each chosen code in that fixed length. Every entry belongs to $z$, hence becomes constant, and there are fewer than $a$ entries. Thus the code is fixed almost everywhere. Injectivity fixes the missing member, contrary to fineness.

Use $q_\theta(x)$ to find $i$ and apply (1), with defaults for invalid inputs. This recovers $z$ from $x$ almost everywhere, proving sufficiency. The last equivalence is Łoś.

There is strict increase at the other comparisons:
$$
 \begin{aligned}
    &D_b<_{\rm RK}D_\theta  &&(b<\theta\le d),\\
    &D_\theta<_{\rm RK}D_\chi<_{\rm RK}D_d &&(b\le\theta<\chi).
 \end{aligned}
$$
For the first line, any inverse modulo $D_\theta$ to the projection onto $M$ would recover $i$ from $t\cap i$ for almost all components, by composing with $q_\theta$. But for any single $v:L\to b$ there is a club of $i<b$ with $v\,''\mathcal P_a(i)\subseteq i$ at its inaccessible members. Take closure points of $\rho\mapsto\sup(v\,''\mathcal P_a(\rho))+1$ and use regularity of $i>a$. This contradicts recovery.

For the second line, the necessity argument works unchanged for the target cut at $\sigma_i$. For each $i$ the height $\sigma_i$ is a strong limit cardinal, by $V_{\sigma_i}\prec V_b$ and the true power sets below $\sigma_i$. Thus $|\mathcal P_a(f(i))|<\sigma_i$ when $f(i)<\sigma_i$. At the last step the image of $\mathcal P_a(\sigma_i)$ has size less than $b$ and cannot contain a $W_i$-large family of points covering $b$, even though those points now have size $a$.

## 4. Length and ultrapower factors

Within $N$, $(V_\chi)^N\prec(V_d)^N$ by Łoś and the corresponding facts for $\sigma_i$. There are unboundedly many inaccessible cardinals below $d$ in $N$ since $b$ is measurable in $V$. Hence $(V_\chi)^N$ sees unboundedly many inaccessibles, and can enumerate the first $\xi$ of them above $b$ for **every** $\xi<\chi$ by Replacement. Consequently the order type of the inaccessibles in $(b,\chi)$ in $N$ is $\chi$. At these indices the comparisons of §3 are strict, since for inaccessible $\theta$ one has $|\mathcal P_a(\theta)|=\theta$ in $N$. Append $\chi$ and $d$ to obtain the claimed chain. Its order type is computed externally as well.

Externally $|\chi|=2^b$. There are at most $2^b$ representatives $b\to b$, giving the upper bound. For the lower bound, $N$ contains the true power set of $b$ by closure, and $\chi$ is a strong limit cardinal in $N$ above $b$.

For $b<\theta<d$ write $G_\theta=F|\theta$ in $N$, the pushforward by intersection, and use $G_d=F$. For all $b<\theta\le d$ we have
$$
     \operatorname{Ult}(V,D_\theta)=\operatorname{Ult}(N,G_\theta),
           \qquad j_{D_\theta}=j_{G_\theta}^N j .
$$
Indeed the iterated ultrapower uses pairs $(i,z)$ with the inner measure $W_i|f(i)$, or $W_i$ at $d$. Each double function is equivalent to one of $z$ alone by substituting $q_\theta(z)$ for $i$. The projection factors for $b<\theta<\eta\le d$ thus identify with the internal factors for $G_\eta\to G_\theta$, by (the componentwise form of) §1. At $b$ one needs the additional factor of [Measures §4](measures.md), since the normal cut loses the index.

When $b<\theta<\eta<\chi$, the internal factors fix every ordinal through $\theta$. Indeed the two internal measures are normal in $N$, and the representatives $z\mapsto\operatorname{otp}(z\cap\beta)$ for $\beta\le\theta$ evaluate to $\beta$ on both sides and agree by projection. When $b<\theta<\chi\le\eta\le d$, the factor instead has critical point exactly $a$. At the lower stage $z\mapsto z\cap a$ with ordinal default represents $a$ by internal normality. At the higher stage its value exceeds $a$ by the selector of §2, and all ordinals below $a$ are fixed by completeness. This is the first change of this kind along the displayed chain. Normality in this factor calculation concerns $G_\theta$ inside $N$, whereas $D_\theta$ in $V$ fails normality at every $\theta>b$.

[C]: ../upper-seeds/cut.md
[R]: ../upper-seeds/comparison.md
[P]: ../upper-seeds/profiles.md
