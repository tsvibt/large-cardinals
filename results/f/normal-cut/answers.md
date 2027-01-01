> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-normal-cut/answers.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# One list of decisions detects weak reflection

Use [Coherence](coherence.md). We need only its admissible trace $D^0=W\cap B_b$ on the old subsets of $J=[b]^{\operatorname{otp}=a}$ and the projection to $a$. Admissibility means that for **every** $N_b$-generic $G$ on $P_b$ there is a full fine $a$-complete ultrafilter $W_G$ on $J$, agreeing on $D^0$ and its old negative decisions, that has a constant fiber for every selector in $Y_G=N_b[G]$. These are generics in the ambient universe. The conclusion can also be obtained directly by [Transfer §2](transfer.md) prescribing the projection at $a$ for any one original covering.

For $t\in J$ write $\delta_t=t\cap a$ on its ordinal domain and let $e_t:a\to t$ be increasing onto. For every $W_G$, almost everywhere $\delta_t$ is inaccessible and
$$
                       W(\delta_t,a)\iff W(a,b).                   \tag{1}
$$
Indeed the distribution is $h(\nu_h)$ with $\nu_h$ the normal measure derived from $h$ at its critical point $r$, by the projection at $a$. Apply $h$ to the set of $q<r$ with $W(q,r)$ and test at $r$. Correctness of these bounded tests and the covering's reflection equivalence give (1). All these assertions about $t$ are old.

At each inaccessible $\delta<a$ choose $C_\delta\subseteq\mathcal P_\delta(a)$ witnessing failure of $W(\delta,a)$ if possible, and the entire space otherwise. Use empty defaults at other indices. The list belongs to $V_b$. For every $u\in\mathcal P_a(b)$ form the test
$$
       A_u=\{t\in J:\delta_t\text{ is inaccessible},\ u\subseteq t,\
                                  e_t^{-1}\,''u\in C_{\delta_t}\}.
$$
The whole list is one old relation by definable closure. There are $b$ entries. Set
$$
                          C=\{u:A_u\in D^0\}.                      \tag{2}
$$
The list is old even though its answers need not be. It is crucial that **the same $C$** serves every $G$.

**Theorem.**

* If $W(a,b)$ holds, $C=\mathcal P_a(b)$.
* If $W(a,b)$ fails, $C$ reflects weakly at **no** subset of $b$ of order type $a$. Nevertheless $C$ meets every closure test in every $Y_G$. More strongly, for every $A\in Y_G$ with $C\subseteq A\subseteq\mathcal P_a(b)$, its set of reflecting points belongs to every $W_G$ witnessing admissibility.
* Thus $W(a,b)$ is equivalent to $C\in Y_G$ for **some** $G$, and also to $C\in B_b$.

## 1. All supersets in the lifted models

For a fixed $u$ fineness and completeness give $u\subseteq t$ almost everywhere and $|u|<\delta_t$ almost everywhere. This and (1) prove the positive case.

For arbitrary $A\in Y_G$ containing $C$, almost every $t$ satisfies
$$
                      e_t\,''y\in A \qquad (y\in C_{\delta_t}).     \tag{3}
$$
Otherwise on a large set choose in $Y_G$ a violating $y_t$ and let $u_t=e_t\,''y_t$. This choice uses only $\vec C,A$, so it is available in $Y_G$ even if $C$ is absent. The cardinality of $u_t$ is below $\delta_t$, hence is itself a member of $t$. Extend that size selector by $\min t$ elsewhere. Relative normality fixes the size $\rho<a$. In $Y_G$ choose enumerations of the $u_t$ of length $\rho$ on this size class. Each entry is a selector with a default, so by $a$-completeness all entries are simultaneously constant on a large set. Thus $u_t=u$ there for one fixed $u$. This gives $A_u\in W_G$ and hence $u\in C\subseteq A$, a contradiction.

Since every $C_{\delta_t}$ at an inaccessible index is weakly stationary, (3) proves the reflecting-point assertion by pulling a test back along $e_t$. For any closure test $d:[b]^{<\omega}\to b$ in $Y_G$, almost every $t$ is closed under $d$. Otherwise choose offending finite arguments in $Y_G$ and use the same constancy argument on their entries, contradicting fineness at the fixed output. If $C$ missed every $d$-closed point, apply (3) to the family of points not closed under $d$. This is impossible at a $d$-closed $t$ using the restricted test. This proves the assertion about **every** test in the union of the lifted models.

## 2. No reflection under failure

Suppose $\neg W(a,b)$. Fix an arbitrary increasing enumeration $e:a\to x$ of a subset of $b$ of order type $a$. Choose $a<\theta<b$ above $\sup x$. The projection of $W_G$ to $z=t\cap\theta$ is a full normal fine measure on $\mathcal P_a(\theta)$, since every test on this bounded domain is available in $V_b$. Write $\delta=z\cap a$. Almost everywhere $C_\delta$ is a counterexample and $e\,''\delta\subseteq z$. The latter follows by normality fixing a least missing argument below $\delta$ and then applying fineness.

Thus $k_z:\delta\to a$ given by $k_z(\xi)=\operatorname{otp}(z\cap e(\xi))$ is strictly increasing almost everywhere. Pull an excluding test on $k_z\,''\delta$ for $C_\delta$ back to $d_z:[\delta]^{<\omega}\to\delta$. For fixed finite $v\subset a$ the value $d_z(v)$ belongs to $z$ almost everywhere and so is almost constantly a fixed $d(v)<a$.

If $C$ reflected on $x$, choose $u\in C$ inside $x$ whose preimage $y=e^{-1}\,''u$ is closed under $d$. Intersect the large set $A_u$ with the requirements $y\subseteq\delta$ and $d_z(v)=d(v)$ for all finite $v\subseteq y$. This uses fewer than $a$ decisions. On this intersection,
$$
                           k_z\,''y=e_t^{-1}\,''u\in C_\delta ,
$$
contradicting exclusion. This proves nonreflection even on points chosen externally.

## 3. The exact use of the one list

Under failure, (3) and §2 with $A=C$ imply $C\notin Y_G$ for every $G$. Under success $C$ is the full space and belongs to all the models. Hence membership of just the answer set (2) in any one of the models is equivalent to $W(a,b)$.

This is a statement about external weak reflection. The result about meeting all tests in the displayed models does not establish weak stationarity in the ambient universe. The property of having no reflecting point is absolute here since each individual test on a point is bounded in rank. The statement that every test on the whole of $b$ is met has a different quantifier.

## 4. Why recovering the entire tower is too strong here

The tests (2) depend only on bounded intersections. For each $u$ take $\theta>a$ above $\sup u$ and compute the membership test from $t\cap\theta$. Hence the full list of bounded projections determines $C$. For the particular trace of [Coherence](coherence.md), that full list cannot belong to its chosen $Y$, independently of $W(a,b)$.

Indeed suppose $\vec M=\langle W|\theta:a\le\theta<b\rangle\in Y$. For $W$-almost every $t$, simultaneously for each $\theta\in t$ above or equal to $a$ and every subset $R$ of $\mathcal P_a(\theta)$ coded by an index in $t$ in a fixed $Y$-bijection $w:b\to V_b$,
$$
                t\cap\theta\in R\quad\Longleftrightarrow\quad R\in M_\theta.
$$
Use the default convention if needed. If there is an error, choose the pair of offending indices in $Y$ using the alleged list. Relative normality fixes both, contradicting the definition of the projection. The set of successful points is a member of $D=W\cap Y$.

Use Coherence (1) with this positive set and require the lift $l:X\to Y$ to hit $(w,\vec M,\zeta)$, where $\zeta=\operatorname{Ord}\cap X$. The ordinal $\zeta$ has cardinality $a$ and lies below $b$. Let $h=l|V_a$ have critical point $r$. At $t=h\,''a$ take $\theta=h(\rho)$ for $r\le\rho<a$. The indices in $t$ code precisely $h\,''V_a$ because $w$ was hit. Applying the displayed equivalence to $R=h(R_0)$ shows that the preimage of $\vec M$ is exactly the full lower tower $\langle U^h_\rho:r\le\rho<a\rangle$. Thus that tower belongs to $X$.

It follows that $h(z)\in X$ for every $z\subseteq r$. For $\xi<a$ take $r\le\rho<a$ above $\xi$. Then
$$
            \xi\in h(z)
       \quad\Longleftrightarrow\quad
        \{x\in\mathcal P_r(\rho):\operatorname{otp}(x\cap\xi)\in z\}
                                    \in U^h_\rho.
$$
Evaluate at $h\,''\rho$ to verify this. The right side defines the set in $X$. The same argument with two coordinates recovers $h$ of any binary relation on $r$. But $\zeta=h(\zeta_0)$ where $\zeta_0$ has size $r$ by elementarity. Take a well-order on $r$ of type $\zeta_0$. Its image would be a well-order in $X$ of the actual height of $X$, impossible by transitivity and ZFC. This is the height obstruction of [Lifting §5](../normality/lifting.md) applied just to the bounded projections.

The one-list question in §3 therefore avoids a demand which provably fails for this particular choice of models.
