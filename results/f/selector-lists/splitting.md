> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-selector-lists/splitting.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Simultaneously splitting every selector list

Work in the recovered ZFC universe with a fixed $j:X\to Y$ as in [capture §1](capture.md). Thus $a<b$ are inaccessible, $a$ is supercompact, the two transitive ZFC models have sizes $a,b$ and are closed under shorter ambient sequences, and $j$ sends $r\mapsto a\mapsto b$ with critical point $r$. Write
$$
 h=j|V_a,\quad I=\{x\subseteq a:\operatorname{otp}(x)=r\},\quad S=j\,''a,
 \quad U_0=\{A\in X:A\subseteq I,\ S\in j(A)\}.
$$
A list is a function $F$ on $a\times I$ with $F(t,x)\in x$. Its rows are selectors. An ultrafilter handles a selector if it makes it constant almost everywhere. Write $\mathcal L$ for **all** ambient lists. We have $|I|=a$ by inaccessibility and $|\mathcal L|=2^a$.

## 1. The theorem

There are lists $L_{F,0},L_{F,1}$ for every $F\in\mathcal L$ with
$$
                      F=L_{F,0}+L_{F,1}.                         \tag{1}
$$
Addition is pointwise in an abelian group on $r$, transported to $x$ by its increasing enumeration as in [capture §2](capture.md). The group belongs to $V_a$ and has identity $0$.

Choose any set $D$ of labels $(F,k)$ containing at most one label per $F$. For **any** function $c:D\times a\to a$ there is one fine $r$-complete ultrafilter $U_D$ on the full ambient power set of $I$ such that

* $U_D$ extends $U_0$ and $\{x:L_\ell(t,x)=c(\ell,t)\}\in U_D$ for every $\ell\in D$ and $t<a$.
* $U_D$ handles every selector in $X_A=X[\vec L_A]$ for **every** $A\subseteq D$ of size $<a$. Here $\vec L_A$ is a tuple of the indicated lists in any enumeration of length $<a$, jointly generic over $X$ for partial lists.
* With $c$ fixed on all labels, one can choose these measures for all $D$ so that they give the same decisions on $X_A$ whenever $A\subseteq D\cap D'$ is small.

This includes choices of $2^a$ lists. In contrast with choosing a measure for each list, the same measure works on the entire chosen side. The coherence in the last assertion concerns shared labels. A predicate belonging to two different models with incompatible supports need not receive the same decision.

We prove a version for any cardinal $2\le\nu<r$. For every $F$ use $\nu$ components, requiring $D$ to omit at least one per $F$. Replace addition by a function $T:r^\nu\to r$ bijective in each variable separately, transported to $x$ as before. For finite $\nu$ use the sum. For infinite $\nu$ choose one representative $w$ of each class modulo finite change, using the zero vector in its class, and set
$$
              T(v)=\sum_{\xi:\,v(\xi)\ne w(\xi)}(v(\xi)-w(\xi)).
$$
Here $w$ is the representative of the class of $v$. Changing one coordinate keeps $w$ fixed, so this works and $T\in V_a$. We call sets of labels omitting a component per list admissible.

## 2. Joint genericity on all small admissible sets

For $\gamma<a$ let $P_\gamma$ consist of partial assignments on $\gamma\times a\times I$ of size $<a$, with values in the indicated $x$, ordered by extension. This is the actual poset in $X$. Enumerate all pairs $(\gamma,E)$ with $E\in X$ dense open in $P_\gamma$ in length $a$. Fix an enumeration of the cells $a\times I$ in length $a$.

View the original lists $F$ as branches, using the cell enumeration. At stage $\beta<a$ there are fewer than $a$ stems $F\restriction\beta$, since each of the $\beta$ values has $r$ possibilities. For each of the first $\beta$ requirements $(\gamma,E)$, process every injective $\gamma$-tuple of pairs
$$
                         (\text{stem}, k),\qquad k<\nu,
$$
omitting at least one $k$ for each stem. This gives fewer than $a$ tasks by strong inaccessibility. Keep a common initial segment of cells filled for all components of all branches, satisfying their equations.

For one task, suppose that segment has length $\eta<a$. We can append a common block for the selected pairs so the selected tuple meets $E$ **regardless of its history on the first $\eta$ cells**. Indeed there are fewer than $a$ possible histories. Start with an empty suffix. For each history in turn, put that history before the suffix constructed so far and extend the resulting condition into $E$. Retain the new suffix, filling gaps out to a longer bounded initial segment. Earlier successes persist by openness. Use unions at limits. Every condition used belongs to $X$ by closure, and the final block still has length $<a$.

Give each selected pair that block, identically for all branches extending its stem. On each branch independently fill the other components on the block, solving for one omitted component using the original $F$ there. This is possible by the bijection property. Extend by at least one cell per stage, and take unions at limits.

Any enumeration of fewer than $a$ distinct admissible labels eventually has different stems for every pair of distinct original lists it mentions, by regularity. From then on all its dense requirements are met. This proves joint genericity. Reindexings between two enumerations are in $V_a$, so the resulting model $X_A$ is independent of the enumeration. It has size $a$ and is closed under shorter sequences by the name argument in [capture](capture.md).

## 3. One master condition for all the small supports

We want the lift on $X_B$ to extend that on $X_A$ for $A\subseteq B$ small and admissible. The index sets may have size at least $r$, so transporting just the individual labels is insufficient.

Use the [extender of §2 here][F] to obtain $i:V\to M$ with $i|V_a=h$. We use only its action on sets. For each small admissible $A$ choose an enumeration without repeats $e_A:\gamma_A\to A$, $\gamma_A<a$, and take $\vec L_A$ in this order. Put
$$
                        K=\bigcup_A i(A).
$$
There are at most $2^a$ supports, and each $i(A)$ has an enumeration of length $h(\gamma_A)<b$. Hence $|K|<b$. Externally relabel $K$ by a bijection $\pi:K\to\lambda$ with $\lambda<b$. Each map
$$
                  u_A=\pi\circ i(e_A):h(\gamma_A)\longrightarrow\lambda
$$
is in $V_b\subseteq Y$. For $A\subseteq B$ the source inclusion in enumeration coordinates is $d_{AB}=e_B^{-1}e_A\in V_a$, so $u_B\circ j(d_{AB})=u_A$. And $i(A)\cap i(B)=i(A\cap B)$ even when the union is inadmissible.

In $Y$ take the partial assignment forcing on $\lambda\times b\times j(I)$ with conditions of size $<b$. For each $A$ let $g_A$ be the filter of conditions contained in $\vec L_A$. Reindex the conditions $j(p)$ for $p\in g_A$ by $u_A$, and take the union of these conditions over all $A$. They agree on overlaps. Indeed for $C=A\cap B$, restriction of any $p\in g_A$ to the coordinates for $C$, pulled back by $d_{CA}$, belongs to $g_C$. The transported restrictions therefore agree wherever both defined, since $j\,''g_C$ is directed. This checks the extra indices in the intersection too.

The union is a condition by $2^a<b$, regularity and closure of $Y$. Every $p$ used only columns $x\subseteq\eta$ for some $\eta<a$, so no transported condition uses column $S$. For the fixed global prescription $c$ add
$$
                  (\pi(i(\ell)), h(t), S)\longmapsto h(c(\ell,t))
$$
for every label $\ell$ and $t<a$. These are fewer than $b$ compatible entries with values in $S$. Meet the dense sets in $Y$ below this condition in a recursion of length $b$.

Project this generic by $u_A$ to get a $Y$-generic $G_A$ for $j(P_{\gamma_A})$, containing $j\,''g_A$. Projection works since any extension on the selected coordinates can be combined with the old condition off them. By the forcing theorem there is an elementary lift
$$
                j_A:X_A\longrightarrow Y[G_A],\qquad
                j_A(\dot z^{g_A})=j(\dot z)^{G_A}.
$$
For $A\subseteq B$, the projections agree via $j(d_{AB})$. Translating names by the corresponding coordinate inclusion in $X$ and then applying $j$ shows $j_B|X_A=j_A$. This is agreement of values. We do not claim elementarity into the extension by the entire target product.

## 4. Passing to a whole side

For every small admissible $A$, the seed $S$ gives decisions on $X_A$ normal for all its selectors. These extend the old decisions, and give the prescribed values by the entries just added. They extend to a full fine $r$-complete ultrafilter $U_A^*$ by [prediction §5](../normality/prediction.md). Its hypotheses hold since $j_A|V_a=h$, the source has short sequence closure and the transitive target contains $V_b$. Only the decisions on $X_A$ are required to cohere.

Given admissible $D$, take a fine $a$-complete measure $W$ on $\mathcal P_a(D)$ by supercompactness of $a$ (a principal one suffices for small $D$). Set
$$
               U_D=\{Z\subseteq I:\{A\in\mathcal P_a(D):Z\in U_A^*\}\in W\}.
$$
This is a fine $r$-complete ultrafilter by the two completeness bounds. For fixed small $B\subseteq D$, almost every $A$ contains $B$. The decisions there agree with the seed decisions on $X_B$, so $U_D$ retains every one of them, proving §1.

In particular
$$
              \mathcal B_D=\bigcup_{A\in\mathcal P_a(D)}
                              \big(\mathcal P(I)\cap X_A\big)
$$
is a Boolean algebra closed under unions of length $<a$, by directedness and short sequence closure. When $|D|=2^a$ it has size $2^a$. The sets where the zeroth row of a component equals $\min x$ are pairwise distinct, since a dense requirement on two coordinates forces a difference at some fresh column.

## 5. An exact two-side criterion for hugeness at this target

Use $\nu=2$ and $D_k=\mathcal L\times\{k\}$, writing $\mathcal B_k=\mathcal B_{D_k}$. A normal fine $r$-complete ultrafilter on $I$ extending $U_0$ exists if and only if **there are** ultrafilters $V_k$ on $\mathcal B_k$ extending $U_0$, each handling all its own component rows, with
$$
                   B_0\in V_0,\quad B_1\in V_1
                      \quad\Longrightarrow\quad B_0\cap B_1\ne\varnothing.     \tag{2}
$$
One may additionally require $r$-completeness and normality for all selectors of all the small models on the respective side. Theorem 1 supplies each side separately, even with those stronger requirements. The quantifier in (2) allows **any** such pair, without requiring a particular lifting construction.

Necessity follows by restriction. Conversely (2) gives the finite intersection property for $V_0\cup V_1$, so extend it to an ordinary ultrafilter $U$ on $I$. For any selector $f$, take $F$ repeating it and the two selected values $\alpha,\beta$ of the zeroth component rows. In $X$ use the selector that adds $\alpha,\beta$ in the group on $x$ when both belong to $x$, and returns $\min x$ otherwise. This is constant modulo $U_0$. It agrees with $f$ on the intersection of the two selected fibers, hence $U$ handles $f$.

The old decisions give fineness and ensure $\{x:\gamma\subseteq x\}\in U$ for all $\gamma<r$. Thus any map $I\to\gamma$ agrees almost everywhere with a selector, so is constant almost everywhere. This proves $r$-completeness, by choosing a failed index in any putative counterexample to completeness. We have obtained full normality.

If the requirement to extend $U_0$ is dropped and both sides are required to be fine, $r$-complete and normal for the selectors in their small models, (2) similarly characterizes existence of **some** huge measure with critical point $r$ and target $a$. The same proof uses the common trace on $X$, which is common by (2). For the classical measure characterization, in the ultrapower $v$ the identity seed equals $v\,''a$ by fineness and normality, and has order type $v(r)$, so $v(r)=a$. The seed enumerates the indices needed to evaluate the image of any $a$-sequence of representatives, giving closure under $a$-sequences. Conversely an embedding with this closure and $v(r)=a$ supplies the seed.

For side measures constructed with the common target generic of §3, sets witnessing a failure of (2) must have supports whose union contains a complete pair for some $F$. Otherwise the seed measure on the joint support would contain both. This localizes what is missing but does not establish (2).

## 6. Why coherence on shared supports alone is insufficient

Consider the identity list $O(t,x)=\min x$. Use $\nu=\omega$, and prescribe at row zero the answer $1$ for its first component and $0$ for each remaining component. By §§1–4 every admissible family still has a full fine $r$-complete extension, with coherent decisions on shared supports. Even the union of the seed decisions for **finite** subsets of this particular block has the finite intersection property. There is an ordinary ultrafilter extending it.

No countably complete ultrafilter extending these finite-support decisions exists. Intersect the countably many selected fibers with the old large set of $x$ containing $0,1$. The increasing enumeration then fixes $0,1$. The vector with just one $1$ has $T$-value $1$, contradicting $O(0,x)=0$. For two components the analogous bad prescription already gives disjoint fibers after restricting to that old large set.

Thus coherence on common supports does not by itself give an amalgamation theorem. The example rules out arbitrary prescriptions, leaving open the existence of **some** compatible choices. Neither this obstruction nor the splitting theorem decides the lower bound from F.

[F]: ../rank-and-extensions/factor.md
