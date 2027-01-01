> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-selector-lists/capture.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 7 links remapped. Not peer reviewed.

# Normality on generic lists of external selectors

This uses [the fixed source and target](../normality/lifting.md) and the extension argument of [prediction §5](../normality/prediction.md). The statements are in the recovered ZFC universe. They give a large family of external lists for which the answers to **all** the selectors can be specified freely. They also locate a joint extension problem for arbitrary lists.

## 1. A fixed map and arbitrary answers

Fix one map $j:X\to Y$ of [lifting §1](../normality/lifting.md). Thus $X,Y$ are transitive ZFC models of sizes $a,b$, closed under ambient sequences of lengths below $a,b$ respectively, and contain $V_a,V_b$ respectively and their endpoints. We have $r=\operatorname{crit}(j)$, $j(r)=a$, $j(a)=b$. Write $h=j|V_a$, $S=j\,''a$, and
$$
 I=\{x\subseteq a:\operatorname{otp}(x)=r\},\qquad
 U_0=\{A\subseteq I:A\in X,\ S\in j(A)\}.
$$
The domain $I$ is correct in $X$ by regularity. In the ambient extension conclusions assume $a$ supercompact as supplied by the unbounded $\Phi$ witnesses in [prediction §5](../normality/prediction.md).

A list $L$ gives $L(i,x)\in x$ for $i<a,x\in I$. Basic open sets prescribe the values at fewer than $a$ pairs. A set is comeager here if it includes the intersection of at most $a$ dense open sets. Such intersections are dense, by union of compatible partial assignments in a recursion of length $a$.

**Theorem.** There is a comeager family $\mathcal G$ of lists such that for every $L\in\mathcal G$ one fixed transitive ZFC model $X[L]$ of size $a$ contains $X$ as a subclass and contains $L$ as an element. For every prescribed $d:a\to a$ there is an elementary extension
$$
                     j_d:X[L]\longrightarrow Y_d
$$
of $j$ into a transitive ZFC model of size $b$ containing $V_b$, with
$$
                   j_d(L)(h(i),S)=h(d(i))\qquad(i<a).             \tag{1}
$$
Its seed ultrafilter on the predicates of $X[L]$ extends $U_0$ and is normal on every selector in $X[L]$. There is a fine $r$-complete ultrafilter $U_d$ on the entire ambient power set of $I$ extending those decisions. In particular
$$
                     \{x\in I:L(i,x)=d(i)\}\in U_d
                       \qquad (i<a).                             \tag{2}
$$
The original $j$, its critical point, the old ultrafilter and the chosen list are all fixed as $d$ varies.

**Proof.** In $X$ take $P$ to consist of partial lists with fewer than $a$ entries, ordered by extension. This is the actual set of all such partial lists by short sequence closure. Define $\mathcal G$ by meeting all the dense sets of $P$ in $X$. Each gives a dense open union of basic open sets and there are at most $a$ of them. Thus $L\in\mathcal G$ gives an $X$-generic filter $g$ of all conditions included in $L$. The resulting $X[g]=X[L]$ has size $a$ by counting names. It is closed under shorter ambient sequences by collecting corresponding sequences of names in $X$.

In $Y$ the forcing $j(P)$ consists of partial lists on $b\times j(I)$, each of size less than $b$. This is again the actual poset by closure. Form the master
$$
                              q=\bigcup_{p\in g}j(p).
$$
The conditions are compatible by directedness. There are at most $a$ conditions in this union, each of size less than $b$, so $q\in j(P)$ by regularity and closure. For every $p\in g$ there is some $\gamma<a$ such that every second coordinate occurring in $p$ is a subset of $\gamma$, by regularity of $a$. Thus every second coordinate in $j(p)$ is contained in $h(\gamma)$. Since $h(\gamma)\in S$, **no coordinate of $q$ has second component $S$**.

Now $S\in j(I)$, as $S$ is a bounded subset of $b$ of order type $a$. Adjoin the $a$ assignments (1) to $q$. Their arguments are distinct, their values are in $S$, and the combined condition belongs to $j(P)$ by closure of $Y$. Meet all the dense sets in $Y$ below this condition by a descending construction of length $b$. The resulting target generic $G_d$ contains $j\,''g$. Ordinary evaluation gives the lift into $Y_d=Y[G_d]$. This proves (1).

The seed proof gives (2), fineness, normality on the indicated model and $r$-completeness, including for shorter ambient lists of its predicates by closure. The factor and extension argument of [prediction §5](../normality/prediction.md) applies to $X[L],Y_d,j_d$ without changes. In particular $X[L]$ is still closed under sequences shorter than $a$, $Y_d$ contains $V_b$, and $j_d$ has the old open restriction $h$. This gives the claimed extension to all ambient predicates. $\square$

**Simultaneous prediction.** At any one of the stationary choices of $r$ in [prediction §1](../normality/prediction.md), the comeager family above depends on $X,a,r$ alone. Consequently, keeping the same $L\in\mathcal G$, one can prescribe (2), any answer pattern $D\subseteq a$ on the fixed old list of measure queries there, and any $w\in H_{a^+}$ to belong to the ultrapower of $X[L]$ by its seed ultrafilter. First choose the old map for the pattern and a second pattern coding $w$. Then apply §1 to that map. Both old patterns are retained. In the new ultrapower, the identity seed still enumerates the pointwise image of $a$, by normality on the enlarged model. The old second list evaluated on those indices therefore recovers the same well-founded code, as in [prediction §3](../normality/prediction.md). This does not presume that $w$ belongs to the source.

## 2. Splitting an arbitrary list

Fix in $V_a$ an abelian group on $r$ with identity $0$, obtained for instance from finite subsets of $r$ under symmetric difference. For $x\in I$ transport the operation to $x$ by its increasing enumeration. Add or subtract lists using these operations pointwise. Denote the identity list by $O$, so $O(i,x)=\min x$. All the operation rules are definable in $X$.

**Proposition.** Given any external list $F$ and any finite $n\ge 2$, there are lists
$$
                         F=L_0+\cdots+L_{n-1}
$$
such that every proper subfamily of the $L_k$ is jointly generic over $X$ for the corresponding product of partial-list forcings. Consequently on each proper subfamily every prescription of answers is simultaneously achievable by a single fine $r$-complete ultrafilter extending $U_0$, normal even on the selectors of the corresponding joint generic extension.

Choose the first $n-1$ lists freely and solve the equation for the last. The map from the space of free lists to any $n-1$ listed coordinates is a homeomorphism. For an omitted free list, its inverse solves the same equation using the supplied coordinates and the external $F$. Thus the finitely many joint genericity requirements pull back to comeager sets with dense intersection. Smaller subfamilies are generic by projection. Apply §1 to a product, or interleave the finitely many rows by a bijection between their index set and $a$ in $X$.

There is an exact test for the missing compatibility. Let $C$ consist of the fine $r$-complete ultrafilters on all the ambient subsets of $I$ extending $U_0$. Say that a measure handles a list when it makes each selector constant modulo the measure. For fixed $F$ and $n$ there are **two fixed decompositions** as above such that for every $U\in C$ the following are equivalent.

* $U$ handles $F$.
* In at least one of the two decompositions, $U$ handles all $n$ component lists.

For the reverse direction fix an index $i$ and the constants selected at that index for the $n$ component lists. In $X$ use the selector that, when all these constants belong to $x$, returns their sum in the group on $x$. Use $\min x$ elsewhere. It is constant modulo $U_0$ by old normality. On a large set it agrees with $F(i,x)$, as required.

For the forward direction construct the decompositions independently of $U$. Use two copies of the free $(n-1)$-tuple. Enumerate the at most $a$ dense open requirements on each copy in the free coordinates from the preceding proof. Use **bounded squares** so each intermediate assignment is a basic open condition.

Index the rows by $a$ and enumerate $I$ by $a$. Keep a common square of side $\gamma<a$ entirely assigned in both copies. Meet the next requirement for one copy using a basic extension. Choose a strictly larger square containing its support, fill all remaining entries of the enlarged square for this copy arbitrarily and all newly added entries of the other copy by identity values. Alternate copies, taking unions at limits and meeting all requirements in both. The intervals of **column indices** added on the steps for each copy give two complementary subsets of $I$. Now let $U\in C$ handle $F$. One of the two subsets is in $U$. On those columns, for the other copy and each fixed row $i$, every free list agrees with $O$ except possibly on an initial segment of columns. Such a segment is $U$-null. Indeed any family of fewer than $a$ members of $I$ has union bounded below $a$, and fineness excludes this family. Thus every free list of the other copy agrees with $O$ modulo $U$ on each row. The solved last list agrees with $F$ modulo $U$ on each row. This proves the forward direction.

The equivalence concerns handling the component lists. It makes no claim of joint genericity on the whole tuple, or of extending every decision on each of the separate generic models. For example, if $F=O$, prescribing incompatible constants for the components is impossible despite the freedom on every proper subfamily. The arbitrary-list problem therefore survives as a problem of finding a common measure, already for two separately generic lists.
