> **Provenance.** Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/F-and-Friedman.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: a naming remark added to this header. Naming: the letter F in this note is the two-board principle of moving-extender-observations.md, not Full-Domain Triples. Not peer reviewed.

# The original F has Friedman's upper and lower bounds

26 December 2026 · Proof draft · This concerns the original two boards, with a single return.

## Result

Let $S_k$ assert the existence of a $k$-subtle cardinal. Distinguish the single assertion $S=\forall k\ge1\, S_k$ from the theory $T=\mathsf{ZFC}+\{S_k:k=1,2,\ldots\}$, with one axiom per standard positive integer.

For the original $F$ I get, over ZFC,
$$
S\ \Longrightarrow\ F\ \Longrightarrow\ C\ \Longrightarrow\ \operatorname{Con}(T).
$$
Here $C$ is a simpler one-board statement below. More precisely, a $4n$-ineffable cardinal suffices for the $n$th instance of $F$, so $S_{4n+1}$ suffices. The new part is the upper bound.

Friedman's finite Proposition B has the same outer bounds, by his Theorems 4.18 and 5.91. This comparison proves neither equivalence to B nor strict separation. It removes the earlier motivation for locating $F$ at a higher consistency level. The stronger crossing principle $F_\times$ has a requirement that prevents using the shortcut verbatim.

## The finite rules

A board is a finite linearly ordered set with a bit at each point and a downward closed family of subsets called faces containing every singleton. An $r$-row is an ordered tuple drawn from one face, with repetitions allowed. Write $h(a)=\max a$.

Fix $1\le r,t\le n$. Let $P$ be any set of order patterns with ties and bits on $r+t(r+1)$ entries. In increasing order of height put
$$
f(a)=\min\left(\{h(a)\}\cup
\{(b_1)_1:\ b_1,\ldots,b_t\text{ qualify at }a\}\right).
$$
The rows $b_1,\ldots,b_t$ qualify when each has height strictly below $h(a)$ and
$$
\operatorname{pat}(a,b_1,\ldots,b_t,f(b_1),\ldots,f(b_t))\in P.
$$
Each choice of $r,t,P$ gives its own search. A copy is a strictly increasing map defined on an initial segment, preserving bits, sending faces to faces, and satisfying $u(f(a))=f(u(a))$ for every such search and every row in its domain.

**$F$.** For every $n\ge2$ find two boards $X,Y$ with labels in a common linear order satisfying the following.

1. They agree below $d$, including positions, bits and faces. At $d$ the bits are $0$ on $X$ and $1$ on $Y$. A copy $g:Y\to X$ fixes the common prefix and $g(d)>\max Y$.
2. There are $p_0<\cdots<p_n<d$ with $\{p_0,\ldots,p_{n-1}\}$ a face of $X$. Copies $s_i:X_{<p_n}\to Y$ for $0\le i<n$ fix all points below $p_i$ and take $p_i$ to $p_{i+1}$. Require $s_i s_j=s_{j+1}s_i$ wherever both sides are defined for $i\le j<n-1$.
3. For some $p_0<q<p_1$ we have $s_0^n(q)=d$, using the common labels.

**$C$.** For every $n\ge2$ find one uncolored board with $p_0<\cdots<p_n$ and $\{p_0,\ldots,p_{n-1}\}$ a face. For each $i<n$ there must be a copy from the part below $p_n$ into the board fixing everything below $p_i$ and taking
$$
p_j\longmapsto p_{j+\mathbf 1_{j\ge i}}\qquad (0\le j<n).
$$
Ignore bits everywhere in the search and copy rules. There are no composition equations in $C$.

Both are single $\Pi^0_2$ sentences. A finite witness lists the points, faces, bits where applicable, maps and distinguished points. All possible pattern sets can be checked by bounded enumeration on finite codes. The size of that enumeration can be enormous.

## Why the lower bound already holds for C

In $F$, the shifts have the displayed action on the marked points. For $i<j<n$, apply $s_i s_{j-1}=s_j s_i$ at $p_{j-1}$ and induct on $j$. Both sides are defined by the previous step. Thus $g s_i$ give $C$ on $X$, since $g$ fixes every $p_j$ and an uncolored search is a bit-insensitive one.

In $C$ let $E=\{p_0,\ldots,p_n\}$. The $n$ copies and the identity take the initial face to all one-point deletions of $E$. Thus $E^r$ consists of rows for $r\le n$. Slide an occupied slot into an adjacent vacancy, carrying all repetitions together. The two rows are images of one row under the two maps omitting the neighboring slots. The preimage row contains the lower slot $p_i$. If either image reply is below the row minimum, its preimage is below the preimage minimum, hence below $p_i$, and both maps fix it. All placements of a given order type are connected by slides. This proves regressive regularity.

For Friedman's Lemma 5.3 take a rule in $\mathrm{BEF}(r+1,r)$ with $k$ lower witness rows and a requested set size $p$. Use $n\ge\max(2,p,r,k+1)$ and $t=k+1$. The first lower row nominates $z$ through its first entry. Its answer and other entries are ignored. Every field element $z<h(a)$ is available by the constant row. The remaining $k$ lower rows and their answers realize the rule's comparisons. For $z<h(a)$ the witness bound is exactly $h(a)$. Induction identifies the recursion with $\mathrm{Df}(B;A)$ on the finite closed domain $A$ of all $r$-rows numbered in order. Take any $p$ points of $E$.

This gives the conclusion of Lemma 5.3. I use the remainder of Friedman's Part 5, beginning with the elementary Lemma 5.4 and the use of 5.3 in 5.5, through Lemmas 5.84 and 5.90, for the consistency conclusion of Theorem 5.91. I am using ZFC as the base theory.

## New upper proof for F

The idea is to finish a finite board $W$ with marked pairs before choosing the actual zero at the disagreement. That zero can be an isolated vertex of the face family. It still participates as a possible lower witness for rows anywhere above it. We need an argument that protects all those searches.

### 1. Prepare the possible insertions

Let $\lambda$ be $4n$-ineffable in the usual tuple sense. It is strongly inaccessible. Give $\lambda$ a bit coloring with both colors stationary, for instance by distinguishing cofinality $\omega$ from its complement. Compute all the searches on this order with every finite subset allowed. Their values are defined by transfinite recursion on height. For each nondefault value choose one attaining list of lower rows, using the least such list in lexicographic order. Use a fixed dummy tuple for default cases.

For each color separately, restrict to a stationary set on which, simultaneously for every search, the constant row $(w,\ldots,w)$ has fixed default status and, in every nondefault case, the very same list of attaining witness rows. Indeed there are only finitely many searches. First decide the finitely many flags on a stationary subset. Every witness coordinate is strictly below $w$, so successive applications of Fodor's lemma make them constant on a stationary subset. Write $Z_0,Z_1$ for the resulting sets. Let $D$ be the finite collection of all these fixed witness coordinates for both colors.

### 2. Choose the marked pairs

Use the structure on $\lambda$ naming the order, bits, each full answer function, the coordinates of the witness functions and constants for $D$. There is a stationary set $H$ such that two increasing tuples from $H$ of equal length at most $4n$ have the same type over any finite list of ordinal parameters below both first entries.

For clarity, code a formula together with its tuple of ordinal parameters by an ordinal below $\lambda$. On a club of closure points, all codes for parameters below a point lie below that point. On each increasing $4n$-tuple take the subset of its minimum coding true instances on initial subtuples with parameters below the minimum. Use $4n$-ineffability and intersect the homogeneous stationary set with the coding club. Agreement by restriction to the smaller minimum, padding on the right, gives the assertion.

The points of $H$ have one common color. Call it one, interchanging the two colors globally if necessary. A global flip just permutes the family of pattern sets, including the corresponding chosen witnesses. Let $Z$ be the stationary set from step 1 of the opposite color, now called zero.

Choose $2n$ increasing pairs
$$
p_0<q_0<p_1<q_1<\cdots<p_{2n-1}<q_{2n-1}
$$
from $H$ above all members of $D$, with $q_n$ a limit point of $Z$. This is possible since the limit points form a club. Indices greater than $n$ are auxiliary.

### 3. Partial substitutions

For $n\le a\le 2n$ let $E_a$ consist of all term values using the first $a$ pairs and the named constants. On $E_{2n-1}$ let $\sigma_i$ skip pair $i$ for $i<n$. Replace each pair $j$ by pair $j+\mathbf 1_{j\ge i}$ in a term, leaving constants alone.

Indiscernibility of the lists of $2(2n-1)$ generators makes substitution well defined, strictly increasing and preserving every named function on its domain. It sends $E_a$ into $E_{a+1}$ for $a<2n$. It fixes any value $x<p_i$ in its domain. For that assertion use the equation of the term to $x$, with $x$ and the unchanged earlier generators as low parameters for the suffix. On $E_{2n-2}$ two substitutions have room to compose and obey $\sigma_i\sigma_j=\sigma_{j+1}\sigma_i$ for $i\le j<n-1$ by the index identity.

### 4. Build the finite board W

Start with the face $\{p_0,\ldots,p_{n-1}\}$, the singleton $\{q_0\}$ and the supports of all the fixed lower rows from step 1. For each row on each such face and each nondefault search, add the separate supports of its chosen lower witness rows as faces. Repeat downwards. The face maxima strictly decrease and branching is finite, so these trees are finite. All vertices used belong to $E_n$ by term closure.

Close under subsets and images by the $\sigma_i$ of faces entirely below $p_n$. A strict step from $[p_j,p_{j+1})$ lands at or above $p_{j+1}$, since the shift either fixes the point or moves $p_j$ to $p_{j+1}$. Points below $p_0$ stay fixed. Thus a path of one vertex has at most $n$ strict steps. A fixed step needs no new generators. After $l$ strict steps a vertex belongs to $E_{n+l}$. Consequently every vertex still below $p_n$ belongs to $E_{2n-1}$, and one below $p_{n-1}$ belongs to $E_{2n-2}$. This both justifies the domains used in the closure and proves finiteness, since there are finitely many maps. A two-step equation whose intermediate inputs stay below $p_n$ starts below $p_{n-1}$, so both compositions have the required room.

Let $W$ consist of these vertices and faces. It contains $p_n$ and $q_n$ by the shifts. Every row on an image face still has attaining witnesses whenever its ambient answer is nondefault. Carry along the witnesses for the preimage row. Their vertices are below its height, so they travel under the same substitution, and the named answer and witness functions are preserved. Taking a subface does not remove the separate lower faces already included for its rows. Thus every retained row has the necessary witnesses.

Recomputing on $W$ now gives exactly the ambient answers. Induct on height. A better offer would be a legal ambient offer by correctness of the lower answers. Every nondefault ambient minimum is attained by retained rows. Hence the restricted shifts preserve the actual finite searches.

### 5. Insert the disagreement

Only now choose
$$
w\in Z,\qquad \max(W\cap q_n)<w<q_n.
$$
This is possible because $W$ is finite and $q_n$ was chosen to be a limit point of $Z$.

Take $X$ to be $W$ with $w$ added, allowing only the singleton as a new nonempty face. All nondefault minima on the new constant rows have their witnesses by step 1 and the starting faces of step 4. All old rows keep their witnesses. Induction on height again gives the exact ambient answers on $X$. This is why even the new offers involving $w$ cannot lower an old answer.

For $Y$ take a relabeled copy of $W$. Fix the labels below $q_n$, give $q_n$ the label $d=w$, and put the remaining tail in fresh ordered positions between $w$ and $q_n$ in the common order. Denote the relabeling by $e$. Let $g$ undo $e$ and include $W$ into $X$. This is a copy by exactness of both boards, fixes the common prefix and takes $d$ past all of $Y$. The bits at $d$ are zero on $X$ and one on $Y$.

Finally put $s_i=e\sigma_i$ on $X_{<p_n}=W_{<p_n}$. Intermediate values below $p_n$ keep their labels, so the copying equations hold. Taking $q=q_0$ gives $s_0^n(q)=e(q_n)=d$. This proves $F$ at size $n$.

## What changed

The zero on $X$ can be chosen after all other images and witnesses are known. No axiom of $F$ forces that zero to lie in a face with a different point. In $F_\times$ the target must contain a face including the disagreement and its returned mark together. The proof here does not cover that situation.

Faces serve a concrete purpose. If all pairs were allowed, the search looking for an intermediate position in a pair would detect a gap opened by a shift between $p_i$ and its immediate predecessor, whenever the predecessor exists. Already $p_1$ has a predecessor in the finite board. This prevents the naive simplification to unrestricted tuples.

## Sources and status

* Harvey M. Friedman, [*Finite functions and the necessary use of large cardinals*](https://arxiv.org/pdf/math/9811187), especially Proposition B, Theorems 2.1–2.3, 4.18, Lemma 5.3 and Theorem 5.91.
* Thomas Jech, [*Stationary Sets*](https://personal.science.psu.edu/txj1/preprints/stat.pdf), on pressing down.
* [Original formulation of F](moving-extender-observations.md) and [stronger crossing problem](crossing-extender-returns.md).

The upper construction and reduction to Lemma 5.3 are proof drafts for review. No claim of formal verification or historical priority is intended.
