> **Provenance.** Imported 2026-12-31. Source: branch cardinals/three-finite-principles, commit 2672c96423a6, path jobs/2026-12-31-three-finite-principles/README.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 11 links remapped. Not peer reviewed.

# Three finite principles worth presenting

31 December 2026 · Selection for simplicity, substantial claimed lower bounds and apparent novelty

I would lead with D for simplicity, then F for strength, then Conflicting Trees for its particularly distinctive combinatorics. Each is $\Pi^0_2$. These are proposed paper bounds. $\mathrm{RFN}_\Gamma(T)$ means uniform arithmetic reflection for $T$ on formulas in $\Gamma$. The lower bounds below are consequences over PA. The upper bounds are sufficient hypotheses over ZFC. Neither direction identifies the exact strength.

## 1. D · Deletion

For each $r\ge1$ choose $N\ge1$ and $S_y\subseteq[0,y)$ for $0\le y\le N$. Row $y$ lists $S_y$ in increasing order, then $y$, then repeats the least natural number outside $S_y$ forever. Let $yx$ be entry $x$, counting from zero. Require
$$
y(xz)=(yx)(yz)\quad\text{for all }x,z<|S_y|.
$$
Start with $I_0=[1,N]$. Require $I_r\ne\varnothing$, where
$$
I_{i+1}=\{k\in I_i:\ \forall a\in[0,k]\ \exists y\in I_i\
 (|S_y|=k\ \land\ S_y\cap[0,k]=[0,a))\}.
$$
All intervals are integer intervals. Delete indices simultaneously and keep the table fixed. The empty trace requires a witness with $y\ge 2k+1$, so every fixed table eventually empties.

For example, at $N=10$ take $S_y=[0,y)$ except for $S_3=\{2\}$, $S_7=\{4,5,6\}$, $S_8=\{0,5,6\}$, $S_9=\{0,1,6\}$ and $S_{10}=\{0,1,2\}$. The successive sets are $\{1,3\}$, $\{1\}$ and $\varnothing$.

**Lower.** Let $S$ be ZFC plus a separate axiom for each standard $d\ge1$ asserting at least $d$ supercompacts. The [new draft](../../supercompact/increasing-lists-lower-bound/README.md) claims $\mathrm{RFN}_{\Pi^0_2}(S)$ and even permits the [additional rank scheme, §1 clauses 1 and 2](../../supercompact/increasing-lists-lower-bound/choice.md). The distinction from a single axiom of infinitely many supercompacts matters. A row is uniquely named by its endpoint. The draft uses this to order comparison maps and recover Choice by one collapse. This relies on the earlier interpretation and its arithmetic proof transformation. D implies UNF. The reverse and transfer of this stronger bound to bare UNF remain open.

**Upper.** [One Vopěnka cardinal](../../unf/increasing-lists/README.md).

## 2. F · Full-Domain Triples in words

For each $k\ge1$ choose $N\ge1$ and $N$ words $w_i$ indexed by $i<N$, of length at most $N$ over $[0,N)$. Each acts as a partial function on zero-based positions. Require
$$
w_i\circ w_j=w_{w_i(j)}\circ w_i\quad(i,j<N),\qquad
\delta^3=\varnothing,\quad\delta(i)=w_i(i).
$$
An undefined subscript denotes the identity on $[0,N)$. Partial equality includes domains. Select rows of at least $k$ distinct lengths such that

* every letter of a shorter selected row is below the length of every longer selected row,
* for every three selected lengths $a<b<c$ some selected row of length $c$ sends $a\mapsto b\mapsto c$.

The last row must act everywhere below $c$. Example in row order, with the empty word first, is $(\epsilon,4444,6666,454566,0000,020266,010144,0123456)$. Select indices $0,4,3$ to realize $0\mapsto4\mapsto6$. The [equivalence over PA](../../f/words-and-cuts/README.md) uses one spare length or mark each way.

**Lower.** The [draft](../../f/columns-and-reflection/README.md) claims $\mathrm{RFN}_{\Sigma^0_1}(T_*)$, in particular for ZFC with a proper class of extendibles and a proper class of super almost huge cardinals. The latter have almost-huge embeddings with arbitrarily high critical images. The [Lean checkpoint](../../../lean/cardinals/MAHLO.md) for original F reaches a diagonal Mahlo iteration.

**Upper.** [One almost 2-huge cardinal](../../f/exact-structural-reflection/F-almost-2-huge-upper.md) suffices. Section 7 gives a sharper rank hypothesis. Both a proof from one huge and reflection for ZFC with one huge are open.

## 3. Conflicting Trees · Replay Windows

For every $d,k\ge1$ choose $n\ge1$, put $m=2^n$ and $A=[0,m^2)$. A tree is a finite prefix-closed subset of $A^{<\omega}$ containing the empty word, with exactly $k$ internal vertices, each having exactly $m$ children. Edges are labeled by appended letters. Two trees conflict if their union has a vertex with more than $m$ children.

For every four-coloring of $A^d$ and every family of $\binom{m^2}{m}^k$ pairwise conflicting trees, find a member and a single $1\le t<2n$ such that both quantities below always have the parity of $t$.

1. The exponent of 2 in $|a-b|$ for distinct sibling edge labels $a,b$.
2. The number of colors on the full coordinatewise residue class of $x$ modulo $2^t$ in $A^d$, for each internal vertex $x$ at depth $d$.

The family size is maximum. Independent uniform choices of child sets at each possible vertex give disjoint events of equal probability $\binom{m^2}{m}^{-k}$. A chain of forks following the smallest child attains the bound. The [paper equivalence over PA](../../rw/conflicting-trees/README.md) permits $k=d^2$ throughout.

**Bounds.** The [RW draft](../../rw/replay-windows/README.md) claims consistency of ZFC with one Woodin below, infinitely many Woodins in one axiom above. [Lean](../../../lean/replay-windows/README.md) proves the original game implication in Mathlib's set universe and transfers individual arithmetic $\Pi^0_2$ theorems of the determinacy calculus. The [one-Woodin lower bound](../../../lean/replay-windows/ONE-WOODIN.md) uses an external coded-model input.

## Prior art and checks

I found no exact match for these finite statements. [Dougherty–Jech](https://arxiv.org/pdf/math/9209202#page=15) study increasing maps with a left-distributive product. [Dougherty](https://arxiv.org/pdf/math/9205202#page=3) realizes prescribed subsequences of a critical orbit. [Van Name](https://arxiv.org/pdf/1812.02761#page=17) develops permutative LD systems. The plausible new parts are the iterated trace deletion in D and the simultaneous full-domain condition under a fixed diagonal bound in F. [Taranovsky, Theorem 6.7](https://taranovsky.github.io/FinitismPaper.html) treats determinacy via estimators. The tree problem uses only maximum conflicting families and a common parity scale. These comparisons do not establish priority.

For this comparison I checked the 119 relevant triples and deletion rounds of the displayed D example, and the 512 composition entries and eight diagonal starts of the F example by enumeration. I read the linked proof reports without rerunning Lean or auditing the full reversals.
