> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rw-extremal-trees, commit e38482883862, path jobs/2026-12-30-rw-extremal-trees/Alternatives.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The refutation in section 3 (a family of partial maps closed under all restrictions need not exist, for d = h = 2 and every n) is checked by a second reader (Claude, claude-opus-5-6, two reports). The equivalences stay draft. Changes at import: 2 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-nearby-versions-refuted-summary.md](../../../reviews/2026-12-31-claude-nearby-versions-refuted-summary.md), for that claim only.

# Other ways to remove the game

These are paper alternatives to the [extremal tree theorem](README.md). All equivalences are for the single uniform sentences over PA via the finite $V_4$ criterion of [One column](../three-questions/MATRIX.md). No new formal verification. The price of these alternatives is that they carry more of the information about which choices share a prefix.

## Common conventions

Use $X=\{0,1\}^{2n}$, $D=\{1,\ldots,2^n\}$ and a four-coloring of $X^d$. For $x\in X^d$ write $G_p(x)$ for the set of $1\le t<2n$ for which both $t$ and the number of colors possible given the first $t$ columns of $x$ have parity $p$. Let $H_p$ be the inclusion-maximal subsets of $X$ with pairwise common-prefix lengths of parity $p$. They have size $2^n$. Indeed the allowed splits of their binary trees are forced at every position of parity opposite to $p$, starting at position 1. At all other positions a single bit is determined. Opposite sets intersect in exactly one word by taking the forced bit successively.

All formulations below have the prefix: for all positive $d,h$ choose $n\ge1$ so that for every four-coloring there exists a parity $p$ with the stated property. Common-prefix lengths of tuples of symbols always count full symbols unless the bit order is expressly specified.

## 1. A graph lifting criterion

For each $p$ let $\Omega_p$ be the maximum cliques of parity $p$ on the matrices in $X^d$, comparing common prefixes of the concatenation of their rows. Row width is even. Thus these are exactly the full trees of depth $d$ that use a member of $H_p$ at every reachable row prefix, identified with their leaf sets. This follows by the same splitting argument as for one row. Each $K\in\Omega_p$ and $B\in\Omega_{1-p}$ meet in a unique matrix $x$.

For such $B$, partition $\Omega_p$ by the list of the $d$ sets of possible next rows in $K$ along $x$, i.e. along each prefix of $x$ shorter than $d$. This list determines $x$ since one may intersect its successive entries with the opposite sections of $B$. For each cell $C$ of this partition use the subset
$$
 C\times G_p(x)\ \subseteq\ \Omega_p\times\{1,\ldots,2n-1\}.
$$

**Property.** For every finite graph of tree-depth at most $h$ and every labeling of its vertices by members $B$ of $\Omega_{1-p}$, one can select a subset as above for each label occurrence so that on every clique the selected subsets have nonempty intersection.

Here tree-depth at most $h$ means vertices can be arranged in a rooted forest with at most $h$ vertices on any root path and with adjacent vertices comparable by ancestry. Equivalently in the property it suffices to consider closure graphs of such forests, joining all comparable pairs.

**Forward.** Using $V_4(d,h,n)$, process one matrix on each vertex, inheriting only the history on its ancestor path. Intersect each successive offer with the appropriate section of its opposite label $B$. The offers on all comparable vertices agree at common prefixes, so along an ancestor path they extend to a single $K$ by filling unused positions. The resulting $x$ values on the path have a common good level since the path can be completed to $h$ samples. Every clique is contained in such a path.

**Reverse.** Use the closure forest of all nonempty sequences of at most $h$ opposite labels, with last-entry labeling. A root path supplies mutually consistent sections and at least one common good level. This single finite forest also suffices for the universal graph condition. Map each vertex of any witnessing forest to its sequence of ancestor labels including its own. Adjacent vertices have different lengths and are mapped to comparable sequences, so pulling back works.

Along this universal forest use only product labels $B=B_1\times\cdots\times B_d$ with $B_i\in H_{1-p}$. A query appends one such label. To obtain the next offer for a desired prefix, use opposite factors containing its already selected words and arbitrary factors later. A common $K$ realizes all queries to date. Induction on the positions therefore forces the returned intersection to follow the desired prefix, and the next section is read off before the next word is selected. After $d$ steps append one more label to certify the chosen full point. With $h=r(d+1)$ this simulates $r$ freely selected paths including all repetitions. The last clique supplies the common scale. This is an arithmetic equivalence because the one forest above has an explicit finite bound.

**Limit.** Replacing the sections by just the points of intersection themselves loses the argument that a whole next-row offer is fixed before a word is selected. An exact equivalence for that weakening remains open in this investigation.

## 2. An extremal prefix problem

Enumerate each member of $H_p$ in lexicographic order by $D$. Write $B=D^d$, $Y=H_p^d$, and $y[u]$ for the point with coordinates $y_i(u_i)$.

Consider words of length $2h$ in alternating alphabets,
$$
 u_1,y_1,\ldots,u_h,y_h,\qquad u_i\in B,\ y_i\in Y.
$$
Keep a word if both conditions hold.

* For all $i,j$ and $1\le a\le d$, agreement of $u_i,u_j$ in the first $a-1$ coordinates forces agreement of $y_i,y_j$ in the first $a$.
* The sets $G_p(y_i[u_i])$ have nonempty common intersection.

**Property.** The retained words have a subset of cardinality $|B|^h$ whose pairwise common-prefix lengths are even.

The displayed cardinality is the absolute maximum. A split is allowed only at a $u$ symbol. Equality forces all possible $u$ symbols there and precisely one $y$ after each. This is also an isometric embedding statement for the corresponding prefix metrics. Within a word the first condition is exactly strict contraction on the represented inputs.

Forwards, one path in $V_4$ answers a full rank tuple by choosing its indicated member at every offer. The successive offers form $y$. Taking all input sequences gives the required subset. Conversely follow the saturated prefix tree. To expose an offer at a rank prefix, use any completion of that prefix as the next $u$. The first condition ensures future completions give the same offer. The selected word determines its rank. Append the completed rank tuple one more time for certification. Repeating this for $r$ samples uses $h=r(d+1)$. Agreement of word prefixes implies agreement of rank prefixes by induction, so required reuses hold.

## 3. The exact obstruction to hereditary closure

The same rank formulation can ask for a family of partial maps $B\rightharpoonup Y$ containing the empty map. Each map has domain size at most $h$ and must obey the two conditions above on its graph. Require that each map of size below $h$ extend in the family by any one new input. This is equivalent to §2. Use the histories of distinct inputs for one direction, and one-point extension, repeating existing values if necessary, for the other.

Making this family closed under all restrictions is false even at $d=h=2$. Here are the details because they distinguish the desired conclusion from many plausible static substitutes.

Use the [earlier fixed-tree example](../../program/quantifier-tradeoffs/RW.md#why-we-still-need-adaptive-offers). At width $2n$ give the first column count 4 and the last count 1. At $n=1$ no level works. Otherwise let $j$ be the least $i$ in $[2,n]$ with first-row bit $2i-2$ equal to 1, default $n$. In row two bit 1 designates L or R. On interior levels L has count 3 before $2j-1$ and 2 thereafter. R has count 2 through $2j-1$ and 1 thereafter. These are prefix-determined decreasing counts realizable by the cyclic construction in the linked note.

For Even, start with any singleton. Extend at a second input with the same first rank but with second rank chosen to switch L and R in the fixed second offer. Even would need a level at least $2j$ and at most $2j-2$ simultaneously.

For Odd, fix a first offer via any singleton. It permits every marker $j$ from 2 to $n$. By extending and restricting we get a singleton at $j=2$ with this same first offer. An L there has no good odd column, so it must be R. From an R singleton at $j<n$ extend using marker $j+1$. L there is impossible, since the common odd column $2i-1$ would require $i>j$ and $i<j+1$. Restrict to the new R singleton and iterate. At $n$ an R singleton has no good column. This proves the failure.

In contrast the exact-cover proof in the [main note](README.md) does not ask for a hereditary set of responses. It quantifies over arbitrary largest families of incompatible subtrees, which can be analyzed by their overlaps.
