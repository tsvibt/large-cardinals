> **Provenance.** Imported 2026-12-31. Source: local working notes of the Codex sessions, file notes/2026-12-30-pair-tests.md. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# When a pair chooses the size of its Ramsey test

30 December 2026 · Exploratory paper proof

Let a pair of selected points decide how many points to color at a time. For even arities, **this freedom buys at most two points** in the following problem. A binary coloring forces almost the entire answer to agree on the same arity. This rules out one source of extra strength in the [Erdős and Ramsey experiment](../../../program/questions-by-cardinal/README.md). The pattern of arities itself might still encode a hard problem.

## The two questions

On a finite set $V$, label each unordered pair by an even integer $r\ge4$. Let $F_r$ be the graph of the pairs labeled $r$. Fix $k\ge1$. Call a set of size at least $r+k$ successful at $r$ if all its $r$-subsets have the same color.

* **Choice.** For every binary coloring of all subsets of $V$, is there a successful set at some $r$ with **at least one** pair labeled $r$?
* **Agreement.** Same question, now with **all** pairs in that set labeled $r$.

Write these as $C(k)$ and $A(k)$. On the same board,
$$
A(k)\implies C(k),\qquad C(k+2)\implies A(k).
$$
Hence the versions asking for a board in any prescribed family for each $k$ are equivalent. This also covers intermediate rules such as having the first two points choose the arity or requiring success at every label occurring among the pairs of the answer. Agreement holds precisely when some $F_r$ forces a monochromatic clique of size $r+k$ under every binary coloring of its $r$-cliques. Bad colorings for different labels can be combined because their arities differ.

## Why two points suffice

Start with an arbitrary coloring. At each arity $r$, keep it on the $r$-cliques of $F_r$. On every other $r$-set use the parity of the number of pairs **outside** $F_r$. Suppose $C(k+2)$ returns $H$ and $r$. Let $G$ consist of the pairs outside $F_r$ on $H$. It is not complete. Every $r$-set spanning at least one edge of $G$ has the same edge parity. The lemma below lets us delete at most two points to leave an independent set of $G$. On it the original colors were preserved.

**Lemma.** Let $r\ge4$ be even and $|H|\ge r+3$. If $G$ has the parity property just stated and is not complete, it has a vertex cover of size at most two.

If there are no edges we are done. For any edge $ab$, set $U=H\setminus\{a,b\}$. Use $e_{ij}$ for adjacency bits, working modulo two. Put $t_i=e_{ai}+e_{bi}$ for $i\in U$. Comparing the two $r$-sets obtained by adjoining $i$ or $j$ to $\{a,b\}\cup S$ gives
$$
\sum_{s\in S}(e_{is}+e_{js})=t_i+t_j
\quad(S\subseteq U\setminus\{i,j\},\ |S|=r-3).
$$
Both sets contain $ab$. Swapping one member of $S$ shows that the summands are constant as $s$ varies. There are enough spare points since $|U|\ge r+1$. As $r-3$ is odd, $e_{is}+e_{js}=t_i+t_j$. Thus $e_{is}+t_i+t_s$ is constant for each $s$ and by symmetry has one value $c$ throughout.

The graph on $U$ is complete bipartite if $c=0$, or two disjoint cliques if $c=1$, with parts given by $t$. Empty parts are allowed. An $r$-set with $i$ points in the first part has edge parity
$$
c\binom r2+i(r-i)\equiv c\binom r2+i\pmod2.
$$
For two cliques with both parts nonempty, two consecutive counts are feasible since $|U|>r$, and both sets have edges. This is impossible. A complete $U$ is also impossible. For either outside vertex, comparison on all $(r-1)$-subsets of $U$ forces its adjacency bits there to be constant by the same swap argument. Comparison with an $r$-subset of $U$ forces the constant to be one since $r-1$ is odd. Together with $ab$ this makes $G$ complete.

In the bipartite case with both parts of size at least two there are two consecutive feasible counts strictly between zero and $r$. Indeed, for part sizes $p,q$ the interval runs from $\max(1,r-q)$ to $\min(p,r-1)$ and $p+q\ge r+1$. Both counts give edges, again a contradiction.

Consequently deleting the ends of **any** edge leaves either an empty graph or a star with its center joined to every other remaining vertex. In the empty case $a,b$ suffice. In the star case let $x$ be the center and $u$ a leaf. Deleting $x,u$ leaves the edge $ab$, so the resulting graph is a star centered at $a$ or $b$. Say it is $a$. To rule out $ub$, repeat with a different leaf. The center is still $a$ because a third leaf remains adjacent to $a$. Thus $x,a$ cover every edge.

**Limit of this proof.** Take $G$ to consist of all pairs touching a fixed two-point set. The positive edge counts on $r$-sets are $r-1$ and $2r-3$, both odd. Two deletions are necessary for this graph. This shows sharpness of the lemma alone. For odd $r$ the parity test fails even on balanced complete bipartite graphs, since $i(r-i)$ is always even.

## Checks and next experiment

The [exhaustive check](../ramsey/check.py) tested every noncomplete labeled graph on six and seven vertices at $r=4$. Respectively 57 of 32,767 and 85 of 2,097,151 had constant parity on the four-sets containing edges. Every survivor had a cover of size at most two. The six-vertex case lies below the stated size hypothesis. No Lean verification.

Try letting a pair choose its arity **after** reading some colors, so that the different arities can no longer be assigned independent bad colorings. The argument here only handles labels fixed before coloring. No large-cardinal bound is inferred.

