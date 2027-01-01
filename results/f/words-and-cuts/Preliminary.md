> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-words-and-cuts, commit a210d2dc52dc, path jobs/2026-12-30-f-words-and-cuts/Preliminary.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 5 links remapped; title and opening line restated. Not peer reviewed.

# Side results on Replay Windows and a row game

30 December 2026 · Mathematical drafts on questions related to Woodin cardinals. They are not used in the [note on F and word lengths](README.md) in this folder.

## Replay Windows

The starting points are [Conflicting Trees](../../rw/conflicting-trees/README.md), [one column](../../rw/three-questions/MATRIX.md) and [uniform offers](../../rw/three-questions/UNIFORM.md).

Keep the largest conflicting family with $d^2$ internal vertices per tree and branching $2^n$. A letter is a word of $n$ bit pairs. For $1\le j\le n$ mark any of the $d$-row matrices of $j$ pairs per row, subject to just one restriction. Along prefixes by whole columns of pairs the marked levels form an interval, possibly empty.

Seek a member whose internal vertices at depth $d$ satisfy either test at two common adjacent column lengths. Compare distinct vertices row by row.

* All prefixes at both lengths are marked and each pair first differs in the first component of a bit pair.
* All prefixes are unmarked and each pair first differs in the second component.

The old finite reductions adapt to give equivalence over PA. For the upper direction use the strengthened uniform-offer assertion with three colors, a common block of five bit depths, and enough paths for the quadratic search in Conflicting Trees. At depth $2j$ prescribe 3 before the interval, 2 during and 1 after. Repeat at $2j+1$. Use 3 initially, and override at the final bit depth with 1. The count prescription is prefix determined and decreasing, so realize it by cyclic child palettes as in Uniform offers. If necessary pad dimension to at least two and fix an offered leading row. A block of five contains two consecutive even depths strictly before the terminal depth. Project to whole bit pairs, choosing representatives for offered partial rows. The earlier search for a member of an exact cover works unchanged.

For the reverse, the removal game and four-path parity argument in One column apply verbatim to the pair condition. Pad at the front to get as many samples as needed. In the uniform-offer lower simulation take horizon $n-1$ and logical levels $1,\ldots,n$. In the auxiliary case mark just the level of the first 1 on the even track of row 2, or none. Otherwise mark exactly the levels at which the four-entry early/late count table of Uniform offers gives 2. The tests depend only on the visible pairs. Their monotonicity makes the mark interval convex. Global Even needs two marked levels, so the auxiliary case loses immediately. Otherwise the opposite-claim matching from that proof yields opposite indicators at every level. Global Odd needs common unmarked levels, and now any single logical level can be deleted in one auxiliary visit. The old cut invariant and play budget work with the same logical scales. Short widths are excluded by these deletions. Even two distinct levels suffice in this direction. A single level is elementary by backward induction on one tuple at a fixed level, followed by using its fixed winning policy.

### Quantitative consequence

Let $g_d(n)$ be the worst, over markings and largest families, of the best common run length in a member. The assertion $\forall d\ \lim_{n\to\infty} g_d(n)=\infty$ is an equivalent three-block statement. Use a block of $2r+1$ bit depths for $r$ consecutive whole levels. The guarantee persists at larger widths by ignoring the later marks and extending each offer with the same forced/free alternation. For the converse take $r=2$.

There is a slow-growth obstruction even with only the final row controlling the marks. Let $d\ge3$, $m=d(d-1)/2$, $\ell=\lceil\log_2 m\rceil$, $h\ge\max(1,\ell)$. Put $a_1=h+1$ and $a_{i+1}=a_i+2^{a_i-1-\ell}$. If $n<a_{m+1}$ then $g_d(n)\le h$. The case $n\le h$ is immediate. Partition levels above $h$ into the nonempty truncated segments $[a_i,a_{i+1})$. Second bits of the first $\ell$ pairs choose a segment surjectively. Further second bits before its first level choose any $b$ in that segment, by a surjection. The first bit at its first level selects either the portion through $b$ or the portion starting at $b$, inclusively. Mark just that portion.

In the pile follow one stem to the last offer, costing $d$ removals. Mixed types in that offer lose by recording up to four points. A first-component splitting offer admits both portions for the same segment and $b$, sharing only one marked level. A second-component splitting offer admits all segments and all choices of $b$. For any segment, the right portion at the first site or left portion at the last site covers it alone. Otherwise somewhere two adjacent sites select left then right and cover it together. At most $2m$ records cover all levels above $h$. Include two distinct records to force the type if necessary. This fits $d+2m=d^2$. The losing strategy gives a largest family by the transcript argument. The [checks](check.js) verify all 131,070 left/right profiles on segments of lengths 1 through 16.

### An obstacle to recording only points

The [graph variant](../../rw/conflicting-trees/Alternatives.md) asks for whole sections. Forcing a match by boundedly many point queries alone is problematic. Keep two logs of opposite required common-prefix parities. In each query specify one log and a maximal clique of the opposite parity. The answer must belong to that clique and preserve the log's homogeneity. For $h$ queries and width at least $hB$, $B=2\lceil\log_2(h+1)\rceil$, answers can keep the two logs disjoint. Maintain disjointness of their projections through $jB$ bits after $j$ queries. Complete the requested log to a maximal clique and intersect with the challenger clique. If the old projection hits the other log, it misses the requested log. Below that prefix the requested clique can still be changed freely. The opposing clique has $2^{B/2}>h$ continuations of length $B$, so avoid all other logged prefixes. This blocks one proposed simulation and leaves open the full reversal.

## Older Woodin row game

A separate simplification of the arithmetic benchmarks $D_a$ in [Multiple reaches §7](../../woodin/multiple-reaches/woodin-multiple-reaches.md#7-a-finite-upper-bound-with-no-shifts) uses no tree comparison in the statement. For fixed $a\ge3$ give every positive vertex $j$ of a finite ordinal an $a$-tuple $L(j)$ of smaller numbers. Require
$$
  \max L(j)<i<j\ \Rightarrow\ L(i)<_{\rm lex}L(j).
$$
Follow any coordinate as an edge. For every $k$ is there $b$ such that for any $b$ positive red vertices, some $i\in[1,b]$ of the largest red vertices taken together reach more than $ki$ vertices? Here the set of starts is exactly the $i$ largest reds and reachability includes starts. The three-block version allows arbitrary board size. The two-block version uses exactly $kb+1$ vertices. A failure can be trimmed to the descendants of the red set and 0, reranked, and padded using copies of the immediate predecessor in every slot. Vertex 0 is already reached.

Unfolding a labeling into terms respects strict order. For $i<j$ either $i$ is at most a child of $j$ or the lexicographic condition applies. Conversely sorting a finite subterm closure by (8) gives such a labeling. Thus a failure bounds the depth of red number $i$ in decreasing order by $ki$, giving the forward direction from $D_a$.

For the converse take a controlled descending list $Y_i$ of nonzero terms at depths $\le k(i+1)$ from $i=0$. Set $q=(a+1)^{k+1}$ and $M_i=q^{i+3}$. Replace each $Y_i$ by the $M_i^2$ terms $F(Y_i,N_j,N_l,0,\ldots)$ for decreasing lexicographic pairs $j,l<M_i$, where $N_j$ is the unary chain in the last slot. Each wrapper is above every unary chain by (8), so the list decreases. A prefix of $s$ wrappers ending in phase $i$ reaches at most $s+M_i+\sum_{t\le i}q^{t+1}\le s+2M_i$ distinct subterms. For $i>0$, $s\ge M_{i-1}^2\ge M_i$. In all phases $(1+2M_0)s$ suffices. Color the wrappers red in their sorted subterm closure. This proves the reduction. The older $D_5\Rightarrow W_{\rm reach}\Rightarrow D_3$ bounds therefore transfer. No exact reversal for the fixed three-address game is asserted.

All comparisons here use the cited paper reductions. This side note is separate from the new result on F.
