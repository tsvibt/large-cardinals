> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rank-exact-cover, commit 7c345ed10832, path jobs/2026-12-30-rank-exact-cover/source-cover.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader (Claude, claude-opus-5-6). Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-cs-erdos-upper-summary.md](../../../reviews/2026-12-31-claude-cs-erdos-upper-summary.md).

# Common-source Cover from an ω-Erdős partition property

30 December 2026 · Paper argument

**Claim.** The [common-source Cover principle](common-source.md), including the outgoing copy, follows from an inaccessible $\Lambda$ with the following regressive form of the $\omega$-Erdős property. For every club $D\subseteq\Lambda$ and every regressive coloring of the nonempty finite subsets of $D$ by ordinals below the first point, there is an increasing sequence of order type $\omega$ in $D$ on which the color depends only on the size. This specifies the hypothesis independently of naming conventions. Compare the definition using good indiscernibles in [Gitman and Welch, Ramsey-like cardinals II](https://victoriagitman.github.io/files/ramseylikecardinalsii.pdf).

In particular one measurable suffices. On a measurable take a normal measure, homogenize each fixed arity on a measure-one set by completeness in the last coordinate, diagonal intersection indexed by prefixes grouped by their maxima, and induction down to normality. Intersect these sets with the club and take an increasing sequence. This also places the partition hypothesis below one measurable in consistency strength. In its normal ultrapower the measurable still satisfies the stated property, since the same sequence witnessing each instance in the ambient universe belongs to the ultrapower by closure, and inaccessibility is preserved there. Reflect to a smaller cardinal and pass to the inaccessible rank at the measurable.

**Idea.** The copies can be external elementary maps. Counting possible values under a small collapse gives internal covers for their ranges. The alternative in §3 obtains the same covers without forcing. All computations take place on a fixed ground board. This is the step for which Cover matters.

## 1. A countable well-founded model with shifts

Skolemize $(V_\Lambda,\in)$ in a countable language, including a well-order for choices. We will use a sequence of ordinal indiscernibles $I$ of order type $\omega$ with the following property. For two increasing tuples of the same length from $I$ and any ordinal parameters below both of their minima, all formulas agree. Require also that the members of $I$ be infinite strong limit cardinals.

Take a club of infinite strong limit cardinals closed under one fixed injective coding of finite ordinal tuples into $\Lambda$. Such a club exists by inaccessibility, using closure points of the power-set cardinal function and taking a countable intersection for the arities. For each formula with $k>0$ main variables and finitely many ordinal parameters, allocate a different arity at least $2k$. In a subset of that arity use its first $2k$ points, in two successive blocks $s<t$ of length $k$. Color by zero if no tuple of ordinal parameters below $\min s$ distinguishes the truth values. Otherwise color by the successor of the least code of such a tuple. These colors are regressive. Fill unassigned arities with zero.

Take the homogeneous increasing $\omega$-sequence. Padding by later points gives the same color for every pair of disjoint ordered blocks of the indicated length. A nonzero color would give the same distinguishing parameter tuple on all three pairs of three successive blocks. Three Boolean values cannot differ pairwise. Hence there is no discrepancy. Compare arbitrary tuples to a common later tuple for the desired property.

Take the Skolem hull of $I$ alone, and let $W$ be its transitive collapse. This is a countable transitive model of ZFC. Write the collapsed indiscernibles as an external sequence $(u_i)_{i<\omega}$ of ordinals of $W$. Each is an infinite strong limit cardinal in $W$. An increasing reindexing of the sequence induces an external elementary map $W\to W$ by taking terms to the same terms on the reindexed parameters. This is well defined and elementary by indiscernibility.

**Fixed initial segments.** Suppose the reindexing first moves $u_l$. For any ordinal of $W$ below $u_l$, represent the corresponding hull ordinal by a Skolem term in finitely many indiscernibles. If the term uses points at or above the first moved one, compare the equation naming the ordinal on the two suffix tuples. The earlier generators and the value of the ordinal itself are ordinal parameters below both suffix minima in the original hull. Our strengthened indiscernibility preserves the equation. Thus every ordinal below $u_l$ is fixed. Every map letter at a height below $u_l$ is fixed as well, since its graph is a subset of pairs of fixed ordinals and it uses a unique label determined by its height and graph.

Fix the finite instance including $n,r,t$ and the test. Use the first $n$ indiscernibles as $C$, the next $2n$ as $H$, and the next $n$ as $Q$. For each $U\in[H]^n$, the prescription $C\mapsto U$ in increasing order extends to a reindexing by continuing with an increasing tail. For the outgoing copy fix all generators strictly before $h_n$ and map $h_n,\ldots,h_{2n-1}$ onto $Q$. Continue with an increasing tail. The argument applies separately to each of these finitely many shifts.

## 2. Fix the board before making the copies

In $W$ use all legal map letters at every ordinal height through $\max Q$, with one label per height and graph, and take all words. Compute the least-nomination scores by transfinite recursion. Restrictions to ordinal prefixes compute the same scores since the lists used at a word have strictly smaller heights. The fixed structure and these scores are absolute to the ambient universe. New graphs outside $W$ are never admitted.

For any one of the shifts let $A\mapsto B$ be its prescribed action on the relevant marks, $a=\min A$, $b=\max A$, $k=\min B$, $d=\max B$. Crucially, in $W$
$$
 b<k,\qquad 2^{|b|}<k.
$$
The board through $b$, including its point sort, letter sort, comparisons, flags, height and evaluation relations and the score relation on words, has size at most $2^{|b|}$ there. Here and below these are computations in $W$. The shift takes this board to the board through $d$ by elementarity of its definition. Its restriction gives an external injection of the two sorts preserving and reflecting the indicated relations, sending $A$ to $B$ and fixing the points and letters of heights below $a$. Encode partial evaluation by a relation with an explicit definedness flag, so absence of an output on a copied input is also preserved.

## 3. A ground cover for an external copy

Work with these two set-sized structures. Put $\tau=2^{|b|}$ in $W$ and use the forcing in $W$ of finite partial functions $\omega\to\tau$, ordered by extension. It has size $\tau<k$ and makes the source structure countable. There is a condition forcing a map with all the listed requirements, using only the two ground structures.

Indeed choose an external generic over the countable transitive $W$. Its extension can enumerate the source. Form there the tree of finite maps on initial pieces of this enumeration into the ground target obeying all the displayed conditions on tuples present so far. These are conditions on finitely many elements at a time, including the mark and fixed-point requirements. The external shift supplies a branch in the ambient universe. If the extension had no branch it would have an ordinal ranking of this tree by ZFC, contradicting the external branch. Hence the extension has a suitable map. The forcing theorem gives a condition and a name in $W$ as claimed. The original external shift itself need not be in the extension.

For each source point $p\le b$, collect the ground ordinals $y\le d$ that some stronger condition forces as the value of its image. There are at most $\tau$ possibilities per point, because different decisions need different conditions. Their union $Z\in W$ has size at most $\tau$ in $W$ and covers the forced range. It contains every point below $a$ and each prescribed target mark. It misses $[a,k)$ because the named map fixes points below $a$ and takes $a$ to $k$. Its increasing enumeration has order type below $k$, since $k$ is a cardinal of $W$. For $y\in Z$ with enumeration index $\xi$, put
$$
 R(y)=\begin{cases}y&y<a,\\(b+1)+\xi&y\ge k.\end{cases}
$$
The second line uses ordinal addition and lies strictly between $b$ and $k$. This partial map belongs to $W$, is strictly increasing, satisfies $R(y)\le y$, fixes everything below $a$, and has all outputs below $k$. Every prefix through a target mark has that mark in its domain and is an available map letter of the ground board.

Take the finitely many generics simultaneously by using the finite product below the chosen conditions in $W$. Each coordinate remains generic for its own forcing. The ground covers, scores and relation-preservation conditions are absolute to this extension and to the ambient universe. Further collapse of the cardinal $k$ is irrelevant since the bound on the output ordinals of $R$ is already true. Equivalently the finitely many maps and covers can be collected externally. There is no coherence requirement between distinct copies beyond their action on the one board.

### Alternative to §3 without forcing

Here is a second proof of the ground cover, using only sets of finite partial maps. It exploits exactly the distinction between the set of **possible** images and the range of a particular copy.

Retain $W,a,b,k,d,\tau$ and the two ground structures in §2. In $W$ consider all finite partial injections between their two-sorted universes respecting the requirements from §2 wherever the data are present. Include equality of sorts, preservation and reflection of each relation, including the definedness flag, all prescribed images of marks, and pointwise fixing on the low segment including low letters. Require that each point at least $a$ goes to a point at least $k$. The external shift has all these properties.

Inside $W$ start with this set of partial maps. At each successor stage delete any surviving map $p$ for which some source object $x$ has no surviving extension of $p$ with $x$ in its domain. Intersect at limits. The process stabilizes in $W$ since the collection of maps is a set. The empty map survives. To see this, reason externally by induction up to the stabilization ordinal. Every finite restriction of the external shift is an element of $W$, since $W$ is transitive and closed under forming finite sets of its elements. Such restrictions survive at every stage. At successors one simply takes a further finite restriction incorporating $x$. This argument needs the well-foundedness of $W$.

In $W$ choose one surviving response for each surviving position and each source request. Starting at the empty position, take all positions reachable by finitely many such responses. They are indexed by finite sequences of source objects, so in $W$ there are at most $\tau$ of them. The union $Z$ of their **point ranges** belongs to $W$ and has size at most $\tau$ there. It contains every fixed point below $a$ and all prescribed marks of $B$, and it misses $[a,k)$. Define $R$ on $Z$ by the formula in §3. All required prefixes already belong to the fixed ground board.

Now enumerate the countable source structure externally. Play this enumeration against the selected responses and take the union. Every required relation is finitary so the union gives the desired copy, with its range on points covered by $Z$. Do this independently for the finitely many copies. All maps use the same ground scores, and §4 applies unchanged.

An attempted Exact proof would need a single coherent value for each input across the retained plays. The response tree only gives a small set of possibilities. If one ground function actually gave the inverse of the entire external point map, the point map itself would be in $W$ by inversion. The covering argument makes no such assertion.

## 4. Extract the finite board

Write $c=\max C$, $b=h_{2n-1}$, $J$ for the outgoing copy, $R_J$ for its return, and $i,R_i$ for an incoming copy and its return. All heights and points in the rest of the argument refer to the same ordinal board.

**Words and letters.** Start with the required mixed cube over the displayed points and all the required return letters. Close under coordinate reselection, replacing maps by their plain heights, and retaining an attaining list of lower words for each nondefault score. A bundle of reselections is already closed under further reselection, and new generations of bundles have strictly smaller heights along every branch. Finite branching and well-foundedness give finiteness.

Adjoin the images of the retained words through $c$ under every incoming map. Their attaining lists are present by copying. Every such image still through $c$ was fixed, since any moved height reached at least $\min H$. Next adjoin the outgoing images of all available words through $b$. Again their lists are present, and any image still through $b$ was fixed. These operations respect reselection and plain replacement. They therefore supply every required old image.

Use fresh labels for outgoing images of map letters whose heights move, one per source letter. Their actual graphs are unchanged for now. The tests see only flags, heights, scores and one-step evaluations. Distinct labels for the same graph at the same height introduce no new patterns, as one sees by forgetting the labels and inducting on height. The fresh labels are distinct from all specified returns, and their heights exceed $\max H$. Keep all letters in these words.

**Points.** Let $L$ be the finite set of word-letter heights just retained. Scores are in $L$, by attainment or default. Start the following point construction with $L$ and the ordinal zero.

1. Include every defined evaluation of every retained map on every point of $L$. For each fresh outgoing copy $Jm$ and each $Jz\in L$ with $z\le b$, include $z$ and also $m(z)$ if defined.
2. Close the points through $c$ under every retained map of height at most $c$. This terminates because the maps never raise points and the finitely branching tree of strict moves has no infinite branch.
3. For each point $z\le c$ now present include every $i(z)$ and $R_i(i(z))$. The copies and returns either fix $z$ or have values strictly above $c$. Hence no fresh point through $c$ arises.
4. For each point $z\le b$ now present include $J(z)$ and $R_J(J(z))$. They either fix $z$ or have values strictly above $b$. Neither previous stage needs repeating.

Add plain letters at all retained points, without adding words. Restrict each graph to the pairs with both coordinates retained. For a fresh outgoing image $Jm$, delete also the pair at a retained image $Jz$ of a retained point $z\le b$ if $m(z)$ is now undefined in the restricted source. This deletion cannot affect any tested input, by step 1. In particular, if the original $m(z)$ was defined and $Jz\in L$, its value was kept. If it was undefined, the graph law already made the image undefined there.

For incoming maps every required input evaluation in an old source is kept by step 2 and its image is kept by step 3. The fresh-label deletions happen above $\max H$ and do not affect these images. For the outgoing map the deletion rule handles all newly undefined inputs, and whenever $m(z)$ survives so does $J(m(z))$ by step 4. A fixed outgoing map needs no deletion because its entire domain and range are below $h_n$. Thus all copies obey the graph law including undefinedness. All return prefixes still agree with the same restricted return since none was a fresh outgoing label. Steps 3 and 4 preserve every required cover pair. The identity intervals and strict bounds on outputs are inherited.

Finally induct on word height. Every possible competing list has its original order and evaluation pattern by step 1 and the induction hypothesis. Every nondefault score still has a witness. Therefore the scores are unchanged. Increasing renumbering gives the requested finite board.

## 5. Comparison with Exact

The ground-board construction here does not supply Exact. [A further argument](source-exact.md) obtains Exact by changing which graphs are on the board. The possible images of a single source point under different conditions need not agree. Inverting the enumeration of their union supplies indices, but cannot prescribe the original index at every actual image. A generic exact graph need not belong to the ground board. Enlarging the board to all graphs of a forcing extension can disturb the calculations on the old segment.

The arithmetic lower bound from [the original question](Return-maps.md) still applies via the common-source reduction. No equivalence with the upper bound is claimed.
