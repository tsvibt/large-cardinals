> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/two-deletion-maps.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Two deletion maps and three degrees of coherence

*Research note, 23 December 2026*

A single rule on colored pairs can represent simultaneous homogeneity for colorings of sets of every finite size. The rule asks for two colors per level. It matters whether the colors can change with the requested size, whether the colors are fixed, and whether the vertices themselves are fixed.

I derived the reductions below using Shelah's construction and standard partition arguments. I have not verified priority or obtained an independent proof check. The conclusions concern infinite cardinals. Section 8 addresses the limitation for arithmetic.

## 1. The rule

Throughout, $\mu$ is a singular strong limit cardinal, $\delta=\operatorname{cf}(\mu)$ and $\kappa=\mu^+$. Work in ZFC and take an arbitrary coloring $c:[\kappa]^2\to\mu$. Write $c(a,v)$ with $a<v$.

Let $I$ be a finite initial segment of $\omega$ or all of $\omega$. For every nonempty finite $T\subseteq I$ choose a distinct vertex $x_T<\kappa$. Put the vertices in order of increasing set size, and lexicographically within each size. For $|T|=n\ge 2$ put

$$
T^-=T\setminus\{\max T\},\qquad T^+=T\setminus\{\min T\}.
$$

Require just

$$
\boxed{\quad c(x_{T^-},x_T)=p_n,\qquad c(x_{T^+},x_T)=q_n.\quad} \tag{1}
$$

The two colors depend only on $n$. There are no inequality requirements on color names. We may equivalently quantify over colorings injective in each column $a\mapsto c(a,v)$. Any coloring can be refined to one of these by adjoining the slot of $a$ in an injection $v\to\mu$, and forgetting this coordinate preserves (1).

For three indices, use the shorthand $12$ for $x_{\{1,2\}}$ and similarly for the other vertices, relabeling the indices from 1. Each column below has the two indicated predecessors.

| Vertex | Predecessor with color $p_n$ | Predecessor with color $q_n$ |
|---|---|---|
| $12$ | $1$ | $2$ |
| $13$ | $1$ | $3$ |
| $23$ | $2$ | $3$ |
| $123$ | $12$ | $23$ |

The columns $12,23$ witness the earlier five-vertex pattern. Here they become inputs to $123$. With four indices, the vertex $23$ is shared by $123$ and $234$, which themselves become inputs to $1234$.

For a column-injective coloring, let $d_p(v)$ be the unique earlier vertex of color $p$ at $v$, when defined. On the displayed vertices, deleting the two ends in either order yields

$$
d_{q_{n-1}}d_{p_n}(x_T)=d_{p_{n-1}}d_{q_n}(x_T),\qquad n\ge3.
$$

The law holds on a specified family of vertices. A substantive part of (1) is that the *same* vertex $x_S$ is used wherever $S$ occurs.

## 2. Results

Consider these three statements, each universally quantified over $c$.

| Statement | What must exist |
|---|---|
| **F** | For each finite $N$, a diagram on $N$ indices. Everything can depend on $N$. |
| **P** | One sequence $(p_n,q_n)_{n\ge2}$ that works for every finite $N$. The vertices can depend on $N$. |
| **I** | One diagram on $\omega$ indices. Both colors and vertices are fixed. |

Use the auxiliary hypothesis

$$
\text{(U)}\qquad\text{there is a uniform }\delta^+\text{-complete ultrafilter on }\kappa.
$$

One strongly compact cardinal $\theta$ with $\delta<\theta<\mu$ suffices, by extending the filter of complements of sets of size less than $\kappa$ to a $\theta$-complete ultrafilter.

**Theorem.** Under (U),

1. **F** always holds. Even with countably many indices, any fixed finite number of levels can be realized.
2. **P** holds exactly when $\beth_\mu=\mu$.
3. **I** holds exactly when for every infinite $\lambda<\mu$,
   $$
   \mu\longrightarrow(\omega)^{<\omega}_\lambda. \tag{2}
   $$
   This means that every coloring of the nonempty finite subsets of $\mu$ into $\lambda$ colors has a single infinite set on which the color depends only on subset size.

Both necessary conditions hold without (U). The three conclusions under (U) are unchanged if we require all the faces, giving the edge from $T\setminus\{t_j\}$ to $T=\{t_1<\cdots<t_n\}$ a color depending only on $n,j$. In fact we can prescribe that each edge $x_S\to x_T$ for $\varnothing\ne S\subsetneq T$ has color depending only on the size of $T$ and the positions of $S$ inside $T$.

Here and below, the stronger versions of **P** and **I** fix the whole resulting list of colors. The positive proof constructs that list. The reverse proof uses just (1).

## 3. From small colorings to diagrams

This is an iteration of the common-column argument in Shelah [1, Claim 2.2]. Fix infinite cardinals $\lambda_i$ increasing to $\mu$ for $i<\delta$ and an ultrafilter $U$ as in (U). For each $a<\kappa$ choose $i(a)$ such that

$$
\{v>a:c(a,v)<\lambda_{i(a)}\}\in U.
$$

This is possible by completeness and uniformity. Again by completeness, there is $A\in U$ on which $i(a)$ is constant. Write $\lambda<\mu$ for the common bound. Every finite set of vertices in $A$ has unboundedly many common later columns **in $A$** with all those incoming colors below $\lambda$. Keeping the witnesses in $A$ is what allows them to be reused.

Build candidate vertices $x_T\in A$ for all nonempty finite subsets of $\mu$, proceeding by size and then lexicographically. Pick singletons freely in increasing order. For each larger $T$, use the common-column property on its nonempty proper subsets' vertices. Pick $x_T$ above every vertex already chosen. There are only $\mu$ choices to make altogether and $\kappa$ is regular. Thus all the inclusion edges have colors below $\lambda$.

For each $T$, let $f(T)$ record those incoming colors, indexed by the positions of each proper nonempty subset in $T$. This finite vector, including its arity, can be coded in $\lambda$. Any set homogeneous by size for $f$ now gives all the requested equalities. For a fixed finite number of levels the Erdős–Rado theorem suffices, since every finite iteration of the power set on $\lambda$ stays below $\mu$. One can successively thin for each arity, starting large enough to retain a countably infinite set at the end.

For **I** apply (2). For **P** we need a weaker property of $f$, dealt with in §5. It suffices that there is one sequence of colors $u_1,u_2,\ldots$ such that for every finite $N$ there is an $N$-element set on which $f(T)=u_{|T|}$ for every nonempty subset $T$. Call this a *finitely realized sequence*.

## 4. Recovering arbitrary finite-subset colorings from two edges

This is the main reverse implication. Given any infinite $\lambda<\mu$ and any
$f:[\kappa]^{<\omega}\setminus\{\varnothing\}\to\lambda$, we construct a single coloring $c:[\kappa]^2\to\mu$ such that

- a diagram on $\omega$ gives an infinite homogeneous set for $f$,
- a fixed sequence of color pairs working at every finite size gives a finitely realized sequence for $f$.

### What one color remembers

For each vertex $v$, fix an injection $e_v:v\to\mu$. Call $e_v(a)$ the slot of $a$ below $v$. Starting at $v$, a word of ordinals describes a walk down through those slots, failing if a requested slot is vacant. The empty word ends at $v$.

For $\xi=e_v(a)$, the color $c(a,v)$ records $\xi$ and the following table. For each nonempty finite set of words over the alphabet $\xi+1$, record a failure symbol if any walk fails. Otherwise record $f$ of the set of endpoints. This uses only the slots, so the definition is noncircular.

For a fixed $\xi$, there are at most $\tau=\max(\aleph_0,|\xi|,\lambda)$ entries and at most $2^\tau<\mu$ possible tables. Taking the union over $\xi<\mu$ permits an injective coding into $\mu$. In particular the resulting coloring is column-injective.

### Why earlier slots are visible

Suppose the color pairs in (1) are fixed, in either of the two senses above. Let $s_n,t_n$ be the slots recorded in $p_n,q_n$, respectively, and $r_n=\max(s_n,t_n)$. The slots may fluctuate.

There exists a positive integer $b$ such that arbitrarily large $n>b$ satisfy

$$
r_j\le r_n\quad\text{whenever } b<j\le n. \tag{3}
$$

Indeed, choose a tail beginning at $b+1$ whose supremum is least among all tail suprema. Every further tail has that same supremum. If it is attained, it recurs arbitrarily late. Otherwise there are arbitrarily late strict records.

At any such $n$, the color in the larger slot at $x_T$, $|T|=n$, contains the table for all walks using the two deletion operations down to size $b$. Thus it can evaluate $f$ on any prescribed collection of consecutive $b$-element windows inside $T$. A window is reached by deleting the elements before it from the left and those after it from the right. Its slot word depends only on the window positions and the fixed list of colors.

### Turning windows into arbitrary subsets

Split the indices into successive blocks $B_1,B_2,\ldots$ of size $b$. Use $x_{B_i}$ as the new points. For each $m\ge1$, fix a record level $n_m\ge mb$ as in (3), with $n_m>b$.

Choose any $m$ blocks. Form $T$ by taking their union and appending $n_m-mb$ indices above them. Even if there were gaps between the chosen blocks, they are now exactly the first $m$ consecutive disjoint windows of length $b$ **within $T$**. The table at the larger slot gives

$$
f(\{x_{B_{i_1}},\ldots,x_{B_{i_m}}\})=u_m
$$

for a value determined solely by $m$ and the fixed list. In an infinite diagram this proves homogeneity. In the finite case, to get $M$ points simultaneously, use a diagram with at least $Mb+\max_{1\le m\le M} n_m$ indices. This supplies all the padding needed after the first $M$ blocks. The values $u_m$ are independent of $M$.

This is why the two end deletions suffice. The construction can query an arbitrary subcollection of blocks by choosing a different top vertex. Replacing the family of all finite subsets by a single triangle of consecutive windows would lose this step.

## 5. Exactly when a fixed color list suffices

Write $\beth_0(\lambda)=\lambda$, $\beth_{\alpha+1}(\lambda)=2^{\beth_\alpha(\lambda)}$, taking suprema at limits, and $\beth_\alpha=\beth_\alpha(\aleph_0)$.

**Partition calculation.** For infinite $\lambda$, the least $\rho$ such that every coloring of the nonempty finite subsets of $\rho$ into $\lambda$ colors has a finitely realized sequence is

$$
\beth_{\lambda^+}(\lambda)=\beth_{\lambda^+}.
$$

The equality follows by bounding the starting value between $\aleph_0$ and $\beth_\lambda$ and using $\lambda+\lambda^+=\lambda^+$ in ordinal addition. The argument uses the same rank method as the theory of monochromatic diagrams in [2].

**Upper bound.** Form the tree of finite lists $u_1,\ldots,u_k$ realized by some $k$-element set, including the empty list. If it has no infinite branch, it has at most $\lambda$ nodes and well-founded rank less than $\lambda^+$. The rank of a node $t$ is $\sup\{\operatorname{rank}(s)+1:s\text{ is an immediate successor of }t\}$, with leaves of rank zero.

For $\alpha<\lambda^+$, a node of length $k$ realized homogeneously through size $k$ on a set of size at least $\beth_{\omega\cdot\alpha}(\lambda)$ has rank at least $\alpha$. Use induction. At a successor $\alpha=\beta+1$, Erdős–Rado for $(k+1)$-tuples thins that set to one of size at least $\beth_{\omega\cdot\beta}(\lambda)$ homogeneous also for size $k+1$. Only finitely many extra power sets are needed for that fixed arity. This gives an immediate successor of rank at least $\beta$. Limit steps follow by taking suprema. The empty node would have rank at least every $\alpha<\lambda^+$, a contradiction.

**Lower bound.** A coloring with no finitely realized sequence exists on $\lambda$ by coloring singletons injectively. Two constructions extend the example.

- A union of at most $\lambda$ disjoint pieces carrying such colorings also carries one. Put the piece index in each singleton's color and retain the local coloring within pieces. A fixed sequence has to use the same piece throughout.
- If there is such a coloring $g$ on $\nu$, there is one on $2^\nu$. Order binary strings of length $\nu$ lexicographically. Write $\Delta(x,y)$ for the first coordinate of disagreement. On triples $x<y<z$ record the comparison between $\Delta(x,y)$ and $\Delta(y,z)$, which cannot be equal for binary strings. On an increasing $2m$-tuple record $g$ on the set of first differences of its successive disjoint pairs. Other arities can be constant.

For the second construction, a homogeneous finite set of size at least three has a strictly monotone sequence of adjacent differences. Pair the elements consecutively. The differences of these pairs are distinct. Taking any $m$ of the pairs evaluates $g$ on the corresponding $m$ differences with the fixed color for arity $2m$. Thus arbitrarily long finite realizations of one sequence upstairs give arbitrarily long finite realizations of one sequence downstairs. This also transfers an actual infinite homogeneous set downstairs. Take an infinite increasing or decreasing sequence of strings by ordinary infinite Ramsey, pair its terms consecutively, and reverse the finite lists when necessary. The first differences of those pairs form the required infinite set.

Induct up the beth sequence for $\alpha<\lambda^+$, using the union construction at limits of cofinality at most $\lambda$. Restriction gives failure on every smaller cardinal, proving the calculation.

**Apply the calculation.** If $\beth_\mu=\mu$, then for every infinite $\lambda<\mu$ we have $\beth_{\lambda^+}<\mu$. Apply the upper bound to the small coloring in §3. Conversely **P** and §4 imply $\beth_{\lambda^+}\le\mu^+$ for every such $\lambda$. These beth numbers are limit cardinals, so each is at most $\mu$. Taking the supremum gives $\beth_\mu\le\mu$ and hence equality.

## 6. One infinite diagram and strict separations

Section 4 gives $\kappa\to(\omega)^{<\omega}_\lambda$ for all infinite $\lambda<\mu$ from **I**. If the relation failed at $\mu$, the first-difference construction of §5 applied to a coloring without an infinite homogeneous set would make it fail at $2^\mu$, hence at $\kappa$. This gives (2) and completes the equivalence.

For clarity about strength, let $E(\lambda)$ be the least cardinal $\rho$ satisfying $\rho\to(\omega)^{<\omega}_\lambda$, if one exists. It is strictly above $\lambda$ by the singleton test and is strongly inaccessible. Indeed the first-difference argument excludes $\rho\le2^\nu$ for any infinite $\nu<\rho$. If $\rho$ were singular, partition it into $\operatorname{cf}(\rho)$ smaller pieces. Use a bad coloring on each piece and one on the index set, available by minimality. On a finite subset record the index-set color of the pieces met, the bit saying whether all points are in one piece, and in that case the local color. Pair homogeneity forces an infinite homogeneous set either into one piece or onto infinitely many different pieces, both impossible.

Thus (2) says exactly that for every infinite $\lambda<\mu$ the cardinal $E(\lambda)$ exists below $\mu$. This specifies the partition strength without any convention about the terminology for Erdős cardinals.

Here are three settings separating the statements.

| Choice of $\mu$ | F | P | I |
|---|---|---|---|
| $\beth_\omega(\theta)$ for strongly compact $\theta$ | Yes | No | No |
| Least beth fixed point strictly above strongly compact $\theta$ | Yes | Yes | No |
| Supremum of a strictly increasing $\omega$-sequence of strongly compact cardinals | Yes | Yes | Yes |

In the first row, $\mu=\beth_{\theta+\omega}$ since $\theta$ is strongly inaccessible. We have $\theta+\omega<\mu$, so $\beth_\mu>\mu$. In the second row, iterate $\alpha\mapsto\beth_\alpha$ starting at $\theta+1$ and take the supremum of the first $\omega$ iterates. It is a singular strong limit of cofinality $\omega$. There is no strongly inaccessible strictly between $\theta$ and $\mu$, since every strongly inaccessible is a beth fixed point. Thus $E(\theta)$ cannot lie there. In the last row, for any $\lambda<\mu$ take a strongly compact cardinal between them. It is measurable, hence Ramsey [3], which gives (2). In all three rows (U) holds.

In the middle row there is a single coloring with **one fixed list of colors that works at every finite size**, yet no infinite diagram exists in that coloring for any choice of list.

## 7. What the two-color rule forces and what it costs

**Two colors are necessary at a level, and adjacent levels cannot in general share any color.** Take a coloring by the first disagreement coordinate of distinct length-$\mu$ binary strings assigned to the vertices, together with the direction of the split. Add an injective column coordinate. All this still uses only $\mu$ colors. Two edges of an increasing two-edge path cannot have the same color, since the middle string would need both bits at the same coordinate. Each of $p_n,q_n$ enters every level-$n$ vertex, including the sources of both colors at level $n+1$. Thus adjacent palettes are disjoint in every realization in this coloring. This argument makes no claim about nonadjacent levels.

### An equivalent version with partial maps and one top vertex

There is a formulation closer to an algebraic law. It uses all deletion positions, which lets the intermediate vertices disappear from the statement. Keep (U) for the equivalence to the two-end version.

Start with **any** family of partial maps $d_p$ on $\kappa$, indexed by $p<\mu$, such that for each $v$ the assignment $p\mapsto d_p(v)$ bijects the indices defined at $v$ with the predecessors of $v$. Equivalently these maps are the inverse columns of a column-injective coloring.

Choose an index $a_{n,i}$ for each $1\le i\le n$, $n\ge2$, and abbreviate $D_{n,i}=d_{a_{n,i}}$. Require $a_{2,1}\ne a_{2,2}$. A vertex $v$ works at height $N$ if every descending evaluation starting at $v$ with the first index successively $N,N-1,\ldots,2$ is defined, and at each reached vertex $w$ at level $n\ge3$, including the top when applicable,

$$
D_{n-1,i}D_{n,j}(w)=D_{n-1,j-1}D_{n,i}(w)
\qquad(1\le i<j\le n). \tag{4}
$$

This is the usual identity for face maps of a simplex [4]. Composition acts from right to left. For each system of partial maps, ask for one of the following.

- **F:** For each finite $N$, choose the indices and a top vertex working at height $N$.
- **P:** Choose the indices once, and find a working top vertex $v_N$ for each $N$.
- **I:** In addition to **P**, require $D_{N+1,N+1}(v_{N+1})=v_N$ for all $N\ge1$.

The strengthened diagrams from §3 immediately give the corresponding map statements. Conversely, start at $v_N$ and delete the positions outside a desired nonempty subset $S$ of the $N$ indices, always numbering the remaining positions in increasing order. Equation (4) permits any swap of consecutive deletions, so the endpoint $x_S$ is well defined. Any two singleton endpoints are different by considering their common two-element face and $a_{2,1}\ne a_{2,2}$. Two distinct equally sized faces cannot coincide either, since applying all deletions to either vertex would give the same set of singleton descendants. In **I**, the top-vertex condition makes the endpoints agree as $N$ increases.

The resulting faces need not be lexicographically ordered and different ranks might overlap. The reverse proof in §4 only uses the specified downward edges and distinctness within the block rank $b$. It therefore applies unchanged. Its necessary conditions imply the original ordered diagrams under (U), as proved in §§3–6. For **F** the ordered diagrams already follow from (U). This proves the equivalences at the level of universal assertions, without claiming that an individual map solution has all the extra order properties.

### The relation to reconstruction

Recall

$$
D_c(p,q)=\{c(a,b):a<b<v,\ c(a,v)=p,\ c(b,v)=q\}.
$$

For $|T|=n\ge3$, let $u=x_{T^-},v=x_{T^+}$ and $r=c(u,v)$. Then

$$
r\in D_c(p_n,q_n),\qquad q_{n-1}\in D_c(p_{n-1},r).
$$

The second formula uses the common middle face $x_{T^-\cap T^+}$ below $u$ and $v$. The diagram simultaneously realizes these deductions with the same vertices wherever their subsets agree. Passing to the sets $D_c$ alone forgets that information.

### A separate two-round calculation

In the last row of §6 the following holds for every column-injective $c$. Write $D_c[S]=\bigcup_{s,t\in S}D_c(s,t)$. Then

$$
\exists p,q\qquad |D_c[D_c(p,q)]|=\mu.
$$

Begin with $A,\lambda$ of §3. On each pair $a<b$ in $A$ choose a label $g(a,b)=(p,q)\in\lambda^2$ occurring on those rows in unboundedly many later columns. Choose a strongly compact $\theta'$ between $\lambda$ and $\mu$ and a uniform $\theta'$-complete ultrafilter on $A$. Each row of $g$ is constant on an ultrafilter-large set of later points. Some one value $(p,q)$ works on a set $X$ of $\kappa$ rows. For any $a<b$ in $X$, choose a common later $v$ with $g(a,v)=g(b,v)=(p,q)$. Now $c(a,v),c(b,v)\in D_c(p,q)$, so $c(a,b)\in D_c[D_c(p,q)]$. The edges of $X$ have $\mu$ colors by column injectivity. This even gives a common $v$ for any fixed finite set of rows.

A coloring with every individual $|D_c(p,q)|<\mu$ always exists. Recursively at column $v$, use injective slots. A color in slot $\xi$ records $\xi$ and, for each earlier occupied slot, the least $i<\delta$ with the already assigned color between the two occupants below $\lambda_i$. Mark vacancies separately. There are only $\mu$ codes by the strong limit property. Two incoming colors determine a bound $\lambda_i$ on all possible outputs by reading the longer list. Hence the second round can be essential.

## 8. The arithmetic question

These results separate two kinds of coherence on a diagram specified by two local operations. All the universal statements still quantify over colorings of $[\mu^+]^2$. Even **F** is infinitary in this respect.

For an ordinary finite ambient graph with $q$ colors and equality requirements only, a monochromatic clique of size $2^N-1$ suffices. Ordinary finite Ramsey bounds already give this. If instead all columns must be injective, there are at most $q+1$ vertices and coloring by the earlier endpoint avoids the diagram on three indices throughout that range. So neither direct replacement produces an arithmetic independence result. The unresolved step is to find a natural finite process that enforces the sharing of faces, with a meaningful unbounded statistic, without simply imposing the infinite coloring assertion.

## References and attribution

1. Saharon Shelah, [*Two cardinal models with gap one revisited*](https://arxiv.org/abs/math/0404149), §2, especially Claims 2.1–2.2. The two-row witnesses on all pairs of a finite set are already there. Section 3 above iterates the common-column construction.
2. Alexei Kolesnikov and Chris Lambie-Hanson, [*The Hanf number for amalgamation of coloring classes*](https://arxiv.org/abs/1409.2508), especially §§1–2 on diagrams, ranks and bounds. Section 5 gives a direct proof of the precise partition calculation used here.
3. John L. Bell, [*Measurable Cardinals*](https://publish.uwo.ca/~jbell/Measurable%20Cardinals.pdf), the Ramsey cardinal definition and Theorem 8 on measurability implying Ramseyness.
4. Emily Riehl, [*A leisurely introduction to simplicial sets*](https://math.jhu.edu/~eriehl/ssets.pdf), §2, especially the face identities following (2.3).

The specific formulation (1), the bounded-slot decoding with blocks, and the resulting three-way comparison are my deductions in this note. The references supply background and methods. I have not located an earlier statement of the exact same reduction.
