> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/five-vertex-identities.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Five vertices and the failure of almost disjointness

*Research note, 23 December 2026*

This note studies finite patterns of equal edge colors on large ordered sets. The main calculations are the five-vertex equivalence in §2, the reconstruction equivalence in §4, and two finite classification results in §§5–6. I derived these formulations from the cited work. I have not established priority or obtained independent verification. The large-cardinal conclusions apply to infinite coloring statements. Section 7 explains what breaks when the ambient graph is made finite.

## 1. The pattern

Work in ZFC. Unless otherwise stated, $\mu$ is a singular strong limit cardinal, $\delta=\operatorname{cf}(\mu)$, and $\kappa=\mu^+$. In particular, $2^\tau<\mu$ for every cardinal $\tau<\mu$. Fix increasing infinite cardinals $\lambda_i$ for $i<\delta$ cofinal in $\mu$.

Write $c(a,x)$ for the color of $\{a,x\}$, where $a<x$ and $c:[\kappa]^2\to\mu$. An ordered pattern specifies finitely many vertices in order and requires certain edges to have equal colors. Different names may receive equal colors. A pattern is **unavoidable** if every coloring contains it.

Let $W_\mu$ assert that there are always $a<b<d<x<y$ with

$$
c(a,x)=c(b,y),\qquad c(b,x)=c(d,y).
$$

The required entries are shown below. Blank entries are unconstrained.

| Row | Column $x$ | Column $y$ |
|---|---|---|
| $a$ | $p$ | |
| $b$ | $q$ | $p$ |
| $d$ | | $q$ |

For fixed $p,q$, put a directed edge $a\to b$ in $G_{pq}$ if $a<b$ and **unboundedly many** $x>b$ satisfy $(c(a,x),c(b,x))=(p,q)$. Write $\chi$ for the chromatic number of the underlying undirected graph. A directed two-edge path in one such graph realizes the pattern, since we can choose the two columns in order above all three rows.

## 2. An exact equivalence and a chromatic dichotomy

Shelah's $\mathrm{ADS}_\mu$ asserts that there are unbounded sets $A_a\subseteq\mu$ of order type $\delta$, for $a<\kappa$, such that for every $v<\kappa$ there are cutoffs $g_v(a)<\mu$ for $a<v$ making the tails $A_a\setminus g_v(a)$ pairwise disjoint. The cutoff can depend on the whole initial segment. The convention is that $A\setminus t$ retains the points at least $t$. See [1].

**Theorem 1.** $W_\mu$ is equivalent to $\neg\mathrm{ADS}_\mu$. More precisely, put

$$
K(\mu)=\min_c\ \sup_{p,q<\mu}\chi(G_{pq}).
$$

Then $K(\mu)=2$ if $\mathrm{ADS}_\mu$ holds, and $K(\mu)=\mu$ otherwise. These conclusions are unchanged if we restrict to colorings injective down each column.

**Proof from disjoint tails.** For $a<x$, take $c(a,x)$ to be the first member of $A_a$ at least $g_x(a)$. This is injective in each column. In the displayed pattern, $p\in A_a\cap A_b$ and $q\in A_b\cap A_d$. If $p\ge q$, then $p$ belongs to both tails at column $x$. If $q\ge p$, then $q$ belongs to both tails at column $y$. Either case is impossible. Thus no vertex of $G_{pq}$ has both an incoming and an outgoing edge. Each graph is bipartite. For any coloring, some $G_{pq}$ has an edge by fixing two rows and using the regularity of $\kappa$.

**Proof from uniformly small chromatic numbers.** Suppose for a given $c$ all $G_{pq}$ have proper vertex colorings $h_{pq}$ using a fixed infinite $\tau<\mu$. For $a<\kappa$ put

$$
t_i(a)=(h_{pq}(a))_{p,q<\lambda_i}.
$$

At each level $i$ the number of profiles is at most $\tau^{\lambda_i}<\mu$. Encode the pairs $(i,t_i(a))$ by ordinals in $\mu$, placing successive levels in successive disjoint intervals. This fits because the sum of the sizes of any initial segment of fewer than $\delta$ levels is less than $\mu$. Use nonempty intervals. Let $A_a$ consist of the codes for $a$ at all levels. It has order type $\delta$ and is unbounded in $\mu$.

Fix $v<\kappa$. For all $a<b<v$ and $p,q<\mu$ discard the bounded sets of witnesses $x$ to the corresponding color pair whenever the witness set is bounded. There are at most $\mu$ such sets, so their union is bounded in $\kappa$. Take one column $x>v$ above this union. For each $a<v$ pick $i_a$ with $c(a,x)<\lambda_{i_a}$. If $a<b<v$ and $i\ge\max(i_a,i_b)$, then $(a,b)$ is an edge of $G_{c(a,x),c(b,x)}$ and the corresponding coordinate separates $t_i(a)$ and $t_i(b)$. Cutting the sets at their respective levels $i_a$ gives disjoint tails, as required.

In particular, if a coloring avoided the five vertices, every $G_{pq}$ would have no directed two-edge path, hence would be bipartite. This proves the equivalence and the lower bounds.

**Sharp upper bound.** Choose distinct binary strings $\eta_a$ of length $\mu$ and let $d(a,b)$ be the least $i$ where their restrictions to $\lambda_i$ differ. For each $x$ inject its predecessors into $\mu$ by $e_x$. Color $a<x$ by the slot $e_x(a)$ together with the list of $d(a,b)$ at all occupied slots $e_x(b)<e_x(a)$, using a blank symbol at vacant slots. This takes at most $\mu$ colors since each individual list length is below $\mu$ and $\mu$ is strong limit. For a fixed pair of incoming colors, the larger slot's list determines $d(a,b)$. Hence for each nonempty $G_{pq}$ there is a fixed $i$ such that $a\mapsto\eta_a\upharpoonright\lambda_i$ is a proper coloring. It uses fewer than $\mu$ colors. This proves the asserted upper bound even with injective columns. $\square$

**Consequences.** The supremum in the second case need never be attained by any one pair in a minimizing coloring. But for every coloring and every infinite $\tau<\mu$, some *single pair* gives a graph of chromatic number greater than $\tau$. That graph contains directed increasing paths of every finite length. Otherwise, the length of the longest path ending at each vertex would be a proper coloring with finitely many colors. Thus the five-vertex assertion already forces arbitrary finite repetitions with one fixed pair of letters, and an arbitrary prescribed finite number of witnesses for each step.

## 3. Set-theoretic strength

Assume $\delta<\theta<\mu$ with $\theta$ strongly compact. A uniform $\theta$-complete ultrafilter $U$ on $\kappa$ exists by extending the filter of complements of sets of size less than $\kappa$. For each $a$, some $i$ satisfies $\{x>a:c(a,x)<\lambda_i\}\in U$. By completeness one $i$ works on a set of rows $A\in U$. Write $\lambda=\lambda_i$. Every finite set of rows from $A$ has $\kappa$ many common later columns with colors below $\lambda$ on all those rows.

For each ordered pair of rows in $A$, choose a color pair below $\lambda$ occurring cofinally on those rows. Erdős–Rado gives a homogeneous triple because $2^\lambda<\mu$. This gives $W_\mu$ and also Shelah's six-vertex pattern, which uses the third pair of rows as well. This is the argument of [2, §2].

For the lower bound, let $\mathrm{Tr}_\mu$ be the **upward** two-cardinal transfer property. Every first-order sentence with a model of size $\aleph_1$ and distinguished predicate of size $\aleph_0$ has a model of size $\mu^+$ with that predicate of size $\mu$. This differs from elementary-submodel versions of Chang's conjecture.

The five-vertex pattern is avoidable at $(\aleph_1,\aleph_0)$. Take $\aleph_1$ infinite almost disjoint subsets of $\omega$, for example the sets of initial segments of distinct binary reals encoded as integers. Every countable subfamily can be made disjoint by deleting a finite initial part from each set, by enumerating the subfamily and removing overlaps with its finitely many predecessors. Apply the first construction in §2.

Avoidance can be stated in a single first-order sentence with a linear order of the vertices, a palette and an injection of each proper initial segment into the palette. Require the domain to be the disjoint union of the vertices and the palette. In any transferred model one can extract a strictly increasing sequence of $\mu^+$ vertices, since the union of at most $\mu$ bounded initial segments has size at most $\mu$. Restricting the coloring to that sequence preserves avoidance. Thus $\mathrm{Tr}_\mu$ implies $\neg W_\mu$. By [3, §§2.3–2.8], Jensen's $\square_\mu$ implies $\mathrm{Tr}_\mu$. Steel's Theorem 0.1 [4] now gives

$$
W_\mu\ \Longrightarrow\ \neg\mathrm{Tr}_\mu\
\Longrightarrow\ \neg\square_\mu\
\Longrightarrow\ L(\mathbb R)\models\mathrm{AD}.
$$

This is a lower bound, with no claim of a reverse implication. In particular, the assumption that $W_\mu$ holds for some singular strong limit has consequences for ordinary arithmetic via determinacy. All quantification over colorings at $\mu^+$ remains in the hypothesis.

**A fixed cardinal.** One can even take $\mu=\beth_\omega$ in a relative consistency result. In a model where $\aleph_\omega$ is strong limit and Chang's conjecture $(\aleph_{\omega+1},\aleph_\omega)\twoheadrightarrow(\aleph_1,\aleph_0)$ holds, we have $\beth_\omega=\aleph_\omega$ and $W_{\beth_\omega}$ holds. For if an ADS family existed, use countably many functions to enumerate the countable sets $A_a$. Chang's conjecture gives a substructure containing uncountably many indices but only countably many points of $\mu$. All the sets indexed there are contained in those countably many points. The indices are bounded below $\mu^+$, so one initial segment would have to admit uncountably many disjoint nonempty tails in a countable set, an impossibility. The relative consistency input is discussed in [7]. In $L$, square instead gives a coloring avoiding the pattern.

## 4. A second statistic measures two-cardinal transfer

Require $a\mapsto c(a,v)$ to be injective at every $v$. For colors $p,q$ define

$$
D_c(p,q)=\{c(a,b):a<b<v,\ c(a,v)=p,\ c(b,v)=q\}.
$$

Here even a single witness counts. The question is whether the two colors seen from a common later vertex determine the earlier edge.

**Theorem 2.** The minimum over these colorings of $\sup_{p,q}|D_c(p,q)|$ is $1$ if $\mathrm{Tr}_\mu$ holds and $\mu$ otherwise. In the second case there is still a coloring with every individual $|D_c(p,q)|<\mu$.

**Transfer gives a single-valued operation.** At $\omega_1$ assign each vertex $v$ an injection of its predecessors into the natural numbers. Recursively in $v$, color $a<v$ by its slot and a finite record of all previously assigned edge colors between occupied slots up through that slot, including the order of those vertices. Use a fixed coding of finite records by natural numbers. The record at the larger of two slots recovers the edge color between their occupants. The existence of this coloring with a single binary decoding operation is first order. The argument in §3 transfers it to $\mu^+$.

**Any uniform bound below $\mu$ gives transfer.** Suppose $|D_c(p,q)|\le\tau<\mu$ for all pairs. Enlarge $\tau$ to an infinite cardinal if necessary. Close the initial palettes $\lambda_i$ under all outputs of $D_c$, using countably many iterations of adjoining all outputs at once. This gives increasing palettes $P_i$ covering $\mu$, each of size at most $\max(\tau,\lambda_i)<\mu$.

Write $a R_i b$ if $a<b$ and $c(a,b)\in P_i$. If $a<b<v$ and $a R_i v$, $b R_i v$, then $a R_i b$. Each vertex has at most $|P_i|$ predecessors. The transitive closure $S_i$ still has at most $|P_i|$ predecessors per vertex, by counting finite backward paths. It also retains the common-upper-vertex rule. Given two increasing paths to a common vertex, shorten them by comparing their penultimate vertices using the rule and keeping the smaller penultimate vertex's edge to the larger. If the penultimate vertices coincide, truncate both paths there. Iterate until one path has length zero.

Set $C^i_b=\{a:a S_i b\}$. These sets increase with $i$ and cover $b$. Transitivity and the common-upper-vertex rule give

$$
b\in C^i_v\quad\Longrightarrow\quad C^i_b=C^i_v\cap b.
$$

At fixed $i$ the order types of all $C^i_b$ are bounded by $|P_i|^+<\mu$. These are exactly the requirements of the sufficient criterion for $\square^a_\mu$ in Shelah [3, Remark 2.5]. Theorem 2.3 there yields $\mathrm{Tr}_\mu$. This proves the dichotomy. In the terminology of [5], the threshold for first appearing in an $S_i$ is a locally small subadditive coloring.

**Why no individual pair needs $\mu$ outputs.** Use the slot-and-list coloring from §2 with one modification. At stage $v$, for each pair $a,b<v$ record the least $i$ such that the already assigned color $c(a,b)$ is below $\lambda_i$, in place of the first difference of the binary strings. Fix the coding into $\mu$ before the recursion. Each pair of incoming colors now determines a bound $\lambda_i<\mu$ on all its possible outputs.

**An equivalent formulation with finite paths.** Say a signed word records the edge colors along a path and whether each edge is traversed upward or downward. In the single-valued construction, the decoder can also report the relative order of two predecessors. For a fixed start $b$ and word, there is at most one endpoint $a<b$ reachable with all internal vertices above $b$. Indeed, reduce each local maximum to the edge between its neighbors, whose direction and color are determined. Equal neighbors cancel the detour. Choose the leftmost peak each time. Once only a downward edge remains, column injectivity gives its unique lower endpoint.

Conversely, suppose some coloring has this uniqueness property. For each $i$, use only edges colored below $\lambda_i$. Put $a\in C^i_b$ when $a<b$ and there is an undirected path from $b$ to $a$ staying at or above $a$. Connectivity gives coherence directly. From any starting vertex there are at most $\lambda_i$ choices of a first new minimum, one for each signed word with interior above the start, by taking simple paths. Splitting a simple path at successive new minima bounds $|C^i_b|$ by $\lambda_i$. The sets cover $b$ as $i$ increases. The same argument with [3] gives transfer.

Thus the failure of transfer can also be expressed by the inevitability, for every coloring, of two finite paths with the same start and signed word but different lower endpoints and all internal vertices above the start.

## 5. What can be classified by finite tests?

### Two layers under strong compactness

Take a finite matrix with ordered rows and ordered columns, all row vertices before all column vertices. Entries are names of colors or blanks. Reuse of a name requires equality. Make a directed graph on names by putting $p\to q$ whenever $p$ appears above $q$ in a column, ignoring blanks. Repetition within a column gives a loop.

**Theorem 3.** Under the hypothesis of §3 with a strongly compact $\theta$, the matrix is unavoidable exactly when this directed graph is acyclic.

For necessity, there is a single linear order of size $\mu$ into which all ordinals below $\mu^+$ embed. Use binary strings of length less than $\mu$ with a terminal symbol between 0 and 1 in lexicographic comparisons. To embed an ordinal $v$, assign distinct slots below $\mu$ to its elements. For the point in slot $\xi$ record, at each occupied earlier slot, whether that point lies to the left or right of the earlier occupant. Put 0 at unoccupied slots. End at $\xi$. This is order preserving, as seen at the first distinguishing slot. There are at most $\mu$ strings because $\mu$ is strong limit. Color each column by such an embedding. All required comparisons must then be consistent.

For sufficiency, linearly order the $k$ names compatibly. The case of no names is immediate. Using the set $A$ of §3, assign to each increasing $k$-tuple of rows from $A$ a vector of $k$ colors below $\lambda$ attained by unboundedly many later columns. The Erdős–Rado theorem gives an arbitrarily large finite homogeneous set of rows, since every finite Beth iterate of $\lambda$ is below $\mu$. Place the actual rows with at least $k$ spare rows before, between and after. For each desired column, pad its list to a $k$-tuple using spare rows so each named entry occurs at its designated position. Use a fresh witness above all previously chosen vertices. This realizes the matrix.

### Full columns at the countable palette

Consider the special case where each column names $p_1,\ldots,p_k$ in exactly this order on some increasing $k$-tuple of rows. Other entries are blank. Names are distinct as symbols. At $(\aleph_1,\aleph_0)$ there is another exact finite test.

**Theorem 4.** Such a matrix is unavoidable precisely if every two tuples share rows only as an identical initial segment. In other words, a row common to two tuples must have the same position in both and their prefixes through that position must agree.

For necessity, refine the finite-record coloring from §4 with the first differing bit of distinct infinite binary strings attached to the vertices, and the direction of the change at that bit. Include the refined earlier colors in the records. A fixed color cannot occur on both edges of an increasing two-edge path. The color of the edge between positions $i<j$ in any tuple is determined by $p_i,p_j$. A row occurring at different positions in two tuples would therefore be in the middle of a forbidden equal-colored path. A row shared at position $j$ forces all earlier positions to agree by incoming injectivity.

For sufficiency, color every increasing $k$-tuple by a vector of incoming colors it sees cofinally often from future columns. There are countably many vectors. Recursively give each shorter prefix a vector attained by uncountably many immediate extensions, working from length $k-1$ down to the empty prefix. Starting with the empty prefix's vector, realize all required prefixes in the prescribed row order. A shared row has a unique required prefix, so one can always choose its value above all previous ones while keeping that vector. Finally choose the column witnesses in order. This argument for sufficiency works with $\mu$ colors at every $\mu^+$.

For $k=2$ the test says that the required directed edges on rows form disjoint outward stars, with isolated vertices allowed. Strong compactness permits every graph with edges directed according to the row order.

## 6. Five is minimal, even allowing arbitrary ordered patterns

Consider only demands of equality, with no prescribed inequalities, on at most four ordered vertices. Any such pattern unavoidable at a singular strong limit pair $(\mu^+,\mu)$ is already unavoidable at $(\aleph_1,\aleph_0)$.

To prove this, use the product of two colorings at $\mu^+$. One is the increasing column coloring from §5. The other labels each edge with the common binary prefix of its endpoints up to their first difference and the orientation of that split. Use distinct strings of length $\mu$. Both palettes, and hence their product, have size at most $\mu$.

An equal-color class cannot repeat a target or contain a directed two-edge path. If two edges sharing a source have the same color, any edge between their targets splits strictly later in the binary tree. There are two possibilities.

1. **Some two disjoint edges have the same color.** At the first binary split of the four vertices, these two edges must both cross, in the same direction. Indeed, they have the same splitting node and use all vertices. This divides the vertices into two pairs. The two internal edges split in different subtrees and cannot repeat. The remaining crossing edges could repeat only if both go in the same direction. This would put both sources before both targets, and require the two colors to occur in opposite orders down the two columns. The increasing column coloring forbids that. Thus the only equality is the original disjoint pair.
2. **Every repeated pair shares its source.** All demands are met by making the color depend only on the earlier vertex.

Both possibilities are unavoidable already at $(\aleph_1,\aleph_0)$. For the first, each source has a color occurring unboundedly often to its right. Uncountably many sources have the same such color. Pick the four vertices in the required order, choosing sources from that set and targets from the appropriate unbounded witness sets. For the second, select the first vertex and thin its future to an uncountable monochromatic neighborhood, then repeat. Fewer than four vertices are covered by adding unconstrained vertices. This proves minimality in the stated ordered setting. As a check, the two cases permit 13 of the 203 partitions of the six edges. There are ten ways to group edges by common source (five partitions at the first source times two at the second), and three choices of disjoint pair.

## 7. The obstacle to a purely finite version

On $6q+1$ ordered vertices with $q\ge1$ colors, $W$ is forced by counting. Take the first $3q$ vertices as rows and the last $3q+1$ as columns. In each column mark every occurrence of each color except its first and last occurrences in the row order. At least $q$ entries per column are marked. There are only $3q^2$ row–color pairs, so two columns have the same marked color at a row $b$. Take an earlier occurrence in the first column and a later one in the second. This gives $W$, even with all four entries the same color.

If instead every column must be injective, a finite $q$-color instance has at most $q+1$ vertices, and coloring by the earlier endpoint avoids $W$ all the way up to that bound. With the same coloring the reconstruction operation is just the first projection.

There is also a useful limit to the two-layer approach. By Theorem 3 the entire finite pattern collection under strong compactness, with rows before columns, is decidable by an elementary acyclicity test. An arithmetic analogue with high strength would need additional structure. One concrete question is how to characterize the unavoidable diagrams in which a vertex used as a column can later serve as a row. The simple order test alone fails there. For instance, requiring the same color on $(a,b)$ and $(b,d)$ imposes no comparison within a column but is ruled out by the binary splitting coloring.

## References

1. S. Fuchino and A. Rinot, [*Openly generated Boolean algebras and the Fodor-type reflection principle*](https://www.impan.pl/shop/publication/transaction/download/product/89277#page=7), §2, (2.7)–(2.8), for the definition of Shelah's ADS.
2. S. Shelah, [*Two cardinal models with gap one revisited*](https://arxiv.org/abs/math/0404149), especially Claims 2.1 and 2.2 for the underlying common-witness construction, and Question 0.9 on finite generation and recursiveness.
3. S. Shelah, [*“Gap 1” two-cardinal principles and the omitting types theorem for L(Q)*](https://shelah.logic.at/files/95380/269.pdf), properties I and IV, Theorem 2.3, Remark 2.5 and §2.8.
4. J. R. Steel, [*PFA implies AD in L(ℝ)*](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/pfa-implies-adl/7991CE48E490CFD591C3039F2D6D2240), Theorem 0.1.
5. C. Lambie-Hanson and A. Rinot, [*Knaster and friends III: Subadditive colorings*](https://www.assafrinot.com/files/paper36.pdf), Definitions 3.1 and 3.11 and Lemmas 3.14 and 3.38.
6. M. Gilchrist and S. Shelah, [*Identities on cardinals less than ℵω*](https://shelah.logic.at/files/95927/491.pdf), §§1–2, for ordered and unordered identities, duplication and prior work at the countable palette.
7. M. Golshani and S. Shelah, [*Usuba's principle UB can fail at singular cardinals*](https://arxiv.org/abs/2107.09339), introduction and discussion before Corollary 3.9, citing Levinski, Magidor and Shelah for Chang's conjecture at $\aleph_\omega$.
