> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/woodin-matrix-copies.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped; working-process remarks restated or cut. Not peer reviewed.

# How far can a graph copy its own Boolean matrices?

26 December 2026 · Large cardinals project · Research proof draft

**Proposed calibration.** Let $T$ be Gödel–Bernays set theory with global choice and the semi-weak Vopěnka principle for classes (SWVP). My proposed result for the finite question $F$ below is

$$
\boxed{\quad \mathsf{PA}\ \vdash\ F\ \longleftrightarrow\ \operatorname{Con}(T).\quad}
$$

I give the model constructions first, then the arithmetic reduction in §8. In particular the constructions give the equivalence over ZFC independently of the weak-base details. The reference point is [Trevor Wilson, Theorem 1.6](https://arxiv.org/pdf/1907.00284#page=3), which identifies SWVP with **Ord is Woodin** over GB with choice. The class quantifiers have ordinary two-sorted first-order semantics. A single Woodin cardinal suffices for the upper bound on $F$ by Wilson's local observation, or directly by §4.

There is a substantial distinction between the class principle and the existence of a Woodin cardinal. At a Woodin $\delta$, the sets of rank below $\delta$ with all their subclasses give a model of $T$. The lower bound here concerns consistency of the former class theory. It does not give consistency of the existence of a Woodin cardinal. The calibration also concerns consistency only. The finite question has a primitive recursive size cap and is $\Pi^0_1$.

On the full algebra of binary matrices on an infinite cardinal, the copy rule alone characterizes Woodinness (§7). In the finite problem the new feature is a copy that acts on a matrix product **even at intermediate vertices it skipped**. Its point map itself becomes one of the matrices. The graph has to reproduce prefixes of the resulting rows. Each matrix gets one first moved point that must work however long a prefix we insist on preserving. If the point can be chosen after the length is known, a sequence of measurables suffices. If we omit copying, ZFC suffices.

These are proposed proofs, without independent verification or a priority claim. The finite checker verifies examples. The parts most worth auditing are the uniform bound in §5, the use of class parameters in §6, the single-matrix encoding in §7 and the proof translation in §8.

## 1. The finite question

Use a nonempty finite linearly ordered vertex set $X$ with least vertex $0$ and a simple undirected graph $G$ on it. A matrix is a subset of $X^2$. Write $O$ for strict order, $D_x=\{(x,x)\}$, and $A(x,y)$ for a bit. The operations are complement, intersection, transpose and Boolean product. A product has a stored matrix $P(A,B)$. Its entries are checked on progressively larger squares. This is the only matrix operation with an unfinished boundary.

Begin with the vertex $0$ and the two matrices $O,G$. In each round let $I,\mathcal A$ be the vertices and matrices available at its start. Keep them and do the following simultaneously. Additions become available next round. Each named choice or operation is single-valued throughout the board. Equal matrices have the same name, including when obtained in different ways.

1. **Calculate.** Add $D_x$ for $x\in I$, and add the four operation results for all arguments from $\mathcal A$. Complement, intersection and transpose are exact on $X$. For $A,B\in\mathcal A$ and $x,y\in I$ require
   $$
   P(A,B)(x,y)=1\quad\Longleftrightarrow\quad
   \exists z\in X\ \big(A(x,z)=B(z,y)=1\big).
   $$
   Add the first such $z$ on success. For each $A\in\mathcal A$ add both coordinates of its lexicographically first 1, if present. For each $x\in I$ also add the column of its first 1 in row $x$, if present.
2. **Repeat a row.** For $A\in\mathcal A$ and $x,t\in I$, add a chosen $v>t$ satisfying
   $$
   G(v,y)=A(x,y)\qquad(y\le t).
   $$
   All prefixes and squares include their endpoints. They refer to the full order $X$.
3. **Copy.** For each $R\in\mathcal A$ add its chosen $k_R>0$. For every $t\in I$ use the copy $(e,H)$ assigned to $(R,t)$. Add its graph matrix $E$ and all $H(A)$ for $A\in\mathcal A$. On $I\cup\{k_R\}$ each row $E(x,-)$ must have exactly one 1, at $e(x)$. Add these values. On that domain require $e$ strictly increasing, fixing points below $k_R$, and require
   $$
   e(k_R)>\max(k_R,t),\qquad
   H(R)\upharpoonright[0,t]^2=R\upharpoonright[0,t]^2,\qquad H(O)=O.
   $$
   Require $H$ to commute with the four matrix operations and with point matrices,
   $$
   H(D_x)=D_{e(x)},\qquad H(P(A,B))=P(H(A),H(B)),
   $$
   and likewise for the three other operations. Test every equation for which both paths have been calculated this round. Precisely, for a matrix operation $f$ test on old arguments if $f(\vec A)$ and all $H(A_i)$ are old. For the point equation test on $x\in I$ if $D_x\in\mathcal A$ and $e(x)\in I$. The final results need only be available at the end of the round. Tested equalities are equality of full matrices.

**$F$ asks whether every positive number of rounds is possible.** A witness consists of the order, graph and finite tables of choices above. No challenger supplies a predicate, ordering of proof tasks, score or program. A shift chosen for an earlier matrix is an ordinary matrix on the next round. In particular it gets its own first moved point and copies.

For an explicit bounded version use $b_0=4,\ b_{i+1}=100(b_i+1)^6$ and $|X|\le b_{n+1}$ at depth $n$. This cap is redundant. If the total available vertices and matrices is at most $b$, each of the finitely many kinds of additions above uses at most four old arguments, with a bounded number of outputs per argument list. The displayed recurrence suffices. After $n$ rounds retain the available vertices and one distinguishing pair of coordinates for every pair of distinct available matrices, using at most $b_n+2b_n^2$ vertices. Restrict all matrices to this square. Positive product tests retain their chosen intermediate points, negative tests persist and pointwise operations commute with restriction. Old equality and inequality of names persist. Prefix matches, first hits and the checked graph rows persist too. This gives exactly the same rounds. All tables need entries only for calls actually made.

The product convention matters. On a finite order the assertion “every point has a larger one” fails at the top. Taking every nested product literally on the entire final board would let an uninspected endpoint change an inspected calculation. Here a product entry, once inspected, is exact and its first intermediate vertex is exposed. Entries that remain outside the inspected square are free. This freedom should be kept in mind in assessing the simplicity of $F$.

## 2. The first two sizes and the first genuine interaction

Write $m(n)$ for the minimum size when a board exists. I obtain
$$m(1)=3,\qquad m(2)=9.$$

The first round contains $0<k_O<e(k_O)$. On three vertices take $G$ empty, $k=1$, $0\mapsto0$, $1\mapsto2$, and the identity on old matrices. Ordinary full products suffice.

More generally the prefixes at the largest of $r$ available points, evaluated on those $r$ points, include the rows of $O$, its transpose and its complement as soon as those matrices are available. The transpose and the complement together give all initial segments. The strict order gives all proper final segments, and the whole set is already an initial segment. There are $2r$ distinct words. Each needs a different vertex above the largest point. Thus from the second round on the available point count at least triples. In particular $m(n)\ge 3^n$.

For nine vertices label them 0 through 8. The only edge among the first three is $0$–$2$. Give vertices 3 through 8 respectively the following neighborhoods on the first three, with bits read in order from 0.
$$000,\quad001,\quad011,\quad100,\quad110,\quad111.$$
Use no further edges. Set every $k_R=1$, use $e(0)=0$ and $e(x)=x+1+t$ for $x=1,2$, and leave other rows of $E$ blank. All $H$ are identity on the tested inputs. Use full Boolean products and the first possible repeated rows. The available counts are $(1,2),(3,12),(9,173)$ for points and matrices. The companion checker verifies every required call for these two examples. A response that leaves all matrices fixed cannot persist once $D_{k_R}$ and the image point are tested together.

Here is a calculation explaining the product. In an unlimited board let $U$ be the all-one matrix. For $D=D_k$, the product $U D U$ is $U$. The copy gives $U D_{e(k)} U=U$ as expected. Now let $E$ be the graph of $e$. It misses $k$ in its range, so $E D_k=0$ and hence $H(E)D_{e(k)}=0$. In contrast $E D_{e(k)}\ne0$ since $E(k,e(k))=1$. In fact
$$
                 H(E)(e(x),e(y))=E(x,y).
$$
This follows by multiplying by point matrices on both sides. The old shift and its image are different, and the image has to miss a specified column **on every row**, including rows outside the point image. This is information the one-way copy in the [multiple-reaches notes](../../../woodin/multiple-reaches/README.md) could leave undecided.

## 3. The unlimited algebra

Let $Q$ be the following finite first-order theory. Use an ordered point sort $X$ with least point 0, a sort $\mathcal A$ of extensional matrices on it and a sort of copies. A matrix has a binary incidence relation on points. Each copy has a point map $e$, a matrix map $H$ and a matrix $E\in\mathcal A$ equal to the graph of $e$. Quantification over copies only requires the copies described below. They need not exhaust all pairs of functions.

* The matrices include $O,G,D_x$ for every point $x$. They are closed under complement, intersection, transpose and actual relational product. $G$ is symmetric and irreflexive. Every nonzero matrix has a first nonempty row and every nonempty row has a first 1.
* For every $A,x,t$ there is $v>t$ repeating that row's prefix in $G$.
* Every copy has strictly increasing $e$ and $H$ preserves the four operations, fixes $O$ and sends $D_x$ to $D_{e(x)}$. For each $R$ there exists $k>0$ such that for **all** $t$ there is a copy with
  $$
  e\upharpoonright k=\mathrm{id},\qquad e(k)>\max(k,t),\qquad
  H(R)\upharpoonright[0,t]^2=R\upharpoonright[0,t]^2.                 \tag{1}
  $$

Here $x<k$ is the meaning of the first restriction. The points need not be externally well ordered. In this theory the set of middle points in a product is itself a row, by intersecting with the row of a transposed matrix broadcast to all rows using $U D_y$. Thus nonempty sets of middle points have first members.

**Finite passage.** From any model of $Q$ take the finitely many calls in the rules, choosing once for each repeated input. Restrict to the exposed points and the extra distinguishing coordinates of §1. This works even in an externally ill-founded model. In particular we use the model's actual products, restricted to the sample, as stored products. They are exact wherever tested.

Conversely take a nonprincipal ultraproduct of boards of increasing depth, extending unused functions arbitrarily. Keep what is generated in a standard finite number of rounds. A copy is indexed by a generated pair $(R,t)$. The limit respects the equations because every fixed computation is eventually tested. The graph of each shift belongs to the generated matrices. Middle points and row minima survive. Distinct matrix names stay distinct on generated points. Indeed $A\ne B$ gives a nonempty symmetric difference $C$. Expose both coordinates of its lexicographically first 1. This yields a differing entry. Both selections are on actual finite matrices. This is the reason for inspecting the first occupied cell of the whole matrix in addition to the first 1 in each accessible row. A product $P(U,C)$ checked only at accessible columns could still be blank if the discrepancy were confined to an unexposed column. This proves $F\leftrightarrow\operatorname{Con}(Q)$ over ZFC. Section 8 supplies the syntactic version.

## 4. Why the copies exist

I use GBC for Gödel–Bernays theory with global choice, and SWVP for the assertion that for every class sequence of directed graphs $(B_i:i\in\mathrm{Ord})$, if $B_j\to B_i$ for all $i\le j$, then $B_i\to B_j$ for some $i<j$. Arrows here are graph homomorphisms. The target theory $T$ is GBC + SWVP. It has a finite first-order axiomatization in the two sorts. See [Wilson, Definitions 1.2–1.5 and Theorem 1.6](https://arxiv.org/pdf/1907.00284#page=2) and [Williams on GBC](https://juliakw.net/research/pubs/diss/kwilliams-diss.pdf#page=18).

**Direct construction from a Woodin.** On a Woodin cardinal $\delta$ use every binary relation on $\delta$. Build an undirected graph with every bounded subset of $\delta$ appearing as the earlier neighbors of a vertex arbitrarily far out. Indeed enumerate the requirements $(t,S)$ with $S\subseteq[0,t]$ in length $\delta$ using regularity and the strong limit property. Choose strictly increasing fresh vertices above the requested $t$ and declare the edges to earlier points accordingly. For unbounded repetition of an exact earlier neighborhood, one may also include a requested lower bound on the vertex. This gives the row rule.

For $R\subseteq\delta^2$ choose $\kappa<\delta$ strong in the predicate coding $R$ through every height below $\delta$. For $t<\delta$ use an embedding $j:V\to M$ at $\kappa$ with $j(\kappa)>\max(\kappa,t)$ and agreement high enough for all ordered pairs through $t$. We may use an extender in $V_\delta$, giving $j(\delta)=\delta$. Indeed representatives for elements of $j(\alpha)$ for $\alpha<\delta$ use fewer than $\delta$ possible finite supports and functions, by inaccessibility. Functions into $\delta$ on the small bases are bounded. See [Bagaria and Lücke, proof of Theorem 1.28](https://arxiv.org/pdf/2210.07120#page=31) for this use of Woodinness and [Martin, Chapter 6](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=339) for the extender background.

Put $e=j\upharpoonright\delta$ and $H(A)=j(A)$. The graph of $e$ is available. The target is transitive and has every ordinal below $\delta$, so its products on $j(A),j(B)$ are the actual products, including at points outside $e[X]$. This verifies $Q$. The model can be taken set-sized by using the available pairs of maps on these two sets as copies.

**Upper interpretation at the precise class theory.** Work in $T$. Use Wilson's equivalence and the usual version of strength requiring $j(\kappa)$ above the requested height, as in his discussion following Definition 1.3. Take all ordinals as points and all class relations on them as matrices. Use a global enumeration of the sets. The graph construction above works by set-length recursion on each initial interval, with the same global enumeration throughout. Every needed prefix is a set by class replacement and separation.

For a class relation $R$ take one $R$-strong cardinal $\kappa$ and for each requested $t$ use a witnessing class embedding $j:V\to M$ at sufficient height. Its point action is $e(\xi)=j(\xi)$. Define the image of any class matrix by
$$
        H(A)=\bigcup_{\alpha\in\mathrm{Ord}} j(A\cap\alpha^2).
$$
For each fixed $A,j$ this definition uses set quantifiers only. The restriction to $j(\alpha)^2$ is precisely $j(A\cap\alpha^2)$, and the $j(\alpha)$ are cofinal in the ordinals. Pointwise laws follow immediately.

For the product fix $\alpha$ and bound one middle witness for every successful pair in $\alpha^2$ by an ordinal $\beta>\alpha$. Use the least successful middle and class replacement. Then
$$
 (A B)\cap\alpha^2
 =\big((A\cap\beta^2)(B\cap\beta^2)\big)\cap\alpha^2.
$$
Apply $j$ to obtain one inclusion on $j(\alpha)^2$. For the other, any middle point on the target side lies below some $j(\gamma)$ with $\gamma\ge\alpha$. Use the forward implication from the two restricted factors to the source product, carried by $j$ at that $\gamma$. This works for arbitrary parameters $A,B$ even though the requested agreement was just for $R$.

This is an interpretation of $Q$ in $T$. For precision, the copy sort can consist of class functions on sets for which the displayed definitions induce maps with the global copy laws of $Q$. These conditions can be written with class quantifiers in the domain formula of an interpretation. Forming each individual image only needs elementary comprehension. The argument never selects a class of all copies, or one class embedding uniformly in every class parameter.

## 5. Recovering bounds from one persistent first move

Work in $Q$. Call a predicate on points available if its unary or binary relation is represented by a matrix, taking a unary predicate as a diagonal. The full matrix $U$, empty matrix, identity relation $\Delta$ and all Boolean combinations are present. We write products in path order. The expression $D_x A D_y$ detects the entry $(x,y)$ and, when nonempty, equals $D_x U D_y$. Thus
$$
                   H(A)(e(x),e(y))=A(x,y).                        \tag{2}
$$

### From two coordinates to any fixed number

Here are the details allowing first-order reasoning with matrix parameters. The first neighbor operation on a matrix $A$ is $A\setminus (A O)$. Delete it and repeat to get second and third neighbors. The successor relation is $O\setminus (O O)$. There is no last point by row repetition. Every nonempty row has a first point, so successors always exist.

Construct partial functions $p,q$ on a common domain from the first three graph neighbors $a<b<c$ of a vertex.
$$
(p,q)=
\begin{cases}
(a,b)&c=b+1,\\
(b,a)&c=b+2,\\
(a,a)&\text{otherwise}.
\end{cases}
$$
Here $+1,+2$ denote successors. These are matrix expressions. For instance, if the second and third neighbor maps are $B,C$ and successor is $S$, the first case is tested by $\Delta\cap B S C^\top$. Restrict to the common domain of the three maps, obtainable from their products with $U$. The pair of projections is onto $X^2$. For distinct desired values use them in sorted order as the first two neighbors and choose the third according to orientation. For equal values $a$ use $b=a+1$ and $c=b+3$. A row with exactly these three 1s exists by Boolean combinations of point matrices and $U$. Repeat it in $G$ through $c$.

The image pair $H(p),H(q)$ is also a pair of partial functions on a common domain with every pair represented. These facts are equations, including
$$p^\top p\subseteq\Delta,\quad q^\top q\subseteq\Delta,\quad
\Delta\cap p U=\Delta\cap q U,\quad p^\top q=U.$$
There is no need for $H(G)$ to satisfy the row repetition rule.

Iterate the projections to code tuples, restricting to the domain where every component exists. For a fixed list of variables, with component maps $p_i$ on its code domain, the test $A(x_i,x_j)$ is the diagonal of $p_i A p_j^\top$ on that domain. Equality uses $\Delta$. Take Boolean operations relative to the domain. To quantify an extra variable, a code of the extended tuple projects by $p$ to the old code and by $q$ to the extra point. For a diagonal test $B$ on extended tuples the existential test is the diagonal of $p^\top B p$, restricted to old codes. This works also for free coordinates initially unused by the body. For a binary output relation use $p^\top B q$ on codes of pairs. For sentences use an unused coordinate. Parameters can be singletons.

Consequently every fixed first-order predicate on points with matrix parameters is available in the relevant arity, and for each such formula
$$
       (X,<,\vec A)\models\varphi(\vec x)
       \quad\Longleftrightarrow\quad
       (X,<,H(\vec A))\models\varphi(e(\vec x)).                   \tag{3}
$$
Indeed the same expression works on the image projections and we have (2). A definable nonempty subset of $X$ has a first point by broadcasting its diagonal with $U$. Arbitrary fixed arities can henceforth use a unique tuple code, taking the least code of each tuple. All uses of “definable” on $X$ allow any finite list of matrix and point parameters and quantifiers over points only.

Each $k$ in (1) is a nonzero limit point. An immediate predecessor would be fixed and would have to be immediately below $e(k)$ by (3). A nonzero limit therefore exists, and there is a least one.

### The two bounds

**Bounded images.** Every definable function on a subset of $[0,a]$ has bounded image. Represent its graph off row 0 by a matrix $R$. Give row 0 exactly the single 1 at $a$. Use (1) for this $R$. At a cutoff at least $a$, (3) gives the unique 1 of target row 0 at $e(a)$, while agreement gives a 1 at $a$. Thus $e(a)=a$ and $a<k$. For each nonzero argument $x\le a$ in the domain, take a cutoff above $x$ and its value $y$. As $e(x)=x$, uniqueness gives $e(y)=y$, so $y<k$. One omitted value at zero makes no difference. The same $k$ works for all these cutoffs. Applying the result successively to least bounds on sections proves boundedness on products of finitely many bounded intervals. In particular the chosen tuple codes of a bounded box are bounded.

**Bounded representatives.** For each $a$, every available subset of $[0,a]$ is realized there by one of a bounded set of graph rows. Apply (1) to $R$ equal to $G$ except that row 0 has its unique 1 at $a$. Again $k>a$. For each available pattern $S$ on $[0,a]$ let $v$ be the least positive row realizing it in $R$. Existence follows from repetition and minimization. Use a cutoff above $v,a$. The formula describing the least positive match, with $S$ as a separate matrix parameter, transfers by (3). On $[0,a]$, $H(S)$ agrees with $S$ by (2) since every point there is fixed. The target $H(R)$ still has the same pattern at $v$. Hence
$$e(v)\le v.$$
If $v\ge k$, then $e(v)\ge e(k)>v$, a contradiction. Therefore **all** these least representatives are below $k$. Neither $k$ nor $R$ had to depend on $S$.

A fixed bound without this uniformity would be insufficient. The finite rules do not request an enumeration of subsets or a bound on names. The first rule about reproducing a prefix gives a row somewhere. The copy argument puts the first such rows for all available patterns in one bounded interval.

## 6. The sets and classes obtained from the bounds

This section gives the interpretation needed to use a graph theorem about classes. It also specifies what takes the place of external well-foundedness. The organization by small pointed graphs was suggested by §§5–6 of the project's [Replay and restrictions](../../../supercompact/finite-operations/replay-and-restrictions.md) argument. The two bounds here have a different proof.

Call a definable set of points **small** if it is bounded. Use tuple codes from §5 for products. Definable images, finite tagged unions and products of small sets are small. A definable family of small sets with small index set has small union, by bounding the function giving each member its least strict bound.

For each small domain $D\subseteq[0,a]$ the definable subsets of $D$ can be indexed without repetition by a small definable set. Use least positive $G$-rows with the required bits through $a$, taking zeros off $D$ on this interval. The second bound in §5 applies. Whether a row is such a least representative can be tested using only point quantifiers and $G$. The same coding handles relations on any fixed small product. For variable small sets use a bound together with a row and read its bits through the bound. Equality of represented sets is definable, and one can choose least codes. In particular quantification over all available subsets of a specified small set can be replaced by point quantification. This observation is needed before using §5 on the definitions below.

### Representing sets

A code describes a small directed graph with a root. Its vertex set, edge relation and root are coded as above. Write $v\triangleleft u$ when $v$ is a child of $u$. Require that every nonempty definable subset of the vertex set have a member with no child in that subset. This is a point formula by the preceding paragraph. It imposes internal well-foundedness.

Two rooted graphs are equivalent if a relation between their vertices relates the roots and matches children in both directions at each related pair. Such a bisimulation is small and can be quantified over. Identity, reversal and composition give equivalence. A set code belongs to another if it is equivalent to the latter rerooted at some child of its root. Bisimulation makes membership invariant. If two roots have the same child types, take the definable relation of equivalence between all rerootings in the two graphs. It is a bisimulation because each related pair has a witnessing bisimulation. Adjoin the roots to this relation to see extensionality. Choose the least code in each equivalence class. This gives a definable domain of canonical set codes.

A definable small family of graphs can be assembled under a new root by taking tagged disjoint copies and connecting their roots to it. The bound on unions gives a small graph. Internal well-foundedness follows by looking inside any component met by a proposed nonempty subset, or at the new root if none is met. The same construction can select an arbitrary definable collection of vertices of one graph as children of a new root.

### Checking the class theory

As classes take all available unary predicates restricted to canonical set codes, identifying those with the same extension. This is an interpretation by a matrix sort with a definable equivalence. Each first-order set formula with class parameters becomes a point formula with matrix parameters. Section 5 gives elementary class comprehension. Here are more details of the set axioms.

* A childless root, assembly on two indices and a new root on all grandchildren give empty set, pairing and union. Separation follows by selecting children.
* For Foundation take the vertices whose rerootings are equivalent to a child of the root. A minimal such vertex supplies a member disjoint from the set.
* For Power Set use the small parameter space of subsets of the child vertices. Form the corresponding subobjects and assemble. For any internal subset, the child vertices whose rerootings belong to that subset form a definable selection representing it. Duplicated elements among child vertices cause no problem.
* For class replacement apply a functional class to the canonical codes at child vertices. The first bound in §5 makes the output codes small as a family, and assembly gives the range. This also proves replacement with parameters. The least canonical code of a member of each nonempty set gives a global choice class.
* For $a\in X$ form $\bar a$ on $[0,a]$, rooted at $a$, with children all smaller points. Minimization gives internal well-foundedness. These objects are ordinals, ordered as their labels, with $\bar a$ having precisely the members $\bar x$ for $x<a$. They are distinct by Foundation. The least nonzero limit gives an inductive set and hence Infinity.

These constructions use only point formulas for fixed operations. For instance, the assembly operation on a family indexed by points uses a code for the tagged vertex set and a code for the new edge relation. Their definitions quantify over points, since all the graph tests above were replaced by point formulas. The arguments verify in particular a fixed finite basis for GBC. The global choice function yields the equivalent class enumeration by ordinals by ordering each rank layer using global choice.

**The ordinals are exhausted.** If an ordinal of this model were missing from the list $\bar a$, it would be above every listed ordinal by comparability and the description of their members. In a graph representing it, choose for each $a$ the least child representing $\bar a$. This is a definable injection of $X$ into a bounded set. Its inverse on its range contradicts bounded images. Hence $\mathrm{Ord}$ in the interpretation is exactly $X$ under $a\mapsto\bar a$.

In particular every class relation on ordinals of the interpretation becomes definable on points, and every available relation on points gives a class relation on its ordinals. A class map restricted to a set is a set there by class replacement. This last fact will be used for the matrix $E$ of a copy.

## 7. A single square of agreement forces a forward arrow

Here is the lower-bound step that singles out the Woodin region. I adapt the forward-map argument in [Wilson, Theorem 1.6, (1) implies (2)](https://arxiv.org/pdf/1907.00284#page=3). The adaptation uses just the action on matrices and an order code for one sequence. No elementarity of an embedding of the entire interpreted universe is assumed.

Work with a class sequence of directed graphs $B_i$ in the interpretation, with a homomorphism from every later graph to each earlier graph. If a positive-index graph has a loop, the constant map into that loop from the graph at 0 already suffices, including the empty-source case. We may drop the initial graph and reindex by $i\mapsto i+1$ to have a sequence of loopless graphs. A forward arrow for this subsequence suffices.

Use global choice to place the vertex sets in disjoint ordinal intervals
$$
                 V_i=(b_i,c_i),\qquad i<b_i<c_i.
$$
For example take the vertex order type $\lambda_i$ from a global well-order, put $b_i$ strictly above $i$ and all earlier right endpoints, and put $c_i=(b_i+1)+\lambda_i$. Empty intervals are allowed. Taking the least suitable left endpoint defines the arrangement by set-length recursions, agreeing on overlaps. The choices and the family are classes. For each $i\le j$ also choose by global choice a map $f_{j,i}:V_j\to V_i$ preserving edges. Its four-place graph on indices and vertices becomes definable on points by §6.

Form a **single binary matrix** $R$ on points by putting in exactly these entries.

1. Mark the diagonal of every vertex in any interval.
2. In each row $i$ mark the two columns $b_i,c_i$.
3. Within each interval put the off-diagonal bits of the corresponding directed graph.

The code is unambiguous even though every vertex is also an index. The two off-diagonal 1s in row $i$ whose column has blank diagonal are precisely $b_i,c_i$. They lie above $i$. Every other off-diagonal 1 has a marked column and belongs to an edge. The endpoints in increasing order and the off-diagonal bits in their open interval recover the graph by first-order formulas on points. Thus $R$ is available and so are the formulas decoding it.

Choose $k$ for $R$ and **only then** take $t>c_{k+1}$, also above $k+1$. Let $R'=H(R)$. In the sequence decoded from $R'$ every index still has exactly two endpoint markers, by (3). At $k+1$ both original markers and all their diagonal bits are in the unchanged square. Therefore the endpoints are exactly the original two, regardless of any new bits above $t$. The whole decoded graph at $k+1$ is unchanged.

* By (3) the map $x\mapsto e(x)$ sends the graph at $k$ into the graph of $R'$ at $e(k)$ and preserves edges.
* The assertion that the chosen $f_{j,i}$ give homomorphisms for all $i\le j$ is first-order on points with the coding matrices as parameters. For example the four-place predicate uses the tuple codes of §5, and we transport both its mask and the matrices used to decode it. By (3) the transported predicate gives homomorphisms for **all** target indices. Use $e(k)>t>k+1$ to obtain one from the graph of $R'$ at $e(k)$ to the graph of $R'$ at $k+1$.

Composing gives a homomorphism $B_k\to B_{k+1}$ in the reindexed sequence. The first map is given by the available matrix $E$ on a set of vertices, and the second by a definable predicate with available parameters. They are class maps on sets, hence set maps of the interpretation. The decoded graph at $e(k)$ also lies on a bounded ordinal interval. This verifies SWVP **inside** the interpretation, and proves that $Q$ interprets $T$.

The mismatch between $e(k)$ and $k+1$ is useful. Transferring only entries on moved points would give backward maps for pairs of moved indices. The second index needed here is skipped by the move. Product preservation and Boolean operations made the backward-map assertion hold there too. Being able to choose the prefix after $k$ is what kept all of $B_{k+1}$ fixed.

### A direct check using class embeddings

There is also a route from the same single-matrix rule to the embedding formulation. It checks that the height requirement on the moved point has the intended effect. Here work in the class model just constructed. A class on the ordinals is read using the point coordinates established in §6.

Let $A$ be an arbitrary class of sets. Enumerate all sets once by $b:\mathrm{Ord}\to V$, in order of rank, breaking ties using global choice on the rank layers. This is a class bijection. Each initial portion through a rank is a set, so the assignment of indices uses set well-orders. Define
$$
 R(x,y)\quad\Longleftrightarrow\quad
 b(x)\in b(y)\ \lor\ \big(x=y\ \land\ b(x)\in A\big).
$$
This matrix is available. Take its fixed $k$ in (1). For any rank $\beta$ take $t$ above $\beta$ and above all indices of members of $V_\beta$. For the corresponding $H$, the off-diagonal part of $H(R)$ is extensional and points only from smaller to larger ordinals, by (3). Thus it collapses to a transitive class $N$ by a class function $b'$ on the ordinals. Only set recursions on initial segments are needed. Their unique solutions agree. In particular $b'=b$ on indices through $t$, by induction using square agreement and the fact that every predecessor is smaller. Hence $V_\beta\subseteq N$.

The map $j(b(x))=b'(e(x))$ is a class function because the graph of $e$ is available. Use (3) on the membership relation expressed by off-diagonal edges. It gives elementarity for each fixed formula into $N$, also with the predicate defined by the target diagonal. To check the ordinal action, transport also the available graph of the function $o$ with $b(o(\xi))=\xi$ for every ordinal $\xi$. By (3), its image lists the ordinal codes of $N$ in order, indexed by all ordinals. After collapse this is a class order isomorphism from the ordinals onto an initial segment of the ordinals, hence the identity by ordinal induction. By (2) this gives $j(\xi)=e(\xi)$. Consequently the critical point is $k$, and $j(k)>t$.

The target diagonal on $j(V_\beta)$ describes exactly the elements of $j(A\cap V_\beta)$ there. Apply (3) to the assertion that membership in the indicated set agrees with the predicate on the indicated rank segment. Since $V_\beta\subseteq N$ and $j(\beta)\ge\beta$, and since the codes of all its elements retain their original diagonal bits, this proves
$$
           j(A\cap V_\beta)\cap V_\beta=A\cap V_\beta .
$$
If desired, cofinality of $j$ into $N$ follows by bounding a target rank by a moved ordinal. The fixed formulas used in (3) can include the formula for satisfaction of coded bounded formulas, which is absolute for a transitive target by the set computation of bounded satisfaction. Thus the usual cofinal, bounded-elementary presentation of class embeddings is compatible with this argument. The SWVP proof above avoids needing any definition of class elementarity for the lower interpretation.

### The full infinite matrix version

There is a useful simplification in the infinite setting. Let $\lambda$ be an infinite cardinal and take **all** binary matrices on $\lambda$. Omit $G$ and row repetition altogether. Require only (1) with the four operations, point matrices and order as in $Q$. Then the resulting assertion is equivalent to $\lambda$ being Woodin.

For the converse, pick any pair of projection matrices witnessing an onto coding of pairs. These are available for free on the full algebra. The equation argument of §5 works without $G$. In particular bounded images give regularity, and a first moved point is a nonzero limit, excluding $\omega$. If $2^{|[0,a]|}\ge\lambda$ for some $a<\lambda$, choose $R$ with its positive rows all distinct through column $a$, blank elsewhere on those rows, and its row 0 marking just $a$. The argument of §5 forces $a<k$. Choose $t>k$. The rows $k$ and $e(k)$ of $H(R)$ now coincide through $a$, the first by prefix agreement with the original row $k$, the second by (2) with the columns through $a$ fixed. This contradicts the transferred distinctness of positive row prefixes. Hence $\lambda$ is strongly inaccessible.

We can now use the full class model $(V_\lambda,\mathcal P(V_\lambda))$. Its ordinals are $\lambda$ and the relations on them are exactly the matrices we started with. Apply the single-matrix proof of SWVP in §7 and Wilson's Corollary 1.7, or the preceding rank enumeration argument. The forward direction follows from §4. Thus the graph repetition rule fills a specific gap between full matrices and a small generated algebra. On the full algebra the moving operation already characterizes the cardinal.


## 8. Arithmetic calibration

Here is my argument for PA as base. The semantic version over ZFC can instead use §3, §§4–7, completeness and soundness directly.

**Fixed theories.** Take a finite two-sorted first-order presentation of GBC with global choice and add the one class sentence SWVP. One may use the usual finite elementary class operations in place of the comprehension scheme. For the finite-axiomatization background see [Williams, discussion of finite axiomatizations](https://juliakw.net/research/pubs/diss/kwilliams-diss.pdf#page=130). Use a fixed finite first-order presentation of $Q$ as in §3, with operations given as functions and the incident-bit relation. No uniform truth predicate for a scheme is needed. Sections 4 and 5–7 are relative interpretations. Each of finitely many translated axioms has an ordinary first-order derivation on the indicated side. A fixed interpretation translates a contradiction proof by syntax recursion, using these derivations as constants. PA checks these two proof transformations, giving
$$
    \mathsf{PA}\vdash \operatorname{Con}(T)\leftrightarrow
                             \operatorname{Con}(Q).
$$
Only the fixed first-order consequences of Wilson's theorem used in §4 are needed here. One can specify the domain of copies using the resulting matrix laws, as explained there, without a satisfaction predicate for elementary embeddings.

**Ground tests.** Skolemize $Q$, with $k(R)$ and a copy name $w(R,t)$ in this order. Use the original operation symbols, functions giving $E(w), e(w,x), H(w,A)$, and the following witnesses.

* Take the first nonempty row of a nonzero matrix, a first 1 for a nonempty row and the first middle for a positive product. Default to zero on failure. For any present bit the chosen row must be no later than its row and must have a 1 at its own chosen first column. For a chosen first column, use zero if the chosen bit is absent. The universal checks can require that if a bit is present then the selected bit is present no later, and that a positive product has its selected middle. Require also the implication from any actual middle to a positive product and minimality of the selected middle.
* Choose the repeating vertex, and choose two separating coordinates for unequal matrices. For the latter use the first nonempty row of the symmetric difference and its first occupied column as in §3. This is a fixed bounded number of calls. For equal matrices use zero.
* Formula (1) is universal after choosing $k(R),w(R,t)$. The copy laws for arbitrary copy variables are also universal. The copy sort needs no constants beyond terms formed from the other sorts. Each sort has a ground term. One may remove the explicit copy sort in the Skolem form by indexing all the copies by their two arguments.

Let $L(d)$ be propositional satisfiability of the ground instances with substitutions by terms through depth $d$, including the usual equality and congruence axioms and recording all subterms of the instances. There is a constant additive difference between limiting substitutions and limiting entire instance terms. For this fixed theory the standard Herbrand reduction gives
$$
       \mathsf{PA}\vdash \operatorname{Con}(Q)
                 \ \longleftrightarrow\ \forall d\,L(d).
$$
For detail on the proof-theoretic input, work with a relational presentation or replace equality by a predicate and its finite congruence rules. An inconsistent finite list of instances yields a propositional refutation, then a first-order refutation by instantiation and elimination of Skolem functions. Conversely apply first-order cut elimination to a derivation with the fixed axioms in the antecedent and extract the finitely many required substitutions, grounding free parameters. This is the usual syntactic proof of Herbrand's theorem. Skolemization and its elimination are for pure logic with finitely many sentences. The Gentzen mix reductions are verified in PA by induction on cut degree and the subsidiary heights, with no nonlogical induction rule in the derivations being reduced. See [Mancosu, Galvan and Zach, Chapter 6](https://academic.oup.com/book/42130/chapter-abstract/356164875) for cut elimination and the midsequent theorem. This avoids inferring in PA that arbitrary consistent theories have coded models with full satisfaction.

**From ground tests to boards.** Given $n$, run the $n$ rounds on the terms, identifying equal names in a satisfying assignment. Each addition is a term of fixed bounded additional depth. Keep also the two coordinates for every pair of distinct final matrices. On all retained points use the assigned incidences. Take instances of the universal clauses for these terms, including all equality checks on them. The assigned order is linear on the quotient and distinguishes exactly the required matrix names via the extra coordinates. Positive products on tested cells have a retained first witness. Any middle even among the extra coordinates implies a positive bit by the converse universal clause. The same reasoning works for row minima, prefix tests and graph rows of $E$. This is precisely the finite restriction argument of §3. All necessary instances fit in $L(c(n+1))$ for a fixed sufficiently large presentation-dependent constant $c$, because terms in a simultaneous round have bounded extra depth and the final distinguishing step happens just once. The size estimate of §1 applies.

**From boards to ground tests.** Evaluate ground terms in a sufficiently deep board. Interpret a copy term $w(R,t)$ by that pair, using equality of the two inputs and keeping distinct pairs as distinct copy names. Equality of matrices is actual equality on the full finite board. After a bounded number of additional rounds an unequal pair of accessible matrices has accessible separating coordinates by the symmetric difference argument. Every first-hit or first-middle term has the specified value because the operands and inputs eventually occur together. In particular a zero product on a tested pair has no middle even among vertices accessed later. Each congruence holds by the single-valued convention. After all arguments of one universal clause and the intermediate calls in it are available, one further round tests that clause or it follows directly from the board operations. This includes a copy at an earlier pair when applied to a newly produced matrix. Induction on term depth bounds the required rounds by $c'(d+1)$ with a fixed constant $c'$. Returning zero for unused default witnesses is harmless. These evaluations give a satisfying assignment.

Both simulations are inductions on finite codes with bounded overhead per layer. Combining them gives the displayed calibration. This argument uses ordinary proof transformations. I have not formalized them in a proof assistant.

## 9. Deletions, comparisons and what remains open

**No copies.** On $\omega$ take all matrices and enumerate the finite prefix patterns, assigning each to a fresh vertex beyond the pattern and recording edges to earlier points. Products and first hits exist. Finite extraction proves every depth in ZFC. The row reproduction rule and the matrix operations by themselves have this elementary infinite example.

**Choose $k$ after $t$.** Keep the entire graph and matrix apparatus, including the matrices of the point maps. Replace $\forall R\,\exists k\,\forall t$ by $\forall R\,\forall t\,\exists k$. A strictly increasing $\omega$-sequence of measurable cardinals suffices. Let $\lambda$ be their supremum. It is a strong limit, so all bounded prefixes can be listed in length $\lambda$. To assign them to distinct later vertices even though $\lambda$ is singular, at each step choose any unused vertex above the requested bound. Specify the edges from it to smaller vertices by this requirement, and declare all remaining downward edges absent. No step has used $\lambda$ many vertices.

Use every relation on $\lambda$. Choose a normal measure embedding with critical point $k>t$ from the sequence. It fixes each later measurable cardinal $\mu$ by inaccessibility and the same representative count as in §4. The image of the cofinal sequence is still cofinal in $j(\lambda)$ and equals the original sequence on a tail, so $j(\lambda)=\lambda$. Now $H(A)=j(A)$ agrees with every matrix on the requested square. This proves the weakened question. The fixed-$k$ proof cannot use this escape.

This is a genuine separation under consistency of $T$. The theory $T$ proves the weakened question, since it supplies unboundedly many measurables and hence a set sequence of them. For instance use the singleton predicate of an ordinal $\alpha$ and ask for agreement beyond $\alpha$, with $j(\kappa)>\alpha$, to force $\kappa>\alpha$. Use the ordinary first-order measurable-cardinal property to choose successive measurables. By the consistency lower bound and Gödel's second theorem $T$ cannot prove $F$ if consistent. The same reasoning rules out ZFC proving $F$ under consistency of ZFC, since $F$ implies $\operatorname{Con}(\mathsf{ZFC})$.

**Prior work and scope.** Wilson's Theorem 1.6 and Corollary 1.7 give the class and local graph results. [Bagaria and Wilson](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B95D82A33C8D715E042F24CE73CF2361/S0022481222000421a.pdf/weak_vopenka_principle_for_definable_classes_of_structures.pdf#page=23) analyze the hierarchy for definable classes, where the formulation of the scheme matters. [Bagaria and Lücke, Theorem 1.28](https://arxiv.org/pdf/2210.07120#page=9) characterize a Woodin by local product reflection. Relation algebra as a way of handling quantifiers is classical. The specific reduction to first three neighbors and the finite board are the proposals here. I did not identify an earlier calibration for this board. This is a limited literature check.

**Assessment against the project goal.** The natural quantities are the maximum depth on a given number of vertices and the minimum order $m(n)$. The bounded verifier makes this a consistency question. Its interest lies in unbounded attainable depth. There is no claim that $m(n)$ outgrows every primitive recursive function. The rule still has substantial structure. The graph is freely chosen, every calculated matrix gets copies, and the product has a delayed boundary. Density of graph rows provides coding power. The control with late choice of $k$ leaves all of that intact and lowers the upper bound considerably. This is why I would keep the example as a candidate and continue to seek a shorter one.

**Next experiment.** Require graph repetition only for the rows of the point maps and their Boolean combinations, leaving the full product algebra and all copy equations intact. The first test is whether one can still put arbitrary bounded patterns into those rows. The proof of §5 needs representatives for every available unary pattern. If this fails, a second question is whether the same SWVP argument can be carried out inside a smaller family of represented sets. Another independent question is whether true products can be used without a freely completed boundary by replacing the last segment with a suitable cyclic convention. Neither change is part of the result.

**Reproduction.** Run the companion file with Python 3.10 or later and assertions enabled. It checks both optimal small examples, corruptions of the prefix condition, jump condition and product, 204 ordered-pair decodings, the hidden-coordinate issue of §3, and all 256 edge assignments in a four-graph test of the interval encoding in §7. These tests address the finite definition and the example calculations only.

