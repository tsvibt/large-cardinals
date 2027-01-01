> **Provenance.** Imported 2026-12-31. Source: branch cardinals/greedy-words-swaps, commit 6f395a6d4be8, path jobs/2026-12-30-greedy-words-swaps/lower.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# An ordered graph and its binary relations

A finite alternative to Greedy Words, with a separate lower argument. This changes the witnesses substantially. The link to GW is via the bounds and the diagonal equivalence. It is not a transformation of individual witnesses.

Write $T_m$ for ZFC with at least $m$ Vopěnka cardinals and $T_{\rm fin}$ for the union of these theories, one axiom per standard numeral. As in the [GW note](../../unf/copying-jumps/Vopenka-greedy-words.md), the cardinals are inaccessible with the full set-sized embedding property.

## Finite question

For each $n\ge2$, take a finite ordered simple graph $X$ in $m$ consecutive nonempty intervals. Put $N(y)=\{x<y:x\sim y\}$ and write $x E y$ for $x\in N(y)$. Use two increasing sequences

$$X_0\subseteq\cdots\subseteq X_n=X,\qquad
\mathcal C_0\subseteq\cdots\subseteq\mathcal C_n\subseteq\mathcal P(X^2).$$

The first vertices of all intervals are in $X_0$, and the maxima $b_i$ of $X_i$ in each interval increase strictly. In the rules, an **interior** vertex is one in $X_{n-1}$. For $0\le k<n$ require the following.

* $\mathcal C_0$ contains equality, $<$ and $E$. The next family $\mathcal C_{k+1}$ contains complements, intersections, converses and relational compositions of members of $\mathcal C_k$, with agreement required only on interior pairs. For **all** $R,S\in\mathcal C_n$ and $x,y\in X_k$, if $x R z S y$ for any $z\in X$, the least such $z$ belongs to $X_{k+1}$.
* Distinct $x,y\in X_k$ have neighborhoods distinguished in $X_{k+1}$. Each of
  $$
     \{x,y\},\qquad \{z<x:z R y\}\quad (R\in\mathcal C_n)
  $$
  is $N(u)$ for some $u\in X_{k+1}$. For the pair choose $u\le b_{i+1}$ whenever $x,y\le b_i$, in every interval and for every $i<n$.

In each interval, whenever $0\le i<j<n$, there must be an increasing injection $f$ on all interior vertices through $b_j$ into $X$. It fixes those below $b_i$, sends $b_i$ past $b_j$, and sends $b_j$ into its interval. Require

1. $f(X_k\cap {\rm dom}(f))\subseteq X_{k+1}$ for $j\le k<n$.
2. It preserves every relation in $\mathcal C_n$ in both directions on its domain. It also preserves membership in each $N(z)$ for $z\in X_{i-1}$, with $X_{-1}=\varnothing$.
3. Some $a\in X_{j+1}$ names $f$. For every domain vertex $x$ and interior $y\ge x$, there is $u\in X$ with
   $$
        N(u)=\{x,y\},\qquad u\in N(a)\ \longleftrightarrow\ f(x)=y.
   $$
   Require $u\in X_{k+1}$ when $x,y\in X_k$, $j\le k<n$.

Call existence for every $n$ the assertion $G_m$. The extra stage condition in rule 3 ensures the code can be read in the limit. A tag for self-pairs is unnecessary since $N(u)=\{x,x\}=\{x\}$. The only stationary-parameter test is adjacency to an earlier chosen vertex, interpreted using its earlier neighborhood.

## Bounds and upper argument

The paper claims are
$$
T_m\vdash G_m,\qquad
\mathrm{ZFC}\vdash G_m\Rightarrow\operatorname{Con}(T_{m-1}),\qquad
\mathrm{ZFC}\vdash (\forall m\ge1\ G_m)\longleftrightarrow\operatorname{Con}(T_{\rm fin}).
$$
They require no greedy compiler. No Lean verification or weak-base equivalence is claimed.

Take Vopěnka cardinals $\delta_1<\cdots<\delta_m=\lambda$. Enumerate $V_\lambda$ by $\lambda$ in order of rank, with any well-order of minimum order type within each rank. Each inaccessible cut $\delta\le\lambda$ enumerates exactly $V_\delta$ below it, since each lower rank has size less than $\delta$. Orient membership from members to sets to obtain $E$. The earlier neighborhood of each vertex is its full member set in these coordinates. Use the genuine binary relations generated from the three initial ones by $n$ rounds of operations over $\lambda$. There are just finitely many.

Choose maxima by the same Vopěnka predicate characterization used in [GW §4](../../unf/copying-jumps/Vopenka-greedy-words.md#4-upper-proof). In an interval ending at $\delta$ include in the predicate the binary relations restricted below $\delta$, as well as $N(z)\cap\delta$ for the finitely many previously sampled vertices. Each new maximum is an extendible critical point for these data above the provisional sample. One can also choose it above the indices of **all** unordered pairs from the prefix through the last maximum, since this is a bounded set in $\delta$. This ensures the pair bound even for points sampled later.

Once $b_j$ is chosen, take the required embeddings at earlier maxima through $b_j$ and restrict to the ordinal prefix. A jump is named by the set of unordered pairs of corresponding objects, a member of $V_\lambda$ because the domain and range are bounded there. Its graph is recovered with orientation $x\le y$, since the jump fixes or increases every input.

At each next stage include the finitely many required witnesses, using true sets for pairs and bounded columns, genuine least intermediates for compositions, and a differing member for each pair of unequal objects. Include the new jump names and all images required of old and new jumps. Choose the new maxima last. Restrict everything to $X_n$. On interior pairs every true composition still has its witness and no false composition becomes true. The neighborhood equations restrict exactly. The jump-code condition uses the same unordered pair witnesses as the second closure rule.

## A primitive recursive bound

The bound matters for the direction from consistency. Thin the relation families first. Keep three initial relations, then at most $2q+2q^2$ new choices per round for $q$ retained relations. Keep every selected relation thereafter. Let $Q$ be the resulting bound after $n$ rounds. Keep a jump and its name for each required pair of maxima, at most $B=mn^2$ in all.

Retain $Y_0$ consisting of the first vertices and initial maxima. For $Y_{k+1}$ retain $Y_k$, the next maxima, names due at this step, images of vertices in $Y_k$ under jumps already due, and witnesses in $X_{k+1}$ required by the two closure rules and the naming rule for jumps already due. Every requirement with an earlier deadline is treated at that deadline. For instance a sufficient recursion is
$$s_0=2m,\quad s_{k+1}=s_k+m+B+Bs_k+(Q^2+Q+B+2)s_k^2.$$
All closure properties survive restriction to $Y_n$. In particular if two remaining vertices are finally interior they have a retained composition witness whenever one existed, so every chosen composition still agrees on interior pairs. A least witness remains least. No new positive neighborhood bit appears. Thus a failed instance is verifiable by a primitive recursive finite computation.

## The limit and binary relation algebra

Take a nonprincipal ultraproduct of witnesses of heights tending to infinity and use the union $L$ of the standard stages. Write $E$ for the induced relation. It points strictly up in the order and its columns are extensional by the separation witnesses. Interpret each ordinary finite binary relation term over $=,<,E$ by choosing representatives in the corresponding standard family levels. These induce exactly the true relations on $L$. For composition the least intermediate in the finite graphs is captured one stage later whenever the endpoints are present. This also gives a least intermediate in $L$ whenever one exists. The other operations are immediate. Every bounded column of each term and every unordered pair is an $E$-column.

Every standard maximum $c$ is the critical point of jumps through arbitrarily high standard maxima in its own interval, acting on the *entire* corresponding prefixes in $L$ and preserving all term relations. Indeed images of vertices in any later standard stage appear one stage later. For any prescribed $z$ the maxima sufficiently late in the interval also preserve the fixed column $N(z)$. A named jump through $b_j$ satisfies, for every $x\le b_j$ and $y\ge x$,
$$
 f(x)=y\quad\longleftrightarrow\quad
 \text{the unique vertex with neighborhood }\{x,y\}\text{ belongs to }N(a).
$$
This uses the stage condition on naming and extensionality in $L$. Thus its graph is definable with parameters. This step cannot be replaced casually by an external isomorphism of two ordered sets in an ill-founded order.

Here are details of the arity reduction. Write $\{x,y\}$ also for the vertex coding that pair, and use $p(x,y)=\{\{x\},\{x,y\}\}$. Binary relation terms suffice to give two partial functional projections $P,Q$ with $P(p(x,y))=x$, $Q(p(x,y))=y$. Indeed the relation from a vertex to the members of its members is a composition. Singletons are recognizable by existence of a member and absence of two distinct members, using the diagonal of a composition through inequality. For $P$ take the least element reached through a singleton member. For $Q$ take the least element reached through any member other than the **value** of $P$ if available, otherwise $P$. Restrict both to the domain where $P$ exists. More explicitly, for the two-step relation $U$ take the least output of $U\setminus P$, falling back to $P$. Least output on a binary relation $D$ is the relation $D\setminus(D\circ {<})$, using left-to-right composition. A partial functional projection has a diagonal domain test via composition with its converse.

Tuples can now be decoded by iterating the projections. Validity requires just that the projections used exist, since noncanonical codes with the same decoded tuple are harmless. Every tuple has a canonical code by $p$. For an atomic formula use the diagonal of the composition of a projection, the atomic relation and the converse of a projection. Boolean operations on the valid domain are immediate. For existential quantification connect a valid tuple code to any valid longer code agreeing in the old coordinates. Agreement in one coordinate is a composition through equality, and intersect these relations for the old coordinates. Project the successful longer codes back by composition. Thus every ordinary first-order formula of $<,E$ on a decoded tuple has a diagonal test. The same method gives a binary relation on two codes for any formula on the combined tuple, by connecting both to a common successful longer code. Single entries may serve directly as codes via identity.

Consequently every definable nonempty unary class with parameters has a least member, by the least intermediate rule with the parameters coded at one endpoint and the other relation universal. Every bounded definable unary class is a column of $E$. Parameter-free cases may ignore a dummy endpoint.

## Reflection and the model

At a top-interval maximum $c$ every definable partial function takes inputs below $c$ to outputs below $c$. First, for $x,y<c$ choose a jump through their pair and its two singleton or pair constituents. The unary and binary tests for a canonical pair and its projections hold of the images. Thus $p(x,y)$ is fixed and must be below $c$. Inductively all canonical tuple codes of inputs below $c$ are below it. If a definable function had value $u\ge c$ at those inputs, take a jump through $u$ preserving the binary test for its graph on the tuple code and the output. It must move $u$ despite uniqueness.

Let $M=(L,E)$. Bounded definable classes are sets in $M$, and the preceding closure places the image of any set under a definable function below some top maximum. Empty set, pairing, unions, separation and replacement follow immediately. Foundation follows by least selection. At a top maximum $c>x$, any subset $y$ of $x$ is below $c$. Otherwise jump through $y$ preserving the binary subset test. Its image is still a subset of $x$, and every possible member is below $c$ and fixed. This contradicts extensionality. Bounded coding therefore gives Power Set. The prefix below a top maximum above the empty set is a set closed under successor by definable closure, giving Infinity. Selection of least members and replacement give Choice. These proofs give separation and replacement also for formulas using the ambient order.

There is a definable order isomorphism $o$ from $L$ onto the ordinals of $M$. For each $x$ the prefix below $x$ and its ordering are sets of $M$ by replacement and separation with the ambient order. Every nonempty internal subset has a least element, so take the internal ordinal order type. These types form a strictly increasing initial segment, by restriction of the internal isomorphisms. If some ordinal $\eta$ were missed, choose a top maximum $c>\eta$. Then $o(c) E\eta$ and $o(c)<c$, contradicting closure below $c$ under the definable inverse of $o$. No reserve of indices for ordinals is needed.

## Vopěnka at each interior cut

For the start $h$ of the next interval put $\delta=o(h)$. By the pair bound, the canonical codes of tuples of any fixed standard length from a prefix bounded below $h$ are themselves bounded below $h$. Indeed each unordered pairing costs at most one further maximum in the interval. This applies to every vertex of that prefix, however late it was sampled.

Take any $R\subseteq\delta^5$ in $M$. Code by a single $z$ the canonical tuple codes for $(x_1,\ldots,x_5)$ below $h$ with $(o(x_1),\ldots,o(x_5))\in R$. This class is bounded by $h$. Take a sufficiently late maximum $c$ in the preceding interval so its jumps preserve $N(z)$. For any $c\le t<h$ choose a jump through a maximum covering $t$, all the canonical codes for tuples through $t$, and all intermediate codes. The unary test of being a canonical pair and the two projection tests imply that every such tuple code maps to the canonical code of the moved tuple. Thus the map preserves the desired relation. Its restriction through $t$ in ordinal coordinates is an internal set by the name formula and replacement. The choice of $c$ precedes that of $t$.

In $M$, therefore, for every such $R$ there are unboundedly many $\gamma<\delta$ for which every $\gamma\le\beta<\delta$ admits an increasing map $\beta+1\to\delta$ preserving $R$ both ways, fixing the part below $\gamma$ and sending $\gamma$ past $\beta$. To recall the verification of the [GW §8 criterion](../../unf/copying-jumps/Vopenka-greedy-words.md#8-recovering-each-interior-vop%C4%9Bnka-cardinal), the successor relation forces unboundedly many limit critical points. The graph of a cofinal map from a smaller ordinal is impossible since its arguments can all be fixed, and the bits of an injection into the power set of a smaller ordinal cannot be preserved at a moved point. Thus $\delta$ is inaccessible. Enumerate $V_\delta$ by $\delta$. For any family of size $\delta$ of structures in a common small language, encode the predicates for the family, carriers, finite assignments, lengths, evaluation and satisfaction in one tagged five-place relation on indices. Fix tags, numerical positions and the small formula indices below $\gamma$. Take a family member indexed at or above $\gamma$ and bound it, its carrier and all its finite assignments by $\beta<\delta$. The map takes that structure index to a distinct family index, and length, evaluation and satisfaction yield an elementary embedding. All these steps use the internal notions of $M$.

This gives $m-1$ distinct Vopěnka cardinals in $M$. The proof is uniform in the finite interval count. Hence the diagonal gives consistency of the union by checking each finite proof. Conversely a failed finite instance, using the bound above, would give a refutation by arithmetic computation of a theorem proved uniformly from the corresponding finite sequence of Vopěnka cardinals. This establishes the stated metamathematical calibration over ZFC. Comparison with the GW diagonal via this route inherits that draft's assumptions.

## Limitations and a repair for the old compiler

The binary relations are a recognizable algebraic object, but their partial realization on interior pairs and the neighborhood closure amount to a considerable amount of model construction. This variant mainly isolates the roles of quantification, coding and the one frozen parameter. It is not a claim to have removed the model-fragment concern. The point about a frozen parameter is fairly sharp. Without it, one Vopěnka cardinal suffices for all finite interval counts. Use the single global enumeration and finitely many relations. For each extendible critical point and later endpoint fix a suitable jump and an upper bound for its range. Choose the finitely many inner cuts as limit points of the critical points closed under these bounds and the operation bounding pairs on prefixes. The same sampling then works in every interval. No earlier section of an external neighborhood has to be preserved.

In the original [GW §5 compiler](../../unf/copying-jumps/Vopenka-greedy-words.md#5-reverse-direction-from-words-to-computations) there is a normalization worth making explicit. In an externally ill-founded order one cannot appeal to uniqueness of a recursive evaluation to identify the interpretations obtained while carrying different unused first letters. Choose the lowest tag to be the actual minimum. At each external root copy the optional frozen first argument into its data register and reset position one to this minimum, decreasing the phase as well. The edge goes strictly earlier even when the frozen argument is already minimum. Two deterministic negations pass the result unchanged. Inside the computation use the same first slot, the same fixed tag tuple, and canonical padding at recursive entry points. The recursive predicates are then literally the same predicates for all parameter values. Their defining equations suffice without a general uniqueness assumption about recursion on ill-founded orders. This observation is local, not a verification of the entire earlier proof.
