> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/pair-refinement.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Pair colors and one extra round

*A finite graph test for arithmetic reflection*  
23 December 2026 · Research draft · No independent review or machine verification

## 1. Result

The color array now has exactly two arguments. Each refinement step looks at triangles. No colors of triples, quadruples or longer tuples are computed. The only supplied data are a finite acyclic graph with stages and marks. Ordered pairs used in the proof are ordinary vertices built by one graph rule.

Let $P_e$ assert that a graph passing pages 2–3 exists for each $d\ge 8$. For the usual effective presentations the claim over Peano arithmetic is

$$
\begin{aligned}
P_0&\iff\mathrm{RFN}_{\Sigma^0_1}(\mathrm{ZFC}),\\
P_1&\iff\mathrm{RFN}_{\Sigma^0_1}(\mathrm{ZFC}+\text{a measurable cardinal}).
\end{aligned}
$$

Reflection means that every individual halting claim proved by the indicated theory is true. The argument calibrates a revised graph test. It makes no claim that colors in the older test can be recovered at the same depth or that the same graphs pass both tests.

## The obstacle and the fix

One can encode an assignment by nested ordered pairs. The code takes time to build. If a universal quantifier costs ten rounds, why should a sample that survives just one further round suffice?

The fix is to store a whole list of questions as a set $F$. Tag each question $B$ with a private element of $H$. For an old $F$ and a new sample $p$, a disagreement has the form

$$
B\in F\quad\land\quad ((p\in B)\ \mathbin{\mathrm{xor}}\ (B\in u)).
$$

This is a condition on the two sides of a triangle with endpoints $p,F$ and intermediate vertex $B$. If any later $B$ witnesses it, stability of the pair color produces a witness in the very next round. The tag is checked afterwards.

**Further reduction.** Pages 10–11 give a second version using two binary operations on Boolean matrices. It eliminates the search over subsets of the palette and permits polynomial-time verification in the supplied graph size. Both versions retain a matching rule, initial finite ordinals and elementary membership checks.

# 2. The graph and the pair update

Use finite stages $V_0\subseteq\cdots\subseteq V_{8d}=V$ and an acyclic directed relation $E$. Write $C(a)=\{x:xEa\}$, $J=C(H)$ and $X=C(I)$. Mark $0,H,I,u$ in $V_0$. At round $i$ old means in $V_i$ and next means in $V_{i+1}$. Column identities apply on all of $V$.

## Elementary checks

* $C(0)=\varnothing$, $J\cap X=\varnothing$, and $J$ is transitive with distinct columns for distinct members. Include $0,\ldots,d$ in $V_0\cap J$ with $C(k)=\{0,\ldots,k-1\}$.
* For $0\le i<7d$, distinct old vertices have a next vertex in the symmetric difference of their columns. Every nonempty old column has a next member whose column is disjoint from it.
* In the same rounds an old $a\in J$ has $C(a)\subseteq V_{i+1}$. Old $a,b\in J$ have a next $z\in J$ with $C(z)=C(a)\cup\{b\}$.
* In the same rounds **any** old $a,b$ have a next vertex with column $\{a,b\}$. Repetition is allowed. Write $[a,b]$ for that vertex. All uses below are early enough that the difference check makes this unambiguous.

Put $K(a,b)=[[a,a],[a,b]]$. It is available in two rounds. The brackets in this definition are unordered, while $K$ is ordered.

## Triangle refinement

Let $c_i^0(x,y)$ record equality and both edge directions, including all incidences and equalities with the four fixed marks. Put

$$
c_i^{k+1}(x,y)=\left(c_i^0(x,y),
\{(c_{i+1}^k(x,z),c_{i+1}^k(z,y)): z\in V_{i+1}\}\right).
$$

The braces denote a set. Repetition counts are discarded, and the two colors inside each ordered pair must come from the **same** $z$. For $i\le 7d$ write $c_i=c_i^d$. Truncation recovers the lower depths.

**Stability.** For all $0\le i<7d$ and $x,y\in V_i$, require $c_i(x,y)=c_{i+1}(x,y)$. There are $d$ padding rounds at the end for computing these colors.

# 3. Image and sample

For both tests take $0\le i<d$. They use different windows.

## Image

Put $W=V_{2d}$, $W^+=V_{2d+1}$, and $C_+(a)=C(a)\cap W^+$. Form $D\subseteq W$ from $V_i$ by repeatedly adding $x\in W$ whenever some $a$ already included satisfies

$$
xEa\qquad\text{or}\qquad C_+(x)\subseteq C_+(a).
$$

Fix any old $t$. Draw edges between two copies of $W^+$ as follows. For each potential edge $(x,y)$ form the vertex $q=K(K(t,x),y)$ and use the diagonal color $c_{7d}(q,q)$. Choose any subset of the colors that occur and keep just the edges with a chosen color. Call the resulting bipartite relation $R$.

**For every choice** there must be a next vertex $b$ such that after deleting right vertices outside $C(b)$,

1. every $x\in D$ that had a neighbor still has one, and
2. a matching covers all right vertices in $C(b)\cap W$.

Equivalently there is a partial function $f\subseteq R$ with

$$
D\cap\mathrm{dom}(R)\subseteq\mathrm{dom}(f),\qquad
C(b)\cap W\subseteq\mathrm{ran}(f)\subseteq C(b).
$$

Keep the matching and complete the required rows arbitrarily. Conversely take one incoming edge per required right vertex from $f$. No chosen function is retained.

## Sample

Choose one $p\in X\cap(V_{i+1}\setminus V_i)$. For every $B\in V_{i+1+e}$ with $C(B)\cap V_{i+3}\subseteq X\cup J$, require

$$
pEB\quad\longleftrightarrow\quad BEu
$$

if either $B$ is old or the following condition holds. There are an old $F$ with $BEF$ and a tag $h\in C(B)\cap J\cap V_{i+3}$ such that

$$
B'\in C(F)\cap V_{i+4},\quad hEB'\quad\Longrightarrow\quad B'=B.
$$

Only $V_{i+1+e}$ changes with the delay. The tag check can look ahead in both versions. The tested question itself must arrive by the indicated deadline. This completes the finite definition.

# 4. Why fixed depths have proofs

Fix the numeral $d$. Use actual sets with membership, $H=V_\omega$, and $I$ disjoint from $H$ with each point having a member outside $I\cup H$. For example take distinct sets $\{\omega,\alpha\}$ indexed by sufficiently many ordinals. Use a free ultrafilter $U$ on a countable $I$ at delay zero, or a measure on a copy of a measurable cardinal at delay one. Put

$$
u=\{B\subseteq I\cup H:B\cap I\in U\}.
$$

**Colors.** Define true pair colors by the same recursion with $z$ ranging over all sets. Each fixed depth has a finite palette. At every round, for each old pair add a representative for each realized pair of side colors through depth $d-1$. Do this through the padding rounds. Induction on depth shows that every color used in the graph equals its true color. Also take the elementary witnesses, and add a difference witness for every failed inclusion between old sets. The unordered pairs are actual sets, so $K$ gives actual Kuratowski pairs.

**Images.** At round $i$ let $\alpha$ be the largest rank of a current vertex. For each old $t$ and subset of the true palette, the rule defines a relation on all sets. On the set of sources of rank at most $\alpha$, use Collection and Choice to select one target for each eligible source. Add the range $b$ by the next stage. Retain the function during construction. For every retained function, add images of current sources and one preimage of each current range member by the next stage.

All inclusions tested on $W$ are correct by the difference witnesses in $W^+$. Thus neither downward step increases rank and $D$ consists of sources of rank at most $\alpha$. Restricting the selected edges to $W^+\times W^+$ proves the image rule. Every subset of realized colors extends to a subset of the true palette.

**Samples.** Whenever $F,h$ are present add two distinct members of $F$ containing $h$ if two exist. Whenever $B$ is present and $B\nsubseteq I\cup H$, add an outside witness. These tasks take one round. Thus a tested question is a true subset and a private tag in the test is truly private in $F$.

At delay zero finish ordinary work first. Copy all actual questions present then, a finite list. The new $p$ itself cannot be a question because of its outside member. At delay one copy all old questions and all questions in old families having a truly private tag in $H$. Each family has only countably many such questions. Intersect the selected sides in $I$ and omit the finitely many old points. The appropriate completeness of $U$ gives the required $p$.

# 5. Reading relations from pair colors

We now prove the reverse implication. The relation expressions here are proof devices. The finite test never enumerates them.

A binary expression uses the atomic bits on a pair, Boolean operations, converse and composition. Write $A\circ B$ in path order, first $A$ then $B$. Depth counts nested compositions. At a given stage evaluate composition by taking the middle vertex in the next stage and the two subexpressions there. Induction on expressions shows that depth at most $d$ is read from $c_i$. For converse, transposing the atomic diagram and reversing and transposing each pair of side colors gives the reversed color.

**Triangle lemma.** Regard the expressions as relations on $V_{7d}$ by reading $c_{7d}$. If $A\circ B$ holds at $(x,y)$ with $x,y\in V_j$, $j<7d$, some $z\in V_{j+1}$ satisfies $A(x,z)$ and $B(z,y)$. Conversely any such path with all three vertices in $V_{7d-1}$ implies the composite, even if $z$ arrived late.

For the first assertion move the pair color back to $j$ and the two side colors forward. For the second evaluate at $7d-1$, where both side colors at $7d$ are available. This proves the two implications on the stated interior. No inference from a path on the final boundary is needed.

## Two projections

Write $M(z,x)$ for $xEz$. Let $P=M\circ M$, $Q=M\circ\neg M$, $A=P\cap\neg Q$ and $B=P\cap Q$. Write $\Delta$ for identity, $1$ for the all-ones relation, and

$$
\mathrm{dom}(S)=\Delta\cap(S\circ 1),\qquad
\mathrm{one}(S)=S\cap\neg(S\circ\neg\Delta).
$$

Set $L=\mathrm{one}(A)$ and $R=\mathrm{one}(B\cup((\Delta\setminus\mathrm{dom}(B))\circ A))$. The two relations are partial functions on the interior, since a competing early value kills the uniqueness test. For $z=K(x,y)$, $A$ finds the common member of the two children, and $B$ finds the noncommon member. When $x=y$ the latter is absent and the fallback returns $x$. Thus $L(z,x)$ and $R(z,y)$.

These claims apply to codes built by $6d$. Positive paths have the displayed witnesses, and any alleged competing path produces early witnesses by the triangle lemma. The exact child columns then settle each test. The spare $d$ rounds suffice for all subexpressions of depth at most $d$.

# 6. Simulating arbitrary formulas

Encode a list starting with $0$ and appending $y$ by replacing the current vertex $q$ by $K(q,y)$. We also allow any code whose successive $L,R$ projections give the same list and terminate at $0$. All vertices along those paths count as part of the code. The flexibility matters because an existential test might produce a noncanonical code.

**Translation.** For a formula $A$ with a list of assignment slots, build a diagonal expression $T_A$. To access slot $j$ of a list of length $m$ follow $m-j$ left projections and one right projection, giving a path $S_j$ with slots numbered from one. A constant uses the relation from every vertex to that mark. For a binary atom $D$ on slots $j,k$, use

$$
\Delta\cap(S_j\circ D\circ S_k^{\smile}).
$$

Here $D$ is identity or the membership relation in the desired orientation. Boolean combinations act on the diagonal. For a fresh last variable use

$$
T_{\exists y\,A}=\mathrm{dom}\big(L^{\smile}\circ(\mathrm{dom}(R)\cap T_A)\big).
$$

Rename bound variables to fresh slots. All expression depths and slot counts are computable from a finite proof. Take $d$ above those depths with ample room for the stages below.

## Two time scales

Let $m$ now bound all list lengths in the proof, including auxiliary formulas. Put $s=2m+4$. For logical evaluation at $i$ let each quantifier range over $V_{i+s}$, evaluating the body at $i+s$. For a formula of quantifier depth $r$ assume $i+sr\le 4d$, $2m<d$ and all slot values in $V_i$.

**Code lemma.** On any valid code wholly in $V_{i+2m}$, $T_A$ agrees with this logical evaluation. For atoms, projection paths have the intended unique values by page 5. Boolean steps are immediate. A positive existential test gives an extension vertex by $i+2m+1$ and its right coordinate by $i+2m+2$. It has the old code as left coordinate, so induction applies to the extended list at $i+s$. Conversely a logical witness by $i+s$ gives a canonical extension by $i+s+2$. Induction and the reverse triangle implication verify the test. All paths used lie inside the margin on page 5.

The same canonical code works again when waiting to any later eligible stage. Thus truth is stable. An existential can use a late witness by waiting and transferring back. A universal can test a late argument by the same reasoning.

# 7. Checking the background theory

Work in ordinary first-order set theory with the four constants. The following checks validate the corresponding closed axioms at stage zero. Use a proof large enough to include the indicated auxiliary formulas, and choose $d$ as on page 9.

**Using the image rule.** Suppose parameters $a,v$ are available by logical stage $j$. Take $t=K(K(0,a),v)$, available by $i=j+4<d$. Use the image rule at $i$. Its diagonal color at $q=K(K(t,x),y)$ reads $T_A$ for any desired formula $A(a,v,x,y)$ in the proof. The code lemma applies at $2d+1$ for all $x,y\in W^+$. Hence the chosen edges agree with the formula and, by stability, with earlier and later eligible evaluations. Dummy arguments are allowed. The vertex $b$ arrives by $j+5\le j+s$.

**Diagonal edges.** Take $A$ to say $x=y$ and $P(x)$. Every $xEb$ tested at $j+2s$ must be a chosen right endpoint and so satisfies $P$. Conversely a positive $x\in D$ must be chosen. The following cases give precisely the required columns.

* For Separation use $x\in a\land A_0(x,v)$. A positive $x$ belongs to $D$ by one downward step.
* For Union use $\exists z\in a\ (x\in z)$. The witness $z$ arrives by $j+3s$, giving two downward steps.
* For Power Set use $x\subseteq a$. Wait until $2d$ to test every vertex through $2d+s$, which includes $W^+$. Thus $C_+(x)\subseteq C_+(a)$.

**Collection.** Use $x\in a\land A_0(x,y,v)$. For an eligible $x$ at $j+2s$ the ordinary existential supplies an edge by $j+3s$. Since $x\in D$, a chosen edge goes to a $y\in C(b)\cap W^+$. At $2d$ this gives the bounded existential over $b$, which transfers back.

**Choice.** For disjoint $a$ take $x\in a\land y\in x$. Each nonempty member meets $b$ by the same argument. State uniqueness separately. Each tested common point has a chosen source by $2d+1$. Wait to instantiate disjointness on those sources. Each must equal $x$, so functionality forces the points to coincide.

The elementary checks give Extensionality, Foundation, Pairing and the empty set. Closure of $H$ under adjunction gives Infinity. Collection and Separation give Replacement. Pairing codes all further parameters by ordinary first-order deductions. Thus the background proves ZFC.

# 8. The one-round argument

Here is the extra sentence to validate at delay one. Use $J=H$ and $X=I$ as internal sets in this paragraph. Call $B$ a question if $B\subseteq X\cup J$. A batch $F$ is a set of questions, each meeting $J$, with no two distinct questions sharing any member of $J$. For every batch $F$, question $B_0$ and forbidden point $a$, require

$$
\exists p\in X\ \big[p\ne a\ \land\
\forall B\in F\cup\{B_0\}\ (p\in B\leftrightarrow B\in u)\big].
$$

Expand the last condition as one comparison for $B_0$ and a universal over members of $F$. Expand subset and disjointness directly by membership. The extra single question is useful for removing tags.

## Why one round suffices

Let $F,B_0,a$ be available at logical stage $i<d$. Take the sample $p$ at $i+1$. It is fresh, agrees on $B_0$ by the old clause, and is available by the existential deadline $i+s$. Suppose a disagreement occurs on $B\in F$ at the universal test $i+2s$.

**Compress the counterexample.** The pair $(p,F)$ already exists at $i+1$. Its depth-one color there equals its depth-one color at $i+2s$. The latter sees the path through $B$, recording $pEB$, $BEF$ and $BEu$ because $u$ is a mark. Hence some $B^*\in V_{i+2}$ has all three bits, and is itself a disagreement in $F$.

**Verify the tag.** The batch premise applies to $B^*$ by ordinary logical instantiation, since $i+2\le i+s$. Thus its children through $i+2s$ lie in $X\cup J$, and some $h\in J$ through $i+2s$ belongs to it. Apply depth-one stability to $(H,B^*)$ at $i+2$. This brings a common child $h$ into $V_{i+3}$. The batch disjointness clause applies to every rival through $i+4$, since $s\ge 6$. Hence the tag is private in the sample test. Delay one therefore forbids the disagreement. Delay zero does not have to test $B^*$.

## Removing the tags

Inside the theory take a question $A\subseteq I$ and any $h\in H$. Use the single extra question $A$ and the singleton batch $\{A\cup\{h\}\}$. Disjointness of $I,H$ forces both answers to agree. Any countable list of subsets of $I$ can now be given distinct tags from $H$. A sample for that batch answers the entire original list, avoiding the forbidden point.

# 9. Arithmetic strength and scope

**From batches to a measurable.** In the auxiliary theory put $U=u\cap\mathcal P(I)$. Asking about complements, binary intersections, the empty set and $I$ gives the ultrafilter laws. Forbid $a$ while asking about $\{a\}$ to exclude singletons. Ask about a countable list of large sets together with its intersection. The intersection must be large. Thus $U$ is countably complete.

Let $\kappa$ be the least size of a partition of $I$ into small sets. It is uncountable. A failure of completeness below $\kappa$ would partition $I$ by the first failed membership test, plus the small intersection, into fewer than $\kappa$ small pieces. Pushing $U$ along a witnessing partition yields a measure on $\kappa$ [3]. These are first-order deductions in the auxiliary theory. At delay zero only the background theory is used.

**One proof at a time.** Translate a proof of a particular halt into a relational Hilbert proof from the closed axioms checked above. Expand definitions. Let $n$ bound its line count, $L$ its maximum expanded formula size including auxiliary checks, and $m$ the slot bound from page 6. Take $d$ above all translated expression depths and above $100s(n+L+1)$ and the input. Thus the parameter prefixes and the early checks finish before $d$, and even checks starting near $2d$ finish before $4d$.

A line of generalization height $g$ holds for all available assignments through $d-s(g+1)$. Closed axioms propagate by stability. Equality and propositional logic are ordinary. Capture-free substitution follows by induction because domains depend only on stage. Instantiation and distribution use stability over one logical step. Modus ponens stays at one stage and generalization uses the premise $s$ rounds later. The conclusion therefore holds at zero.

**Real computations.** Acyclicity, transitivity and distinct columns collapse $C(H)$ to an actual transitive family of hereditarily finite sets. Each bounded quantifier sees every child of its bound by the next step. Thus bounded checks there are absolute. Use the usual halting certificate consisting of a finite time ordinal, configuration graph and component domains, with bounded checks of initialization, transitions and halt. The theory proves all hereditarily finite sets belong to $H$ by adjunction. Ask for certificates in $H$ for every input there passing the bounded test for the given numeral. Test at its initial vertex. This gives a real halt.

**Uniformity.** For each numeral $d$ expand the true colors of page 4 syntactically to depth $d$. The palette at the next depth is the atomic palette times the power set of the square of the previous palette. Generate proofs of the recursion clauses by that finite expansion, then substitute in the construction proof. PA can verify the proof generator and the reverse inductions on finite codes. Reflection gives actual graphs in the forward direction. The reverse direction gives reflection from graphs.

# 10. A version with two matrix operations

This alternative keeps the stages, elementary checks, matching and sample. Replace both the pair update and the choice of color subsets. No colors need to be computed. Use Boolean matrices at each stage, with rows and columns in $V_i$. Start with the atomic matrices

$$
E(x,y),\quad \Delta(x,y),\quad [y=m]\quad(m=0,H,I,u).
$$

Each displayed bit defines a matrix. Build expressions with two binary operations, where $A_i$ denotes the matrix for expression $A$ at stage $i$:

$$
\begin{aligned}
(A\star B)_i(x,y)&=\neg(A_i(x,y)\land B_i(y,x)),\\
(A\diamond B)_i(x,y)&=\bigvee_{z\in V_{i+1}}
       (A_{i+1}(x,z)\land B_{i+1}(z,y)).
\end{aligned}
$$

A leaf costs one and a gate costs one plus both input costs. Use every expression of total cost at most $d$. These are trees, so repeated subexpressions are charged again. Compute them wherever the padding permits, in particular through $7d$.

**Stability.** For each such expression and $i<7d$, the matrix at $i+1$ restricted to $V_i$ equals the matrix at $i$.

**Image.** For each old $t$ and each such expression $A$, take precisely the edges with $A_{7d}(q,q)=1$ for $q=K(K(t,x),y)$ on page 3. Require the same two matching conditions. The sample rule is unchanged.

## Why the same proof works

The first gate gives all the pointwise operations and converse. In the following identities $1$ denotes the all-ones matrix.

$$
1=\Delta\star(\Delta\star\Delta),\qquad
\neg A=A\star 1,\qquad A^\smile=\neg(1\star A).
$$

Thus ordinary NAND is $A\star B^\smile$. The second gate is exactly the staged composition on page 5. Every expression used in a particular proof expands into some finite tree. Increase $d$ beyond the largest expanded cost, including all auxiliary tests. This increase is computable by primitive recursion.

For the forward direction every gate tree of cost at most $d$ is read from depth-$d$ pair colors by page 5. Thus every graph passing the first version passes the matrix version at the same depth. This direction uses only the definitions and holds in PA.

# 11. Matrix verification and the deadline

For the reverse direction, matrix stability gives both halves of the triangle lemma. For a positive product use its definition at the earlier stage. For a late path evaluate at $7d-1$ and transfer the product back. Pages 5–7 then apply, since each required diagonal expression is among the image tests.

**The two critical paths.** Let $U(x,y)$ mean $xEu$, independent of $y$. It is available as $E\diamond [y=u]^{\smile}$ because the mark $u$ is present throughout. On endpoints $p,F$ use the two products

$$
E\diamond(E\cap\neg U),\qquad
(\neg E)\diamond(E\cap U).
$$

A late disagreement gives one of these. Moving that product back to $i+1$ supplies an offending question by $i+2$. Similarly $E^\smile\diamond E$ at $(H,B^*)$ supplies a tag by $i+3$. This recovers page 8 with the very same one-round deadline. The arithmetic argument on page 9 now proves both equivalences for the matrix version.

## Why the checker is polynomial

Write $N=|V|$. A passing graph has $N\ge 2^d$. Indeed every subset of the initial $d$ vertices $0,\ldots,d-1$ can be built as a column starting at $0$ and adjoining its elements in order. All intermediate vertices lie in $J$, so the required adjunctions finish by stage $d$. Distinct subsets require distinct vertices.

Reject immediately if $d>\lfloor\log_2 N\rfloor$. An expression in prefix order is a word over a fixed alphabet of six leaves and two binary gates. The number of words of lengths at most $d$ is less than $2\cdot 8^d\le 2N^3$. Parse each valid word, then evaluate it by ordinary finite loops over the stages and the matrix entries. This bound includes all syntactic choices, without identifying equivalent expressions.

For each required image task try every candidate $b$ and check nonempty rows and a maximum bipartite matching on at most $2N$ vertices [4]. All remaining tests use reachability or a fixed number of nested loops over vertices and stages. The resulting time is polynomial in the explicit graph size, with no claim of a practical exponent.

The threshold uses a lower bound forced by adjunction, with no padding requirement on the input encoding. This complexity claim is only about checking one proposed graph. The eventual domination statement on page 12 also holds for the matrix version.

# 12. What has been reduced

| Feature | Earlier graph test | This test |
|---|---|---|
| Stored color arguments | Tuples of growing length | Ordered pairs |
| Refinement | Append a vertex to a tuple | Inspect the two sides through one vertex |
| Image test | Color of a quadruple | Diagonal color of a vertex |
| Sampling | Uniqueness of a color over parameters | Private membership tag |
| Logical step | One round | Several rounds |
| Counterexample deadline | One extra round | One extra round |

**An example of the key compression.** Suppose $p$ fails the answer to a question in $F$ because it belongs to the question although $u$ rejects it. At any later active stage this exposes an intermediate vertex $B$ with the bits

$$
pEB=1,\qquad BEF=1,\qquad BEu=0.
$$

These bits all appear in the pair of atomic side colors. Stability of the endpoint pair gives the same pattern at the first possible step. The earlier vertex need not equal the later question, or have its same tag. It belongs to the same batch, which is why the batch premise supplies a tag for the earlier vertex too. The opposite disagreement works with the first and third bits reversed.

**Quantitative consequence.** For a fixed proof of totality use the variable-input form of the computation certificate. Every initial ordinal through $d$ then has a genuine output ordinal in $C(H)$. Its distinct children show that every sufficiently deep passing graph has more vertices than the function's value at $d$.

**Limits.** In the first version the image rule ranges over all subsets of the pair palette. The matrix version reduces this cost. Both still require matching and the finite-set checks on page 2. This proof gives no reduction to a single binary operation or to a bounded number of colors. It is a paper proof of formalizability in PA.

## Background

1. [Weisfeiler–Leman algorithm](https://mathworld.wolfram.com/Weisfeiler-LemanAlgorithm.html). The present update discards multiplicities and changes the domain with the round.
2. [Three-variable statements of set-pairing](https://www.sciencedirect.com/science/article/pii/S0304397504001793). Background on pairing and projections in relation algebra.
3. [Jech, *Set Theory*, chapter 10](https://fa.ewi.tudelft.nl/~hart/37/onderwijs/set_theory/Jech/10-measurable_cardinals.pdf). The classical partition argument.
4. [Hopcroft and Karp, *An $n^{5/2}$ Algorithm for Maximum Matchings in Bipartite Graphs*](https://doi.org/10.1137/0202019). Polynomial-time matching.

These references support the background methods. The timed graph conditions and their proposed calibration are the argument of this draft.
