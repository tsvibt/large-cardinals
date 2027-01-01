> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/first-witness.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# First witnesses in an ordered graph

*A matching-free finite test for arithmetic reflection*  
23 December 2026 · Research draft · No independent review or machine verification

## 1. Result

The data are an upper triangular matrix of bits and the arrival round of each vertex. The diagonal stores one bit per vertex. Each pattern of two sides of a triangle has a **first** intermediate vertex in the order of the matrix. The same operation of taking first witnesses controls logic, set formation and sampling.

Let $P_e$ assert that for every $d\ge 8$ some matrix passes pages 2–3 with delay $e$. The final, simpler test is on pages 2 and 14. Pages 15–16 prove that it has the same strength. The claim, over Peano arithmetic with the usual effective presentations, is

$$
\begin{aligned}
P_0&\iff\mathrm{RFN}_{\Sigma^0_1}(\mathrm{ZFC}),\\
P_1&\iff\mathrm{RFN}_{\Sigma^0_1}(\mathrm{ZFC}+\text{a measurable cardinal}).
\end{aligned}
$$

Reflection means that every individual halting claim proved by the indicated theory is true. This is a revised test. Its equivalence to earlier versions is by arithmetic strength, with no claim that the same graphs work at the same depth.

## What changes

* **Matching disappears.** A nonempty column has a least member. First witnesses make it available on time. Collection follows from a bound on the labels of witnesses. No function graph or range of a selection needs to be furnished.
* **Several rules become column copying.** Copy any union of color classes inside a specified region. This supplies Pairing, Separation, Union and Power Set, and also the bound used for Collection.
* **The special sampling test becomes agreement on one region.** Private tags disappear from the rules. They are useful only in the proof.
* **The numbering handles arithmetic.** No list of vertices representing finite ordinals and no hereditarily finite membership subgraph is required.

The price is an order respected by the edges, a short initial segment with a growth condition and a stronger first-witness requirement. Page 4 explains why the order adds no large-cardinal hypothesis. The checker is polynomial in the explicit matrix size.

# 2. The matrix and its one update

Use labels $0,\ldots,N-1$ with their ordinary order. Write $xEy$ if $x<y$ and entry $(x,y)$ is one. Give each vertex its diagonal bit $u(x)$. Use nested sets

$$
V_0=\{0,h\}\subseteq V_1\subseteq\cdots\subseteq V_{8d}=V,
\qquad r_i=\max V_i,\qquad 0<h<r_1.
$$

Write $C_t(x)=\{z\in V_t:zEx\}$, $W=V_{6d}$, $J=[0,h)$ and $X=(h,r_1]$. Intervals refer to labels regardless of arrival time. Require the columns $C_{6d+1}(x)$ for $x\in W$ to be pairwise distinct.

## Pair colors and first witnesses

At depth zero the color of $(x,y)$ records their order comparison, both directed bits $xEy,yEx$, and $u(x),u(y)$. At step $k=0,\ldots,d-1$, for $x,y\in V_{8d-k-1}$ form

$$
c_{k+1}(x,y)=\left(c_k(x,y),
\{(c_k(x,z),c_k(z,y)):z\in V_{8d-k}\}\right).
$$

The braces denote a set. For each distinct pair of side colors in those braces record the **least label** $z$ realizing it. The label is kept separately and is never part of the color. Each step drops one outer round from the output domain. The final colors are available on $V_{7d}$.

For $S\subseteq V_{7d}$ put $F(S)$ equal to $S$ together with all recorded labels for all ordered pairs from $S$, at all $d$ steps. Apply the operation once. It is monotone since the witnesses depend only on the endpoints.

## Arrival rule

For $0\le i<6d$ require

$$
F(V_i)\subseteq V_{i+1}.
$$

Also, whenever $x\in V_i\cap J$, require

$$
[0,x+1]\subseteq V_{i+1}\cap J.
$$

An early label below $h$ brings in its full prefix and one more label below $h$. This lets us interpret a bounded computation on an actual interval of integers.

# 3. Copying and sampling

## Column rule

For each $0\le i<5d$ compute

$$
Q_i=\{x\in V_{6d+1}:C_{6d+2}(x)\subseteq [0,r_i]\},
\qquad D_i=W\cap F(Q_i).
$$

Thus $Q_i$ contains vertices with low incoming neighbors. $D_i$ includes their first witnesses, restricted to the common comparison window. The two extra rounds in $Q_i$ are for finding endpoints and checking their columns.

For any $a,b\in V_i$, partition $D_i$ by the ordered pair of colors

$$
x\longmapsto \big(c_d(x,a),c_d(x,b)\big).
$$

**Every union of parts, including the empty union, must occur as $C_{6d}(v)$ for some $v\in V_{i+1}$.** This is exact equality on $W$. The new column has no other members in $W$. The anchors $a,b$ may coincide.

## Sample rule

For each $1\le i<d$ require a single $p\in X\cap(V_{i+1}\setminus V_i)$ with

$$
\boxed{\quad pEz\ \longleftrightarrow\ u(z)=1
\qquad\text{for all }z\in V_{i+1+e}\cap F(V_i\cup(J\cap W)).\quad}
$$

This is the only occurrence of $e$. One can choose the first passing $p$ if there are several. The test never asks whether the bit vector is an ultrafilter. No samples need to be supplied in the input.

## Two immediate consequences

Every vertex of $W$ at most $r_i$ lies in $Q_i$ by triangularity, hence in $D_i$. Taking the full union of parts, $D_i$ is the column of a vertex at most $r_{i+1}$. Thus

$$
W\cap[0,r_i]\subseteq D_i\subseteq [0,r_{i+1}).
$$

In particular if $x,y\in V_j$ with $j<6d$ and $x,y\le r_i$ with $i<5d$, every recorded witness for $(x,y)$ is in $V_{j+1}$ and is below $r_{i+1}$. Arrival gives the first bound. For the second, both endpoints belong to $Q_i$ and the witness lies in $W$. We use these two bounds independently.

# 4. Building an ordered universe

For the forward direction fix a numeral $d$. The target theory is ZFC for delay zero and ZFC plus a measurable for delay one. To construct the graph we want a set-like global well-order, meaning that the predecessors of each point form a set. We will use definitions in that order for Separation and Replacement. Arbitrarily ordering the final sample of vertices would not justify these uses.

## An ordered inner model

At delay zero use $L$. At delay one take a measure on a measurable cardinal $\kappa$. Encode a transitive set containing the measure and $\kappa$ by a set of ordinals $A$, and use $L[A]$. Here $A$ is a predicate in the constructible hierarchy. The standard relative constructibility facts give a transitive inner model of ZFC containing $A$, with a canonical well-order definable using $A$ [1].

For clarity, well-order the transitive set and code its membership relation on an ordinal together with the distinguished indices using ordinal pairing. The inner model recovers the relation. Its well-founded extensional collapse agrees with the external collapse, so the original measure belongs to the inner model. The ultrafilter and completeness conditions still hold for all subsets and sequences in that model. The cardinal remains uncountable and a cardinal there.

Work in the chosen inner model. Order sets first by rank and then by the canonical order within a rank. This gives a definable set-like well-order $<$ extending membership. Every nonempty definable class has a first member, by restricting to the predecessors of any one member together with that member.

## Points and answers

Take $0$ to be the empty set and $h$ the first set of rank $\omega$. Its initial segment is exactly the hereditarily finite sets, in order type $\omega$. Each such set has only finitely many predecessors and has a next point still below $h$.

Choose an infinite set $P$ of points of a common rank above $h$, countably many for delay zero and $\kappa$ many for delay one. Transport a free ultrafilter or a measure to $P$, writing it as $U$. Define the answer bit on every set $z$ by

$$
u(z)=1\quad\longleftrightarrow\quad z\cap P\in U.
$$

For each $p\in P$ we have $p\cap P=\varnothing$, so $u(p)=0$. Put a bound strictly above all of $P$ into $V_1$. Then every point of $P$ present in the final graph has its label in $X$.

# 5. The finite construction

Compute true colors by the same recursion over all sets in the ordered inner model. The palette at every fixed depth is finite. Use true least witnesses and call the resulting operation $F^*$. For each true set $S$, $F^*(S)$ is a set by Replacement. Each input pair contributes only finitely many witnesses.

Start with $V_0=\{0,h\}$. At each step add the true first witnesses on all current pairs for all depths through $d$, along with the required small prefixes. Insert a difference witness for each distinct current pair of sets. Do this through the padding rounds. Each task adds only finitely many vertices. The following tasks are performed during the same construction.

## Columns and the two boundary rounds

When $V_i$ is known for $i<5d$, let $B_i$ be the true initial segment through its largest element in the order. Prepare the actual sets

$$
Q_i^*=\mathcal P(B_i),\qquad D_i^*=F^*(Q_i^*).
$$

For each pair of old anchors and each union of true color classes on $D_i^*$, add that subset itself as a vertex at the next round. The number of distinct classes is finite, even though the domain may be very large.

At round $6d+1$ include endpoints in $Q_i^*$ witnessing each $z\in W\cap(D_i^*\setminus Q_i^*)$ as a true first witness. At round $6d+2$ expose any failure of $x\subseteq B_i$ for $x\in V_{6d+1}$ by adding an outside member. Do this for all the finitely many $i$.

After the last round restrict membership and the bits to the vertices, numbering in increasing order. By induction $c_k$ agrees with the true color on $V_{8d-k}$. Each possible side pattern on the next smaller domain has its true least representative in the larger domain. Thus the recorded witnesses for pairs in $V_{7d}$ are exactly the true ones. The outside witnesses give $Q_i=Q_i^*\cap V_{6d+1}$. The added endpoints then give $D_i=W\cap D_i^*$. So each requested union is the trace of a subset inserted on time.

## Samples

At delay zero finish the ordinary round first. Copy the answers on all sets then present by intersecting their chosen sides in $P$. Remove old points and insert a fresh point. It answers its own question correctly since $u(p)=0$. At delay one copy all answers on $F^*(V_i\cup\{x:x<h\})$ at once. This set is countable. Completeness leaves a fresh point and its answers cover the entire finite test. No sample is needed at stage zero.

# 6. Why first witnesses simulate logic

Work now in a single passing graph. The binary expressions below are tools of the proof. No syntax is supplied in the matrix. Start with the atomic bits on a pair and use Boolean operations, converse and relational composition. Count depth by nested compositions. Write $A;B$ in path order, first $A$ and then $B$.

**Reading a color.** A depth-$k$ expression is read from $c_k$. A composition asks whether a listed pair of side colors satisfies its two child expressions. Boolean operations use colors retained by refinement. Transposing the atomic data and reversing and transposing each pair of side colors gives the reversed color. At depth less than $k$, read the retained color at that lesser depth.

**Witness lemma.** On endpoints in $V_j$, $j<6d$, a positive composition of depth at most $d$ has a middle vertex by $j+1$. If both endpoints are at most $r_i$, $i<5d$, the middle vertex may simultaneously be taken below $r_{i+1}$. Indeed select the recorded first representative for a successful side pattern and apply page 3. Conversely a path anywhere in $V_{7d}$ makes the composition true there, since every intermediate domain used by the update contains $V_{7d}$.

## Pairs from columns

The equality bits distinguish $a,b$ from all other vertices in the partition on page 3. Copy just those classes to obtain $[a,b]$ with column $\{a,b\}$ on $W$. For two distinct vertices in $V_{6d-1}$ a difference in $C_{6d+1}$ has an atomic triangle witness in $W$. Thus in the interior all these pairs are unambiguous.

Put $K(x,y)=[[x,x],[x,y]]$. If the inputs arrive by $j$, this code arrives by $j+2$. It also respects the independent label bound. If the inputs are at most $r_i$, the unordered pair belongs to $Q_i$ as follows.

If an early copied pair had an additional member in $V_{6d+2}$ above $r_i$, the endpoints consisting of the copied vertex and $r_i$ would have a path through such a member. Its first representative would already appear in $W$, a contradiction. Thus the pair is in $Q_i$ and its label is below $r_{i+1}$. Two pairing steps put $K(x,y)$ below $r_{i+2}$. All uses of this argument have $i,j$ and the two steps below $5d$.

# 7. Coding lists with pairs

The proof needs to recognize good encodings without accidentally accepting a malformed code as a false witness. The following projections enforce the needed uniqueness [2].

Write $M(z,x)$ for $xEz$. Set $P=M;M$, $Q=M;\neg M$, $A=P\cap\neg Q$ and $B=P\cap Q$. With $1$ the universal relation and $\Delta$ identity set

$$
\begin{aligned}
\mathrm{dom}(S)&=\Delta\cap(S;1),&
\mathrm{one}(S)&=S\cap\neg(S;\neg\Delta),\\
L&=\mathrm{one}(A),&
R&=\mathrm{one}\big(B\cup((\Delta\setminus\mathrm{dom}(B));A)\big).
\end{aligned}
$$

On interior vertices a competing value defeats the uniqueness test by the witness lemma. On $K(x,y)$, $A$ finds the element common to both children. $B$ finds the noncommon element, and the expression for $R$ falls back to the common one when $x=y$. Thus $L$ reads $x$ and $R$ reads $y$. Any purported contrary path in a positive test can be brought into $W$ by the lemma, where the child columns are exact. The uses below start below stage $5d$ with depth less than $d$, so successive witnesses remain inside $W$.

## Translation

Start a list at $0$ and append $y$ by $q\mapsto K(q,y)$. Any vertex projecting to the same list, terminating at $0$, is a valid code. Include the vertices of those paths when bounding the stage of a code.

For a formula $A$ on a list of slots build a diagonal test $T_A$. Access slot $j$ of a length-$m$ list by a path $S_j$ of $m-j$ left projections and one right projection. For a binary atom $D$ on slots $j,k$ use

$$
\Delta\cap(S_j;D;S_k^{\smile}).
$$

Unary bits test a single slot the same way. Use relative Boolean operations on the diagonal. With bound variables renamed to fresh last slots, set

$$
T_{\exists y\,A}=\mathrm{dom}\big(L^{\smile};(\mathrm{dom}(R)\cap T_A)\big).
$$

A witness to this test is a vertex with the given code as its left projection and a unique right coordinate. The old code is therefore extended by one legitimate slot. Nothing demands that this particular extension be canonical. Constants used in the proof can be supplied as additional slots.

# 8. Logical time and the label bound

Let $m\ge 2$ bound all list lengths used in a fixed finite proof, including subformulas, auxiliary tests and dummy arguments. Put $s=2m+4$. Evaluate a quantifier at stage $j$ over $V_{j+s}$ and evaluate its body there. Boolean operations keep the stage. Use $d$ above the translated expression depths with $2m<d$. For a formula of quantifier depth $l$ work where $j+sl\le4d$.

**Truth lemma.** At an assignment from $V_j$, on any valid code present with its paths by $j+2m$, $T_A$ agrees with this moving evaluation. The atomic case follows from the projections and the witness lemma. An existential test gives the extension vertex by $j+2m+1$ and its right coordinate by $j+2m+2$. The inductive hypothesis applies to the longer code at $j+s$. Conversely a logical witness by $j+s$ gives a canonical extension by $j+s+2$. Induction and the reverse path implication give the positive test.

The same canonical code works at every later eligible stage. Hence truth is stable. We can wait to instantiate a universal on a later argument, or find a late witness and transfer existential truth back.

**Bounded witnesses.** If the assignment labels are also at most $r_i$, where $i+2m+2<5d$, a true existential has a witness by $j+s$ of label at most $r_{i+2m+2}$. In fact each code append costs two steps on both scales by page 6. Apply the simultaneous bounds of the witness lemma to the extension and its right coordinate. The truth lemma validates the body there at logical time $j+s$.

## Collection without an image operation

Suppose $a$ and all additional parameters are available by $j$ in the check of a closed Collection axiom. Use the full column $D_{j+s-1}$ as $b$, available by $j+s$. For $xEa$ tested at $j+2s$, all assignment labels including $x$ are at most $r_j$, because $x<a$. Thus

$$
\exists y\ A(x,y,\bar t)
\quad\Longrightarrow\quad
\exists y\in b\ A(x,y,\bar t).
$$

Indeed, apply bounded witnesses at time $j+2s$ with label index $j$. This gives $y$ by $j+3s$ with label at most $r_{j+2m+2}\le r_{j+s-1}$. It belongs to $D_{j+s-1}$ by page 3. The same single column works for all eligible $x$, independently of which witnesses their rows use. This is the step that replaces matching for Collection.

# 9. The remaining set axioms

Use the ordinary language of membership expanded by the order and the unary bit. Use constants for $h,r_1$ when convenient. Separation and Collection are allowed for formulas in the expanded language. Extra constants can instead be free parameters in universally closed schemes.

**Basic deductions.** The empty set is vertex $0$. Distinct early vertices have a difference witness by the next round, by the distinctness check and an atomic triangle. This gives Extensionality. Page 6 gives Pairing. The label order is linear and extends membership. Every nonempty column tested early has its least member available by the next round. Use the first representative of the pattern of that least member between the column vertex and itself. Any smaller member in the tested domain would contradict minimality. This proves the least-member axiom for sets, giving Foundation and, with Separation and Replacement, Choice.

**Definable cuts.** At stage $j$ with a set $a$ and parameter $v$, consider a property $P(a,v,x)$. Form $t=K(K(0,a),v)$ by $i=j+4$. Membership in the binary relation

$$
(L^{\smile};T_P);R
$$

on $(t,x)$ tests the existence of a good extension coding $a,v,x$. In the interior it agrees with $P$ by pages 6–8. A positive path gives such an extension in one step, and a true formula supplies the canonical extension. Thus $c_d(x,t)$ suffices to test the property. Use anchors $t,t$ on $D_i$ and copy exactly the classes where the relation is positive. The new vertex arrives by $j+5\le j+s$.

For $x$ tested at $j+2s$ its membership in that column therefore agrees with $P$ provided every positive $x$ lies in $D_i$. Here are the needed cases.

* **Separation.** For $x\in a\land A(x,v)$ we have $x<a\le r_i$.
* **Union.** A grandchild of $a$ also has label below $a$.
* **Power Set.** If $x\subseteq a$ holds at the logical test but $x$ had a child in $V_{6d+2}$ above $r_i$, the first triangle between $x$ and $r_i$ with such a child gives a counterexample by $j+2s+1$. So $x\in Q_i\cap W\subseteq D_i$.

One parameter suffices for Separation by ordinary deductions coding finite parameter lists with ordered pairs. Collection and Separation give Replacement. The intervals $J$ and $X$ are sets by copying their order cuts using anchors $h,r_1$ at stage one. The initial interval provides Infinity as explained on page 11.

# 10. Why one more round still matters

We verify an auxiliary sentence at delay one. In the interpreted theory use $J$ and $X$ as abbreviations for the order intervals on page 2. Call $B$ a question if $B\subseteq X\cup J$. Call $G$ a batch if its members are questions, each contains a tag from $J$, and distinct members share no tag from $J$. For every batch $G$, question $B_0$ and forbidden point $a$ the sentence asks for

$$
\exists p\in X\ \big[p\ne a\ \land\
\forall B\in G\cup\{B_0\}\ (p\in B\leftrightarrow u(B)=1)\big].
$$

Expand the last clause as one comparison on $B_0$ and a universal over $G$. Expand intervals as order tests. The predicate $u$ denotes the bit, with no filter axioms.

## The finite check

Let $i$ be the stage after the universal parameters are chosen. Take $1\le i<d$ with ample room. Choose the sample at $i+1$. It differs from $a$, and $B_0$ is tested since $V_i\subseteq F(V_i\cup(J\cap W))$. Suppose a member of $G$ violates agreement at the universal test $i+2s$.

**First triangle.** The endpoints $p,G$ exist by $i+1$. The atomic side colors through the offending member record the three bits $pEB$, $BEG$ and $u(B)$. The first representative of this pattern lies in $V_{i+2}$. Call it $B^*$. It is a disagreement in the same batch.

**Second triangle.** Since $i+2\le i+s$, the batch premise applies to $B^*$. Take its tag $t\in J$ by $i+2s$. Between $t,G$ consider the atomic side pattern through $B^*$. Its first representative is in $V_{i+2s+1}$ and is a batch member containing $t$. By disjointness it must equal $B^*$. For this use of disjointness, wait to instantiate the premise after all three vertices are present, using page 8.

Thus $B^*\in F(V_i\cup(J\cap W))$ since the endpoints $t,G$ lie in its input. It also arrived by $i+2$. Delay one tests it, a contradiction. Delay zero need not test it. The two arguments do different jobs. The first supplies the deadline, the second puts the offending vertex in the tested region.

# 11. Set theory and actual computations

**Infinity.** In the auxiliary theory $J$ is a set with a linear order, a first point, and no greatest point. These facts hold in the moving interpretation because $0<h$ and every tested $x<h$ has $x+1<h$ available by the next step. Every nonempty subset has a least point by page 9. Hence the order type is a nonzero limit ordinal, yielding Infinity. The well-order collapse here needs no prior Infinity axiom. By well-founded recursion on a set send each point to the set of values of all earlier points, using Replacement.

**The measure.** For $A\subseteq X$ and $t\in J$ use $A$ as the extra question and $\{A\cup\{t\}\}$ as the batch. Their bits agree since $X$ is disjoint from $J$. Give any countable list of subsets of $X$ distinct tags from $J$. The batch axiom therefore yields a point of $X$ answering that original list, avoiding any forbidden point.

Use Separation to form $U=\{A\subseteq X:u(A)=1\}$. Testing complements, intersections, $X$ and the empty set proves the ultrafilter laws. Forbidding $a$ while testing $\{a\}$ excludes singletons. Test countably many large sets and their intersection to obtain countable completeness. The least number $\kappa$ of small pieces partitioning $X$ is uncountable. Failure of completeness below $\kappa$ would give too small a partition by the first failed test, plus the small intersection. Push $U$ along a witnessing partition to get a measure on $\kappa$ [3]. These are ordinary first-order deductions inside the auxiliary theory.

## Reading an actual computation

Use a deterministic counter machine. In the auxiliary theory, a halt gives a history with time and register values in initial segments of $J$. Embed each finite ordinal into the successive points of $J$. Use a final time $T$ and a common register bound $M$, both in $J$. Represent register values by sets of pairs of times and values, and control states by one set of times per state. Require unique entries, initialization, correct consecutive steps and a final halt. Quantify over $[0,T]$ and $[0,M]$, expanding intervals by order. Zero is the first point, successor means no intervening point. For a fixed input use its finite successor description.

When the history vertices have appeared, wait one more round. Every label through both bounds is present by page 2. Interpret entry predicates at that stage and use stability for later tests. Thus the bounded intervals, order, zero and successor are the actual finite ones. The checks give a real machine run even if the graph's history vertices have other, untested members.

# 12. Closing the proof

## One proof at a time

Translate the target proof of a halt into a relational Hilbert proof from the closed auxiliary axioms. At delay zero omit the batch sentence. Start logical evaluation at stage one so the two cut points are available. Expand definitions and include all auxiliary tests in the bounds of page 8. With $n$ proof lines and maximum expanded formula size $L$, take $d$ greater than the expression depths and $100s(n+L+1)$. This leaves room for all parameter prefixes, instantiations, codes and the final history check.

A line with at most $g$ generalizations along any dependency path holds on every available assignment from stage one through $d-s(g+1)$. Closed premises propagate by stability. Equality and propositional logic are immediate. Capture-free substitution commutes with evaluation since the quantifier domains depend only on stage. Instantiation and distribution use stability across one logical step. Modus ponens stays at one stage. Generalization uses its premise $s$ rounds later. This proves the invariant and hence the conclusion at stage one. Page 11 then supplies a real halt.

## Uniformity over arithmetic

The forward construction produces a different target-theory proof for each numeral $d$. Expand the true-color formulas recursively. From a finite palette $P$ the next palette is contained in $P\times\mathcal P(P^2)$. The clause for each side pattern is an existential over an intermediate set. Least witnesses are defined by absence of an earlier realization. PA can generate the formulas and proofs of these clauses by recursion on syntax. Substitute them into the finite construction, using the fixed inner-model interpretation and the associated schema translations. There is no uniform truth predicate over all depths.

Thus PA verifies that the target theory proves each individual finite existence claim. Reflection gives $P_e$. Conversely the proof translation, size bounds, finite tests and reading of the computation above are inductions and operations on finite codes. They yield reflection from $P_e$. This is a paper argument for formalizability.

## Growth

For a proof of totality use the variable-input version of the history check. To test input $d$, wait until $d+1$ when label $d$ is present below $h$, by induction on the prefix rule. Use the theory's totality assertion for the natural-number part of $J$, namely the least subset containing zero and closed under successor. The next page makes this last step precise.

# 13. Checks and limits

**Variable inputs.** The auxiliary theory proves that the natural-number part $B$ of $J$ exists, contains zero, is successor closed and supports the translated computations. Use a conclusion existentially supplying $B$ with these properties, including the universal assertion about histories on $B$. All natural labels that appear in a tested initial segment have their actual immediate successors when these too have appeared. Once its vertex appears, wait until label $d$ and its entire prefix have appeared. By stability the closure statement may be tested on this prefix. External induction on the actual labels gives $0,\ldots,d\in B$. Apply the histories clause at $d$. The actual output is a label below $N$. Thus, assuming existence, minimum vertex count eventually strictly exceeds each function provably total in the corresponding theory.

**Checking time.** Compute color identifiers by sorting records of previous identifiers. At each of $d$ steps there are at most $N^2$ pairs and at most $N$ intermediate vertices per pair. Record first representatives while grouping equal patterns. All tests except column copying use a polynomial number of elementary loops. Explicit rounds take polynomial space and time in the listed input. If $d$ is given in binary, reject first if $6d\ge N$, since the prefix rule forces $0,\ldots,6d<h$.

For each column partition with $k$ nonempty classes, reject if $2^k>|V_{i+1}|$. Distinct unions require distinct column traces. Otherwise there are at most $N$ unions to compare. Equivalently, count the distinct available traces which are unions of whole parts with nothing extra in $W$. Their count must be $2^k$. This checks the rule without enumerating unions. These bounds concern verification of supplied data only.

**What is still present.** The color depth grows with $d$. Copying a column for every union of classes carries substantial comprehension strength. The initial segment condition supplies standard finite intervals. No equivalence to a single algebraic identity is claimed.

## Background

1. Jech, *Set Theory*, chapter 13, on relative constructibility. See also [Cavitt, §3.2.4](https://legacy-www.math.harvard.edu/theses/senior/cavitt/cavitt.pdf#page=40).
2. [Three-variable statements of set-pairing](https://www.sciencedirect.com/science/article/pii/S0304397504001793), on projections in relation algebra.
3. [Jech, *Set Theory*, chapter 10](https://fa.ewi.tudelft.nl/~hart/37/onderwijs/set_theory/Jech/10-measurable_cardinals.pdf), on countably complete ultrafilters.

The pair update is related to [Weisfeiler–Leman refinement](https://mathworld.wolfram.com/Weisfeiler-LemanAlgorithm.html). Here the intermediate domain shrinks, multiplicities are discarded and the first representatives are used separately. The timed construction and claimed equivalences are the argument of this draft.

# 14. Short form of the final test

Here is a second reduction. It has the same two reflection equivalences. This page and the pair update on page 2 give the complete rules. Pages 15–16 justify the changes.

Use one upper triangular Boolean matrix and arrival times as on page 2. Read $u(x)$ from its diagonal, reserving $E$ for the strictly upper triangular entries. Use the same $V_i,r_i,h,W,J,X$, the same distinctness check, and exactly the same pair colors and first representatives.

**Grow.** Require $F(V_i)\subseteq V_{i+1}$ for $i<6d$. Require each $V_i\cap J$ for $0\le i\le6d$ to be a proper initial segment of $J$.

**Append.** For $i<5d$ retain the regions

$$
Q_i=\{x\in V_{6d+1}:C_{6d+2}(x)\subseteq[0,r_i]\},
\qquad D_i=W\cap F(Q_i).
$$

For every $a,t\in V_i$, $x\in D_i$ and $0\le k\le d$, require some $v\in V_{i+1}$ with

$$
\boxed{\quad C_{6d}(v)=C_{6d}(a)\ \cup\
\{y\in D_i:c_k(y,t)=c_k(x,t)\}.\quad}
$$

Thus a single step adds one color class to one column. Only one anchor $t$ is used to define the class.

**Sample.** For $1\le i<d$ form the set of first middle vertices of directed paths of length two from an available small label to an old vertex,

$$
L_i=\left\{\min\{z:tEz\land zEa\}:t\in J\cap W,\ a\in V_i\right\}.
$$

Omit empty minima. Take the minimum over all vertices. Require one $p\in X\cap(V_{i+1}\setminus V_i)$ satisfying

$$
\boxed{\quad pEz\ \longleftrightarrow\ u(z)=1
\quad\text{for all }z\in L_i\cap V_{i+1+e}.\quad}
$$

That is the only occurrence of $e$. Neither all unions of classes nor the earlier general sampling region is used here. Testing the rules takes polynomial time by grouping realized colors and directly comparing columns.

# 15. Why one class at a time suffices

**Forward check.** The original column rule implies the append rule on the same graph. Indeed $C_{6d}(a)\subseteq D_i$ by triangularity, and membership in this column is an atomic bit of the color relative to $a$. The other summand is read from the final color relative to $t$ by truncation. Thus the union was one of the earlier tests. For the new prefix convention modify page 5 by filling in all predecessors below $h$ of any new point below $h$, before sampling. This adds only finitely many sets. Continue the old prefix growth through the padding stages, ensuring properness. The sample itself lies above $h$.

**Arrival and label bounds.** Every $x\in D_i$ still has label below $r_{i+1}$. Append its own class to the empty column. The result contains $x$, so the conclusion follows by triangularity. This proves both bounds on page 3 again. The initial segments grow by at least one label per round. For the last currently present small label $x$, the atomic pattern through its immediate successor between $x,x$ has that successor as first witness. Properness guarantees this successor is still small. The next initial segment includes it. This recovers the original prefix rule.

**How to take unions.** The domains $D_i$ are increasing because the $Q_i$ are increasing and $F$ is monotone. Fix an anchor $t$ and a depth $k$ independent of graph depth. Suppose we need a union of selected $c_k(-,t)$ classes on $D_i$. For each selected class occurring there, retain one representative in $D_i$. Starting with $0$, append those classes successively. The representatives remain eligible. The result agrees exactly on $D_i$. On the larger region it can pick up further vertices, but only of selected colors. No unselected vertex enters.

Let $p_0$ bound the number of atomic colors and set $p_{k+1}=p_k2^{p_k^2}$. At most $p_k$ steps are needed. This is why the rule offers all truncations down to zero. A fixed proof needs only depths up to a fixed $k_*$, even as $d$ grows.

**Pairing.** The atomic class of $x$ relative to itself is a singleton at every stage. Two appends give $[x,y]$ and four give $K(x,y)$. The label argument on page 6 still works, with at most four label steps per ordered pair. These are deliberately generous bounds.

# 16. Keeping the proof and sample synchronized

**Logical steps.** Let $k_*$ bound all expression depths used in the fixed translated proof, including the cuts on page 9. Take $s=4m+p_{k_*}+32$, then enlarge $d$ according to page 12. The truth lemma uses $4m$ instead of $2m$ rounds to build a list. Its extension and projection cost two further rounds. The bounded witness is therefore at most $r_{j+4m+2}$ for assignment labels at most $r_j$.

For Collection, start at $i=j+4m+2$ and append all atomic classes on $D_i$ with anchor zero. The result by $j+s$ contains $D_i$, sufficient for every required witness. For Separation, Union and Power Set the parameter code is available by $j+8$. Use page 15 on the classes selected by the binary test on page 9 at its own depth. Every eligible positive vertex is already in the starting region. Later additions have the same positive test, so the biconditional on tested vertices holds. For the intervals, first cover $[0,r_1]$ by appending all atomic classes on $D_1$, then use Separation with the order tests. In each case the checked existential has enough room. The new bounds are primitive recursive in the proof.

**Why paths suffice.** Every member of $L_i$ belongs to $F(V_i\cup(J\cap W))$. The first middle vertex realizes an atomic side pattern and is the first representative of that pattern. Thus the forward proof on page 5 works unchanged after filling prefixes.

In reverse, use the batch sentence of page 10 with **no extra question** $B_0$. The first triangle supplies an offending $B^*$ on time, exactly as before. For its tag $t$, take the very first middle vertex on a path from $t$ to $G$. This vertex arrives by the next round after $t,G$ are available because it is a first representative. It shares the tag, hence equals $B^*$. Thus $B^*\in L_i$ and delay one forbids the disagreement.

**Removing the last special case.** Define the bit of $A\subseteq X$ by the bit of $A\cup\{t_0\}$ for a fixed $t_0\in J$. Any other tag gives the same bit. Put both tagged copies in a two-question batch. They have disjoint tags and every $p\in X$ answers them identically. So arbitrary countable lists can use distinct tags as before, giving the measure on page 11. This proves both equivalences for the short form, including the domination conclusion. The argument concerns this family of finite tests. It leaves open a reduction to a fixed algebraic identity.

