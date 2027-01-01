> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/graph-colors.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# A graph test without named tables

*One extra round and a measurable cardinal*  
23 December 2026 · Research draft · Paper argument, not independently verified

## Result

The witness is a finite directed acyclic graph, an increasing sequence of vertex sets, and a few marked vertices. The test computes all colors from the graph. There are no supplied tables, table names, operations on tables, stored selections, row records or projections.

Write $G_e$ for the assertion that for each $d\ge 6$ some graph passes the test on pages 2–3 with delay $e$. With the usual effective presentations, the proposed equivalences over Peano arithmetic are

$$
\begin{aligned}
G_0 &\iff \mathrm{RFN}_{\Sigma^0_1}(\mathrm{ZFC}),\\
G_1 &\iff \mathrm{RFN}_{\Sigma^0_1}(\mathrm{ZFC}+\text{a measurable cardinal}).
\end{aligned}
$$

Here reflection means that every individual halting claim proved by the indicated theory is true. The proof follows on pages 4–8. Neither assertion relies on the previous graph equivalence.

## Three ideas

**Color by extension.** Start with the edges on a tuple. Repeatedly record the set of colors obtainable by appending a vertex from the next stage. Require that waiting one stage does not change the result. This is the moving-domain version of the familiar finite-rank types in Ehrenfeucht–Fraïssé theory [1].

**Take images.** A color test on four vertices, two of them fixed, draws a bipartite graph. Select at most one edge per left vertex. A single rule for representing the right endpoints by a column gives Pairing, Union, Power Set, Separation, Collection and Choice. It also removes the earlier rule that supplied a common bound on unions and power sets.

**Test a uniquely colored vertex.** An old vertex $F$ and an index $h$ may distinguish a subset $b$ from every other vertex by color. The sample must copy one bit on each such $b$:

$$
pEb\quad\longleftrightarrow\quad bEu.
$$

No row object has to be manufactured by the sampling rule. In the reverse proof the background theory itself proves that the desired row exists and is unique.

**Tradeoff.** This reduces the data and the number of separate constructions. Computing colors can be very expensive. The color recursion still implements quantification.

# 2. Graph and colors

Choose nested finite sets $V_0\subseteq\cdots\subseteq V_{2d}=V$ and an acyclic relation $E$ on $V$. Write $C(a)=\{x:xEa\}$. Mark vertices $0,H,I,u$ at stage zero. For the checks at stage $i$, old means in $V_i$ and next means in $V_{i+1}$.

## Color

$C^0_i(\bar t)$ is the full pattern of equalities and directed edges on the ordered tuple together with the four fixed marks. Recursively put

$$
C^{k+1}_i(\bar t)=
\left(C^0_i(\bar t),\ \{C^k_{i+1}(\bar t,x):x\in V_{i+1}\}\right).
$$

Use sets, so repeated colors are counted just once. Write $c_i=C_i^d$. The final $d$ stages give the recursion room. A color at any lower depth is obtained by truncation.

**Stability.** For $0\le i<d$, on every tuple of length at most $d$ in $V_i$ require

$$
c_i(\bar t)=c_{i+1}(\bar t).
$$

In the remaining rules the stage ranges from $0$ through $d-5$. Write

$$
W=V_{i+4},\qquad W^+=V_{i+5},\qquad C_+(a)=C(a)\cap W^+.
$$

Whenever we color vertices in this window, use $c_{i+5}$.

## Elementary checks

* Distinct old vertices have a next vertex in the symmetric difference of their columns. Every nonempty old column has a next member whose column is disjoint from it.
* $C(0)=\varnothing$. The column $C(H)$ is transitive, its members have distinct columns, and it contains the initial vertices $0,1,\ldots,d\in V_0$, with $C(k)=\{0,\ldots,k-1\}$.
* For old $a\in C(H)$, all members of $C(a)$ are next. For old $a,b\in C(H)$ there is a next $z\in C(H)$ with $C(z)=C(a)\cup\{b\}$.
* $C(I)$ and $C(H)$ are disjoint.

The elementary checks retain a way to read an actual computation out of the graph. Only $H$ needs the explicit adjunction operation. In the rest of the graph ordinary set formation will follow from the image rule.

# 3. Two finite tests

## Image

Form $D\subseteq W$ by starting with $V_i$ and repeatedly going down either of the following two kinds of step within $W$ until there is no change:

$$
a\longmapsto x\quad\text{if}\quad xEa\quad\text{or}\quad C_+(x)\subseteq C_+(a).
$$

Fix any two old vertices $a,t$. On two copies of $W^+$ draw any bipartite relation $R$ that is constant on equal colors of $(a,t,x,y)$. Equivalently, choose any subset of the colors actually occurring and keep precisely the edges with a chosen color. Call this choice of colors a mask.

**For every such choice** there must be a next vertex $b$ passing both tests below. Keep only the right vertices in $C(b)$.

1. Each $x\in D$ that had a neighbor still has one.
2. There is a matching covering all right vertices in $C(b)\cap W$.

In condition 2 the matching uses distinct left partners. A left vertex used in the matching may also witness condition 1. The slightly larger window $W^+$ allows a partner of an endpoint in $W$ to arrive one step later.

**Equivalent description.** There is a partial function $f\subseteq R$ such that

$$
D\cap\mathrm{dom}(R)\subseteq\mathrm{dom}(f),\qquad
C(b)\cap W\subseteq\mathrm{ran}(f)\subseteq C(b).
$$

The equivalence is proved on page 8. Nothing is stored for the next round.

## Sample

For each stage $i$ choose one $p\in C(I)\cap(V_{i+1}\setminus V_i)$. Test it for every

$$
F\in V_i,\qquad h\in C(H)\cap V_{i+1+e}.
$$

For each $b\in W$ satisfying both conditions below, require $pEb\leftrightarrow bEu$.

1. $C_+(b)\subseteq C_+(I)$.
2. No other $b'\in W$ has the same color of $(F,h,b')$ as $(F,h,b)$.

This is the only occurrence of $e$. The test never asks whether $F$ codes a function. Uniqueness here is measured against all of $W$, including vertices failing condition 1.

## Finiteness

The graph alone with its stages and marks determines the test. One can compute the colors by sorting finite records, find $D$ by finite reachability, and enumerate the subsets of realized colors and candidate edge choices. These are primitive recursive checks. No formulas, proofs or axiom enumeration occur in the definition.

# 4. Constructing a graph

Fix a numeral $d$. Work in the universe of sets with actual membership, $H=V_\omega$, and an infinite $I$ disjoint from $H$. Use a free ultrafilter $u$ on a countable $I$ for delay zero. For delay one take a measure on a copy of a measurable cardinal.

Define true colors by the recursion on page 2, allowing each appended object to be any set. For fixed tuple length and depth there are only finitely many possible colors, by induction using the finite power set operation. Each color is definable by a formula at that fixed depth.

**Routine closure at every step.** From the current finite list add representatives of every realized one-point extension color over its tuples, two distinct representatives when two exist. Do this for tuple lengths up to $2d$ and extension colors of depths through $d$. Also witness every genuine failure of inclusion between current sets by a point of the difference. Perform the elementary checks by taking actual witnesses. Do this through the padding stages as well.

Consequently every color used by the test agrees with the true color. Induct on depth with tuple length plus remaining depth at most $2d$, staying within the available stages. The representatives give one inclusion of the extension spectra and actual membership gives the other. In particular stability holds. The difference witnesses make inclusions measured on $W^+$ correct for pairs from $W$.

**Image tasks.** When $V_i$ is known let $\alpha$ be the largest rank of one of its members. Prepare for every mask on the finite palette of true colors. Each mask defines a relation on all sets. On the source set $\{x:\mathrm{rank}(x)\le\alpha\}$, use Collection and Choice to choose one target for every eligible source. Insert the actual range $b$ at $i+1$. Retain the chosen function during construction.

For each retained function add the image of every current source in its domain and one preimage of every current range member at the next step. In the eventual window every member of $D$ has rank at most $\alpha$, since both downward steps preserve that bound. Restricting the function to edges with both endpoints in $W^+$ therefore passes the image test. Any mask on realized colors extends to a mask on the full palette.

**Sample tasks.** For each relevant $F,h$, consider every true color singling out just one set $b\subseteq I$. Take the side of $b$ selected by $u$. At delay zero finish all other work for the round first, then use the finitely many $h$ present. Adding $p$ cannot add an $h$, by disjointness. At delay one use all of $H$, which is countable. The intersection remains large, so choose $p$ outside the finite old list. If a tested color had two true realizations, both would appear by $i+3$, contradicting uniqueness in $W$. This proves the sample test.

# 5. What the colors prove

At stage $j$ interpret each quantifier over $V_{j+1}$ and evaluate its body at $j+1$. Atomic formulas use the graph and Boolean operations keep the stage unchanged. Use only equality and membership, with the four marked constants.

**Truth lemma.** For a formula of quantifier depth at most $d$ with at most $d$ listed arguments, its truth at an active stage $j\le d$ depends only on the color $c_j$ of those arguments. The induction for an existential asks whether at least one of the extension colors makes the body true. Along a branch the assignment list can grow to $2d$, which is allowed by the recursion. Repeated, omitted and reordered arguments are harmless because atomic diagrams remember all slots.

Consequently the value stays fixed as long as the arguments remain available and the stages are active. A universal statement can be moved forward to test a newly arrived argument. An existential can be moved backward after finding a late witness. Use this only within the active stages.

## The image test as comprehension

Work at stage $i$ after choosing parameters $a,t$. Fix a property $P(x)$ with these parameters and use the color mask for

$$
R(x,y)\equiv (x=y\land P(x)).
$$

By the truth lemma the mask exists on $W^+$ and agrees with earlier tests of $P$. The image rule gives a next $b$. For $x\in V_{i+2}$,

* $xEb$ implies $P(x)$, since $x$ is a right endpoint and the edge is diagonal.
* If $x\in D$ and $P(x)$, its only possible chosen edge is $(x,x)$, so $xEb$.

For each of the following properties every positive $x$ at $i+2$ belongs to $D$.

| Desired column | Property $P(x)$ | Why $x$ lies in $D$ |
|---|---|---|
| Pair | $x=a$ or $x=t$ | Old vertex |
| Union | $\exists z\in a\ (x\in z)$ | Two downward edges, with $z$ by $i+3$ |
| Power set | $x\subseteq a$ | Move to $i+4$ to test all of $W^+$ |
| Separation | $x\in a\land A(x,t)$ | One downward edge |

This proves the respective existential at $i$ with the correct universal test at $i+2$. For the power set, moving $x\subseteq a$ to $i+4$ is essential. It gives precisely $C_+(x)\subseteq C_+(a)$.

# 6. Collection, Choice and the sample

**Collection.** Use the mask $R(x,y)\equiv x\in a\land A(x,y,t)$. For any $x\in a$ tested at $i+2$, a positive existential gives an eligible edge by $i+3$. The image rule picks an edge to some $y\in C(b)\cap W^+$. At $i+4$ this proves $\exists y\in b\ A(x,y,t)$, which transfers back to $i+2$. This gives the strong form collecting witnesses for all eligible $x$.

**Choice.** Suppose $a$ is disjoint, meaning distinct members have no common element. Use $R(x,y)\equiv x\in a\land y\in x$. As above every nonempty member meets $b$. State existence and uniqueness as separate conjuncts. For uniqueness, two tested common points of $x$ and $b$ occur by $i+4$, hence each has a chosen source in $W^+$. Each source belongs to $a$ and contains the point. Wait until the sources are present, then instantiate disjointness. Both sources equal $x$, so the two points coincide by functionality. This proves Choice for disjoint families, which suffices by tagging.

The elementary checks give Extensionality, Foundation and the empty set. Pairing and Union yield adjunction. The closure of $H$ under adjunction gives Infinity, and Separation and Collection give Replacement. One extra parameter $t$ in the schemes suffices since finite parameter lists can be coded by nested ordered pairs. This reduction takes place in ordinary first-order deductions after obtaining Pairing. It does not assume tuple codes in the finite graph.

## Reading the sample

Let $A(F,h,b)$ say that $b$ is the subset of $I$ with elements $x$ for which $\langle h,x\rangle\in F$. In the background theory, Separation and Extensionality give existence and uniqueness for every $F,h$. Validate that fixed proof first, as explained on page 7. Allow enough stages for all the following uses.

Given $F$ and a forbidden point $a$ at stage $i$, choose the sample $p$. It is fresh. At delay one, every $h\in H$ tested at $i+2$ has a witness $b$ for $A$ by $i+3$. Moving $b\subseteq I$ to $i+4$ gives the required inclusion. If another $b'\in W$ had the same color, the truth lemma at $i+5$ would give $A(F,h,b')$ as well. Instantiate uniqueness after both are present. Hence the sample rule gives $p\in b\leftrightarrow b\in u$.

This proves the sentence asserting that for every $F,a$ one point $p\in I$ different from $a$ copies the $u$-answers on all $H$-indexed rows of $F$. The quantifier over $h$ is precisely the additional round.

# 7. From one graph to reflection

**The large cardinal deduction.** Inside the auxiliary set theory, code any $H$-indexed family of subsets of $I$ by its incidence pairs. Taking $U=u\cap\mathcal P(I)$, simultaneous realization proves the Boolean ultrafilter laws by testing complements and binary intersections. Forbidding $a$ while testing $\{a\}$ excludes singletons. Testing a countable list of large sets together with its intersection proves countable completeness, since $H$ is infinite.

The least number $\kappa$ of small pieces partitioning $I$ is uncountable. Intersections of fewer than $\kappa$ large sets are large, since otherwise the first failed membership test and the small intersection partition $I$ into too few small sets. Pushing $U$ along a witnessing partition gives a measure on $\kappa$. This is a deduction in the interpreted theory [2].

**Checking a proof.** Translate a fixed target proof into the auxiliary theory. Include the background proof of row existence and uniqueness before using the sample sentence. Use a Hilbert calculus with closed nonlogical axioms and expand all abbreviations. Take $d$ larger than all formula sizes and large enough for the following stage costs. If $L$ bounds expanded formula sizes and $n$ counts all proof lines including the background proof, $100(L+n+1)$ suffices.

The axiom checks start at stage zero, using at most $L$ for the parameter prefix, five for the window and at most $2L+5$ for extra instantiations. Stability propagates closed premises. For the background proof, each generalization removes one stage at the upper end of the available interval. A line with at most $g$ generalizations on any dependency path holds for all available assignments through stage $d-1-g$, reserving the last active step for logical axioms. Thus row uniqueness is available throughout the early stages needed for the sample check. Repeat the proof induction with that sentence now verified. Propositional and equality rules are immediate. Instantiation and quantifier distribution use stability across one step. Generalization at $j$ uses its premise on all assignments at $j+1$. Modus ponens uses no step.

**Extracting arithmetic.** $C(H)$ collapses to a transitive family of hereditarily finite sets by acyclicity, transitivity and distinct columns. Bounded set formulas there are absolute by induction since every child arrives by the next step. Translate a halting proof to existence in $H$ of a finite computation history with bounded checks on its time domain, entries and transitions. All hereditarily finite sets belong to $H$ in the auxiliary theory by adjunction. Use a conditional assertion for every input in $H$ satisfying the bounded test for the specified numeral, obtained by iterating the ordinal successor definition from zero. Taking $d$ also above the input gives a real halt.

**Uniformity.** For fixed $d$, expand the true-color definitions to depth $d$ in the proof on page 4. PA can generate these proofs by syntactic recursion, as detailed on page 8. Reflection supplies graphs. The reverse argument uses induction on finite codes, giving reflection from graphs.

# 8. Checks and limits

## No need to search for functions

For a candidate column $b$ delete the right vertices outside $C(b)$, keeping the original list of required left vertices $D\cap\mathrm{dom}(R)$. The image test for this $b$ is equivalent to two ordinary graph checks.

1. Every required left vertex still has a neighbor.
2. There is a matching covering the right vertices $C(b)\cap W$.

Indeed a successful selection gives the matching by choosing a single incoming edge at each required right vertex. No two chosen edges can have the same source. Conversely keep the matching and pick any surviving neighbor at each still-uncovered required left vertex. Reuse of right vertices is allowed in this second step. This gets rid of the temporary function search, although enumerating color masks remains expensive.

## Why the proof generator is uniform

For tuple length $m$ let $P_{m,0}$ be the finite palette of atomic diagrams. Use $P_{m,k+1}=P_{m,0}\times\mathcal P(P_{m+1,k})$. Unrealized colors cost nothing except space. Define a formula $T_0(s,c)$ for the atomic diagram of a finite sequence $s$ of sets. Build $T_{k+1}$ syntactically by requiring the diagram and requiring for each palette entry $q$ that its recorded bit equal the truth of

$$
\exists x\ T_k(s^\frown x,q).
$$

Inductively generate proofs that exactly one color is assigned at each depth. A finite case split over the depth $k\le d$ packages these formulas into a predicate for this numeral $d$. The fixed finite construction on page 4 uses only the recursion clauses, uniqueness, and ordinary set schemes with this predicate expanded. PA can verify the case splits, substitutions and scheme instances on codes. No single definition of truth for all depths is assumed.

## Scope

The same proof gives eventual domination by minimum vertex count. For a fixed proof of totality, use the variable-input version of the bounded history check on all initial ordinals through $d$. A successful output ordinal has as many distinct children as its value. Consequently for each such program $f$ and all sufficiently large $d$, every passing graph has more than $f(d)$ vertices. The color operation retains the strength of finite-depth first-order reasoning.

## Background

1. [Hintikka formulas and the Ehrenfeucht–Fraïssé theorem](https://cslib.io/CslibFrontier/Logics/FirstOrder/EhrenfeuchtFraisse/Hintikka.html), on finite-rank types for fixed domains.
2. [Jech, *Set Theory*, chapter 10](https://fa.ewi.tudelft.nl/~hart/37/onderwijs/set_theory/Jech/10-measurable_cardinals.pdf), on countably complete ultrafilters.

The moving-stage graph test and its proposed calibration are the argument of this draft. The references cover the background results only.
