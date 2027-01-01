> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/finite-ultrafilter-tests.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# How late may a test arrive?

*Finite incidence graphs, ultrafilters and arithmetic reflection*  
Research note · December 23, 2026 · Draft construction, not independently checked

## 1. A one-round difference

Imagine a matrix whose columns are points and whose rows ask yes/no questions about them. Someone has written down a proposed extra column. We ask for a fresh ordinary point that agrees with it on the questions we can see. Then we allow more questions to appear.

If the point only has to agree through the round in which it arrives, a free ultrafilter on a countable set suffices. If the agreement must survive **one further round**, the same finite problem can capture the arithmetic soundness of ZFC with a measurable cardinal.

Here is a precise version. Let $T_r$ be ZFC plus the existence of at least $r$ distinct measurable cardinals, with $T_0=\mathrm{ZFC}$. Let $F_e(r,d)$ say a finite graph of depth $d$ passes the rules on pages 3–4, with $r$ layers and delay $e\in\{0,1\}$. Define $P_e(r)$ by $\forall d\ge 3\, F_e(r,d)$. Each $F$ is an existential search with a decidable check on a proposed finite object.

**Claim.** For each fixed positive integer $r$, the following equivalences hold in the standard natural numbers.

$$
\begin{aligned}
P_0(r)&\iff \mathrm{RFN}_{\Sigma^0_1}(T_0),\\
P_1(r)&\iff \mathrm{RFN}_{\Sigma^0_1}(T_r).
\end{aligned}
$$

Reflection here means that every arithmetic existential claim with a bounded check proved in the indicated theory has a real witness. Equivalently, each machine the theory proves halts on a specified input actually halts.

Let $g_e(r,d)$ be the minimum number of vertices in a successful graph. Whenever the corresponding principle holds, $g_e(r,d)$ eventually strictly exceeds every function provably total in the indicated theory, as a function of $d$ for fixed $r,e$.

**What is intrinsic?** The delay rule is a finite version of countable completeness. The surrounding graph rules deliberately implement set formation and finite witness extraction. The construction gives a comparison between two explicit finite problems sharing that background. It leaves open how far the background can be eliminated. The argument below is on paper. Pages 9–10 give a syntactic argument over PA. It has not been formally verified. No claim of priority is intended.

# 2. Why the infinite version works

Write $X$ for a set of points and $u$ for a set of subsets of $X$. Think of $A\in u$ as the proposed answer to the question indexed by $A\subseteq X$. Let $J$ be infinite. Say that for each family $(A_h)_{h\in J}$ of subsets and each forbidden point $a$, one can find $p\in X$ with

$$
p\ne a,\qquad \forall h\in J\quad
(p\in A_h\ \longleftrightarrow\ A_h\in u).
$$

**Lemma.** This is equivalent to $u$ being a free ultrafilter closed under intersections of at most $|J|$ sets.

For the forward implication, repeat or pad questions as necessary. Testing the empty set and the whole set forces the two corresponding answers. Testing a set and its complement forces opposite answers. Testing two sets together with their intersection gives the Boolean AND rule. Forbidding $a$ while testing $\{a\}$ makes every singleton small. Finally test all members of a family of large sets together with their intersection. The extra question fits since $J$ is infinite. The intersection has to be large.

Conversely, for every question take the side selected by the ultrafilter. Intersect those sides and remove the forbidden point. The result is still large. The argument also works for finitely many forbidden points and finitely many $J$-indexed families at once.

## Where the measurable cardinal comes from

Let $\kappa$ be the least size of a partition of $X$ into small sets. The singleton partition works, and $\kappa>|J|$. The ultrafilter is closed under intersections of fewer than $\kappa$ large sets. Otherwise partition $X$ by the first failed membership test, with one extra small piece for the intersection. Finite failures are already impossible.

Push the ultrafilter forward along a partition map $X\to\kappa$ witnessing this minimum. The result is a nonprincipal $\kappa$-complete ultrafilter on $\kappa$. Thus $\kappa$ is measurable and $|J|<\kappa\le |X|$. This is the usual least-partition argument [1].

Start with a countably infinite $I_0$ and take $(J,X)=(I_{l-1},I_l)$ for $1\le l\le r$. The extracted measurables are strictly increasing. Conversely, from any increasing list of $r$ measurable cardinals, choose sets of those sizes and transport their measures to them.

**The obstruction in one example.** On $X=\mathbb N$ a free ultrafilter answers no to every singleton question. Any finite set of those answers can be copied by a fresh point $p$. Once $p$ is known, the question $\{p\}$ refutes the copy. The finite construction has to let a point expose its own counterexample.

# 3. The common finite graph

Fix $r\ge1$ and $d\ge3$. All data below are finite. Use nested vertex sets $V_0\subseteq\cdots\subseteq V_d=V$ and a directed acyclic graph $E$ on $V$. Write $C(a)=\{x:xEa\}$. Also use nested pools $\mathcal R_0\subseteq\cdots\subseteq\mathcal R_d$ of named Boolean tables of positive arity on $V$. Distinct names may carry identical arrays.

At stage $i<d$, **old** means in $V_i$ or $\mathcal R_i$, and **next** means in $V_{i+1}$ or $\mathcal R_{i+1}$. Outputs are chosen once when their inputs first coexist. All equalities of columns and pointwise table rules apply on the final $V$. A later witness obligation applies at every specified stage $j<d$ including the first eligible one.

## Graph rules

1. **Small columns.** $V_0$ includes $0,H$, with $C(0)=\varnothing$ and $0EH$. Every two distinct old vertices have a next vertex in the symmetric difference of their columns. Each nonempty old column has a next member whose column is disjoint from it.
2. **Adjunction.** For old $a,b$ a next vertex has column $C(a)\cup\{b\}$. If $a,b\in C(H)$ this vertex belongs to $C(H)$ too. The column $C(H)$ is transitive, and its members have distinct columns. For old $a\in C(H)$, all of $C(a)$ is present by the next stage. In $V_0$ include vertices $0,\ldots,d$ in $C(H)$ with $C(k)=\{0,\ldots,k-1\}$.
3. **Bounds.** For old $a$ choose a next $b$ containing every grandchild of $a$, so $zEyEa$ implies $zEb$. For $j\ge i$ and $x\in V_j$ outside $C(b)$, some $y\in V_{j+1}$ satisfies $yEx$ and $y\not E a$. Thus a future claim that a column lies outside the bound must be backed by a difference.

## Table rules

4. **Calculus.** Equality and $E$ start in $\mathcal R_0$. From old tables require next tables for complement, intersection at equal arity, and substitution of variables or old vertices into the argument slots. Variables may repeat or go unused. Output arity is between one and the input arity plus one.
5. **Projection.** From an old table $R(\bar x,y)$ of arity at least two obtain a next table $B(\bar x)$. Globally, $R(\bar x,y)$ implies $B(\bar x)$. For $\bar x\in V_j^{\,\mathrm{arity}(B)}$, $j\ge i$, a positive $B(\bar x)$ requires a witness $y\in V_{j+1}$ with $R(\bar x,y)$.

# 4. Sampling the rows

Two more rules finish the common graph. A table is identified with its positive entries in set expressions.

6. **Restriction.** For old $a$ and unary $R$, a next vertex has column $C(a)\cap R$.
7. **Selection.** For old $a$ and binary $R$ choose a next vertex $b$ and next binary table $S$. Globally $S$ is a partial function contained in $R\cap(C(a)\times C(b))$. For $j\ge i$ and $x\in C(a)\cap V_j$, if $R(x,y)$ holds for any $y\in V$, some $z\in V_{j+1}$ satisfies $S(x,z)$.

## The extra column and the samples

Put $I_0=H$. Include in $V_0$ vertices $I_l,u_l$ for $1\le l\le r$. Write $X_l=C(I_l)$ and require $X_0,\ldots,X_r$ pairwise disjoint. In expressions such as $h\in X_l$, $X_l$ is an actual set of vertices.

**Record the answers.** For each layer $l$ and old binary table $R\in\mathcal R_i$, choose a next vertex $q_{l,R}$. Its column is contained in $X_{l-1}$. For every $j\ge i$ and $h\in X_{l-1}\cap V_j$ there must be a $b\in V_{j+1}$ with

$$
C(b)=\{x\in X_l:R(h,x)\},\qquad
hE q_{l,R}\ \longleftrightarrow\ bE u_l.
$$

Thus the answers are fixed before some of the question indices arrive. The same $u_l$ is used across **all** tables in this layer. Nothing requires it to satisfy any filter laws.

**Copy the answers.** For each $0\le i\le d-3$ and layer $l$, choose a sample $p_{l,i}\in X_l\cap(V_{i+1}\setminus V_i)$. Require

$$
R(h,p_{l,i})\ \longleftrightarrow\ h E q_{l,R}
\quad\text{for every }R\in\mathcal R_i\text{ of arity two and }
h\in X_{l-1}\cap V_{i+1+e}.
$$

That is the only occurrence of $e$. The table itself must already exist before the sample. New row indices in that table may depend on the sample. Allowing arbitrary new tables would let the singleton of the sample defeat even a genuine large-cardinal construction.

The graph conditions refer only to finite arrays, incidence, nested subsets and indices. There is no axiom enumeration or proof checker in the test. A graph can be encoded by finite lists, so existence for each depth is a $\Sigma^0_1$ statement.

# 5. Building each fixed depth

Work first in $T_r$ for the delayed rule. Interpret vertices as actual sets, $E$ as membership and $H$ as the hereditarily finite sets. Choose the $I_l$ disjoint from one another and from $H$, of increasing measurable sizes. Let $u_l$ be their transported measures. The $q_{l,R}$ are the actual sets of indices whose rows belong to $u_l$.

At each round do the following finitely many operations.

* Carry out the graph and table rules on the old data. For the bound on $a$ use $\bigcup a\cup\mathcal P(a)$. For selection take an actual choice of one witness per input in the set $a$ that has a witness. Collection and Choice suffice. Remember this choice.
* Supply all witnesses due this round, including witnesses due for earlier outputs on newly available arguments. On the hereditarily finite part add all children of old elements. This is a finite operation even if it adds extremely many points.
* For every layer choose a fresh sample answering **all** the rows of each old binary table, using the infinite lemma. Finitely many old tables and all their row indices together give at most $|I_{l-1}|$ tests. The sample works for every later index, hence for the requested extra round.

The tables used here are restrictions of definable relations with set parameters. For each fixed depth one can unroll all table constructions into finitely many ordinary formulas. Selection tables have set graphs. Thus there is no need for a truth predicate for the universe or a global choice class. Finally restrict the graph and all tables to the selected vertices. Positive projection entries on very late inputs may have no visible witness, exactly as allowed by the boundary rule.

## Why zero delay needs only ZFC

Use pairwise disjoint countably infinite $I_l$ disjoint from $H$, each with a free ultrafilter. Do the ordinary closure work first. Then insert the samples **in increasing layer order**. When picking $p_{l,i}$, all indices in $X_{l-1}$ that will be in $V_{i+1}$ are now known. Later insertions are in disjoint layers. There are finitely many relevant rows, so the finite intersection property suffices. Obligations with inputs first present at $i+1$ are due at $i+2$ or later.

In both cases we have a proof in the indicated theory for each fixed $d$. The proof may be much larger than $d$. Since the existence claim is $\Sigma^0_1$, arithmetic reflection gives an actual finite graph for every $d$. The quantifier over depths here is external to the individual set-theory proofs.

# 6. Recovering the infinite structure

Here is a semantic proof of the reverse direction. Take graphs of unbounded depths tending to infinity and form a nonprincipal ultraproduct over their indices. In the product retain exactly the vertices and table names present by some **fixed standard stage**. Take each positive arity as a separate sort. Write $M$ for the resulting structure. This step is external ordinary mathematics.

All fixed finite delays disappear in this union. For instance, if a projection says yes on a retained tuple, an actual witness occurs one round after the tuple and the original table coexist. Conversely every represented positive instance forces the projection to say yes. Boolean operations and argument substitution are exact. Induction on ordinary formulas now gives a table for every definable relation with vertex parameters, using dummy variables when needed. In particular one may encode a set of ordered pairs by its incidence table.

## The vertices satisfy ZFC

* The separation witnesses for unequal columns give Extensionality. Disjoint members give Foundation. The empty column and adjunction give Pairing. The inductive closure of $H$ gives Infinity, since adjunction of a vertex to itself gives its successor.
* Restriction gives Separation. The bound for $a$ contains its union and all its subsets. Indeed if a retained $x$ lies outside the bound there is a retained member of $x$ outside $a$. Separate out the desired union and power set.
* For a definable functional relation total on $a$, selection provides a bound on its range. Separate out that range to obtain Replacement. For Choice take the relation $y\in x$ on a set of nonempty sets. The selecting table is single-valued with bounded range. Restrict its induced predicate on ordered pairs to the relevant Cartesian product to obtain an actual choice function as a set.

In this model $H$ contains all internally finite ordinals by induction. We do not need it to equal the model's hereditarily finite sets. Neither external well-foundedness nor standard arithmetic of the model has been assumed.

## One response round suffices

Fix a retained binary $R$ and layer $l$. The recorded vertex $q=q_{l,R}$ is retained. Before taking a sample, build the following table using a fixed number of the elementary operations, and also build its projection on $p$.

$$
D(p,h)=(h E I_{l-1})\ \land\
\bigl(R(h,p)\ \mathbin{\mathrm{XOR}}\ (h E q)\bigr).
$$

Choose a fixed stage $i$ after these tables and any forbidden point $a$ are present. Use $p=p_{l,i}$. Any disagreement at a retained index would make the projection positive. Since $p$ is present at $i+1$, projection must exhibit a disagreement by $i+2$. The delay-one rule forbids precisely this. Also $p\ne a$. This is where the two finite problems diverge.

# 7. From the model back to finite witnesses

For every internally given family of subsets of $I_l$ indexed by $I_{l-1}$, its incidence predicate has a retained binary table. The recording rule gives the actual row subset as an internal vertex by Extensionality. Hence the preceding argument realizes the infinite lemma inside $M$, using $u_l\cap\mathcal P(I_l)$ as the filter. The model satisfies $T_r$ for delay one and at least ZFC for delay zero.

This by itself would only address consistency. The next step obtains arithmetic correctness.

## Reading a computation

Use a fixed deterministic counter machine. A successful finite run has a certificate whose verification uses only bounded **set** quantifiers, of the form $\exists x\in y$ or $\forall x\in y$. One can use a finite ordinal of times, a graph of configurations and finite ordinals for the counter values. Include any needed intermediate tuples in the certificate. Ordered pairs, zero, successor and a machine step all have bounded checks. A finite ordinal is recognized by being an ordinal with no nonzero limit ordinal at or below it.

For a fixed halting claim proved in the indicated theory, $M$ therefore has witnesses in $H$ to a bounded verification formula. ZFC proves all the needed hereditarily finite objects belong to $H$ using transitivity, the empty set and adjunction.

The witnesses enter by a fixed stage $s$. Every member of each such witness enters by $s+1$, every member of those members by $s+2$, and so on. For a bounded verification of nesting depth $m$, only $m$ further stages are needed. Thus bounded truth agrees between the retained structure and the full ultraproduct on these parameters, by induction on the check. By Łoś's theorem almost all the original finite graphs verify the certificate.

In each graph $C(H)$ is a finite transitive acyclic structure with distinct child sets. Collapsing each vertex recursively to the set of the collapses of its children gives a genuine transitive family of hereditarily finite sets. The bounded check survives this collapse. A successful computation therefore exists in the ordinary natural numbers. This establishes the claimed reflection, using the usual reduction of existential arithmetic to halting.

## The growth claim

If the theory proves a program total, suppose there were arbitrarily large depths $d$ with a successful graph of size at most the actual output on $d$. Form the same ultraproduct along these depths, now retaining the input vertex named $d$ at stage zero. It passes the bounded finite-ordinal test, even though it may be externally nonstandard in $M$.

Totality supplies a successful run in $H$ on this input. Reading it back gives a run on the actual $d$ in almost all chosen graphs. Its output ordinal $y$ has $y$ distinct children, so $y<|V|$. Determinism contradicts the chosen sizes. Reflection already established actual totality. This proves eventual strict domination, with no uniform threshold over programs.

# 8. What this buys, and what remains

**A scheme variant.** At depth $d$ ask for $d$ layers with delay one. The same reasoning gives reflection for ZFC with a separate axiom for each finite number of measurables. Each fixed existence proof needs only finitely many. Conversely the retained structure has every standard finite prefix. The input argument gives the corresponding domination result.

**A check on the timing.** Even with an early sample, a later arbitrary table could ask the single question “are you this sample?” That would destroy the forward construction. Here the disagreeing index may be new, but the binary table must be old. If a table enumerates the singletons of the whole point set, the projection finds the sample's own index in one step. The higher layers defeat precisely that kind of enumeration by smaller layers.

**A growth comparison.** ZFC with one measurable proves the arithmetic soundness of ZFC by looking at the rank up to that measurable. It can therefore prove the zero-delay search total, using the fixed-depth construction. More generally, a further measurable provides such a rank containing all the previously required measures. To compute the minimum size by search, see the paragraph below.

**Bounding names.** The raw definition permits redundant table names. For a fixed vertex count $N$, keep just the initial two names, then one output per compulsory operation on names retained through each round, including selection. Retain the vertices and recorded data for these names. Arity is at most $2+d$, and at each round the prior count and $N$ give a computable bound on the number of operations. Dropping other tables only removes tests. Thus one can decide success at a fixed size by a bounded search. In particular $g_1(1,d)$ eventually dominates $g_0(1,d)$ assuming the stronger reflection.

**What would make this more like Laver tables?** The rules require rich auxiliary tables and several operations that directly implement set formation. A concrete next target is to derive these from a smaller algebra. Projection with a one-step witness is particularly important. Without it, a sample may disagree at a row index that can be postponed indefinitely. Without a shared internal $u_l$, individual column answers need not define a measure belonging to the interpreted universe.

The most informative comparison is between the two delays on the *same* graph background. The common closure rules already have ZFC-level content. The additional round accounts for the increase to measurable-cardinal reflection.

## Sources and scope

1. [Open filters and measurable cardinals, Theorem 1.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC12827357/) records the classical equivalence between a free countably complete ultrafilter on some set and a measurable cardinal. The least-partition proof on page 2 also handles larger index sets.
2. Boyang Hu, [Classical Laver tables and the Wholeness Axiom](https://hexagonmath.org/2612.03816v1), December 18, 2026, especially Theorem 5.1 and §§8–12. The finite-witness objective and the use of an interpretation to read witnesses back are the inspiration here.
3. Joseph Emerson Quinsey, [Some Problems in Logic: Applications of Kripke's Notion of Fulfilment](https://arxiv.org/abs/1904.10540), 1980 thesis, 2019 transcription, chapters I–II. Background on finite staged approximations and reflection.

The graph rules and delay comparison are proposed here.

# 9. Removing the ultraproduct

This appendix gives a syntactic argument for the stronger claim that PA proves both equivalences for fixed $r$. It specifies the reductions rather than a formal verification of their coding. The key point is that a finite proof needs only a computably bounded number of rounds, even for a variable machine input.

## A universal auxiliary theory

Use vertices and a sort of names for each positive table arity, with evaluation predicates. Treat the graph rules without stages as first-order axioms, adding functions to choose outputs. Use only the following universal clauses, with the ordinary column notation expanded. No axiom that the graph is externally well-founded is needed.

* Take $0,H$, empty and adjunction, transitivity of $H$, a differentiating child for unequal vertices, and a function $m(a)$ such that any $xEa$ implies $m(a)Ea$ and the columns of $m(a),a$ are disjoint. Take a bound $b(a)$ as in rule 3 and a witness function of $(a,x)$ for the difference if $x$ lies outside that bound.
* Use functions for the operations of rules 4–6. Projection includes a witness function of $(R,\bar x)$ conditional on the projected bit. For rule 7 use functions for the bound, selecting table and selected value $z(a,R,x)$. Require the latter selection when $xEa$ and $R(x,y)$, universally in $y$. Include the global restrictions and functionality from rule 7. For dummy tables lift equality, identifying its arguments for arity one.
* For delay one only, include the layer constants, the recorded vertex $q(l,R)$, the row vertex $b(l,R,h)$ for eligible indices and the recording identities. Take one sample function $p(l,R,a)$ for each layer, required to give a point different from $a$ satisfying the copy identity at **all** indices in $I_{l-1}$. Here $l$ denotes the choice of symbol. For delay zero drop the layer apparatus from the auxiliary theory.

The ZFC derivations on page 6 work syntactically. For each instance of Separation or Replacement build a table term by induction on the formula, reordering variables before projecting. The argument on page 7 for the infinite lemma uses the single incidence table of a set-coded family. All its assertions about the resulting filter are first-order assertions about sets. This gives an effective translation of proofs in the target theory into proofs in the auxiliary theory. No quantification over the collection of all formulas inside set theory is used.

## Realizing terms

Interpret a function by a fixed choice on each input tuple, using first availability and a fixed ordering of ties. Conditional witnesses can use a default when their condition fails. Use the whole graph to decide whether a trigger ever holds. In particular, if $R(x,y)$ holds for even a late $y$, rule 7 already supplies an early selected value. These choices give a one-round bound per operation, except for samples and the initial construction of dummy tables.

# 10. A bound independent of the numerical input

For a sample term, wait until $R$, $a$, its record and the projected disagreement test on page 6 are present. Choose the graph sample at the first such round, provided the three-round margin remains. Building the test costs a fixed number of table operations. A disagreement **anywhere in the final graph** implies a positive projection and hence an index by the next round after the sample. Consequently the universal sample clause holds on every index, regardless of the depths of other terms.

For each fixed finite family of ground terms we can therefore compute a sufficient depth by summing operation costs along branches, taking maxima at joins, allowing for the dummy arities and adding three. Input numerals already on the starting list cost zero. Equal evaluated arguments receive the same choices. All corresponding ground instances of the universal clauses, including equality congruence, hold.

## Denying the witness

Suppose the target theory proves totality. Add a vertex constant $c$ in $H$ satisfying the bounded finite-ordinal test, and deny that any output and run in $H$ verify success at $c$. The resulting theory is contradictory. Use the fixed machine's bounded verification formula from page 7. For a fixed halting assertion one can instead hardwire the input.

Skolemize the input test and the denial. The extra functions admit the same early interpretation whenever the graph contains no valid certificate. In negation normal form start the denial with universal choices of putative certificates in $H$. On eligible arguments the remaining quantifiers range only over children of previously supplied $H$ objects. For a true existential choose the first child making the remaining bounded formula true in the full finite graph. That child is available one stage after its parent. Pass prior existential choices as additional function arguments, or allow the whole quantifier depth as the cost. On a vacuous branch use $0$. The same strategy applies to the positive input test. Equivalently, follow a winning strategy in the finite bounded evaluation game, using defaults off its branches.

Herbrand's theorem now gives a finite propositionally inconsistent set of ground instances [3,4]. At every sufficiently large depth interpret $c$ as any starting numeral. The preceding choices would satisfy these instances if no certificate existed. Hence a real certificate exists by the finite collapse. The depth depends on the proof, independently of the input up to $d$.

## Uniformity

The syntactic operations are effective by recursion on codes. For the forward direction, enumerate formula templates at each round by adjoining the finitely many table operations to earlier templates. Starting with equality and incidence, arity increases by at most one per round. Selection tables add only a set parameter. Use one fixed derivation pattern for finite choice and witness collection per template. This generates a target-theory proof of each numerical graph instance. For the reverse direction use formalized first-order Herbrand extraction and finite evaluations. PA can check these recursions by induction. This is the proposed PA argument, with the coding details left unaudited.

[4] [The Epsilon Calculus, §4, Herbrand's theorem](https://plato.stanford.edu/entries/epsilon-calculus/). For an arithmetized treatment see also Quinsey [3], chapter II.
