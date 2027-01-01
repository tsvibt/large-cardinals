> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/reading/mitchell-order-research.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 12 links remapped. Not peer reviewed.

# First matches and finite Mitchell order

**Research checkpoint · 24 December 2026**  
*Can a simple operation on finite objects capture the arithmetic strength of iterated measurability?*

The best candidate so far is an ordered graph with a partial operation. Give it a pattern of bits and a few positions to inspect. It returns the **first column matching the pattern there**. Now use the operation itself to generate more positions. Does the same answer still win? Can the row that made this happen serve as the next bound, repeatedly?

Here is the proposed result, with the important qualifications up front. Let $\mathsf{FM}$ be existence of a passing graph at every finite height, defined in §2. Let

$$
T_{\mathrm{fin}}=\mathsf{ZFC}+
 \{\,\exists\kappa\ (o(\kappa)\ge r)\mid r=1,2,\ldots\,\}.
$$

The working conjecture, for which we have a proof draft, is

$$
\boxed{\quad\mathsf{PA}\ \vdash\quad
\mathsf{FM}\ \longleftrightarrow\quad
\mathrm{RFN}^{\mathrm{arith}}_{\Sigma^0_1}(T_{\mathrm{fin}}).\quad}
$$

Here reflection says uniformly that every $T_{\mathrm{fin}}$ proof of a particular machine halting on a particular input has a genuine finite halting computation. Equivalently, proved existential arithmetic sentences with bounded matrix have witnesses.

| Part of the investigation | Current status |
|---|---|
| The normal-measure operation underlying copying | Direct equivalences in §3, using standard facts on measures |
| Building finite graphs from large cardinals | Direct construction in §4. This direction can stand alone |
| Recovering ZFC and each finite Mitchell level | Interpretation sketched in §5, with a longer proof in the linked draft |
| Uniform reflection over PA | Proposed proof in §6. The main outstanding verification |
| A smaller rule set and a 146-vertex example | New in this note, §7. Checked at height one with two implementations |
| Dropping mandatory existence of products | Fails as a route to the target. An all-heights counterconstruction is sketched in §8 |
| Priority and naturalness | Substantial precedents. No exact match found in the literature surveyed. No priority claim |

For a quick read, see §§1–3, the example in §7 and the agenda in §10. The intervening sections explain exactly what a proof audit would need to check.

## 1. What we are trying to extract

In a classical Laver table on residues modulo $2^s$, the rules $a*1=a+1$ and $a*(b*c)=(a*b)*(a*c)$ determine the table. Each individual table is easy to construct in principle. The striking assertion is that the periods of the first rows are unbounded. In the embedding interpretation, cutting off at successively larger critical points reveals more of the action of the original embedding. In the converse direction, [Hu, Theorem A](https://hexagonmath.org/pdf/2612.03816v1) gives an arithmetic reflection calibration for the Wholeness Axiom $\mathrm{WA}_0$ and for a scheme of finite huge cardinals.

We want a different example, at a substantially lower large-cardinal level. Our criterion is that the finite operation preserve an ability characteristic of the infinite object. An encoding that simply asks whether a finite list of axioms has a proof of contradiction would miss the point.

**The ability in this case is to choose a point that anticipates questions indexed by earlier points, including questions whose index depends on the chosen point itself.** Suppose $f(t)<t$. Before choosing $p$, lay out a question for every possible $x$ about the fibre $f^{-1}(x)$. After the choice, $x=f(p)$ is an allowed question because $x<p$. Its answer can force an entire fibre to be large. If $p$ must also have this ability, we begin to see Mitchell order.

### Where this sits relative to a measurable cardinal

A normal measure on an uncountable cardinal $\kappa$ is a nonprincipal $\kappa$-complete ultrafilter closed under diagonal intersections. Call its members large. Write $W\triangleleft U$ when $W$ and $U$ are normal measures on $\kappa$ and $W$ belongs to the transitive ultrapower by $U$. The rank of $U$ in this order is $o(U)$, and $o(\kappa)=\sup_U(o(U)+1)$.

Put $M_0(\xi)$ always true. Define $M_{r+1}(\kappa)$ to say that some normal measure on $\kappa$ regards $\{\xi<\kappa:M_r(\xi)\}$ as large. For finite $r$ the equivalence $M_r(\kappa)\iff o(\kappa)\ge r$ follows by the standard ultrapower calculation $o(U)=[\xi\mapsto o(\xi)]_U$. See [Williams, §6, Lemma 71](https://juliakw.net/teaching/2019/math655/part1.1.pdf).

- $M_1$ is measurability.
- $M_2$ says some normal measure concentrates on measurables. In particular $V_\kappa$ then models ZFC with a proper class of measurable cardinals.
- $M_3$ requires concentration on points satisfying $M_2$, and so on.

There are three distinct formulations to keep straight. Our theory has a **separate axiom for each numeral** $r$. A single internal sentence $\forall r\in\omega\,\exists\kappa\,M_r(\kappa)$ allows quantification over all finite levels inside the model. A single cardinal with $o(\lambda)\ge\omega$ witnesses them all at once. The latter suffices for our upper bound and gives a transitive model of $T_{\mathrm{fin}}$ below $\lambda$. The reflection conjecture concerns the first formulation.

## 2. The complete finite problem

Fix $n\ge1$. Choose a finite linearly ordered simple graph with vertex set $V$, least point $0$, a point $h>0$, and nested sets

$$
\{0,h\}\subseteq X_0\subseteq X_1\subseteq\cdots\subseteq X_n\subseteq V .
$$

Each $X_i\cap[0,h)$ must be an initial segment of $[0,h)$, strictly longer than its predecessor when $i>0$. Direct edges upward, writing $xEy$ for an edge with $x<y$. Set

$$
C(y)=\{x:xEy\},\qquad W_a=\{z:C(z)\subseteq[0,a)\},\qquad S_{<t}=S\cap[0,t).
$$

**Lookups.** For $x,y$ take the first two points, when present, in each list below, using the order on the whole graph.

$$
\{w:xEw\land wEy\},\qquad C(x)\triangle C(y),\qquad C(y)\cap[x,\infty).
\tag{L}
$$

Let $L(S)$ add all actual lookup answers on $S^2$ to $S$. Put $Y=L(X_n)$ and $Z=L(Y)$. Require pairwise distinct columns for vertices in $Y$.

A **reading** on $S$ is the variable $z$, a constant from $S$, or one lookup entry whose two arguments are independently $z$ or constants from $S$. No nesting. A missing entry reads $\bot$. Extend $E$ to $\widehat E$ by adding just the loop $\bot\widehat E\bot$.

**First match.** For readings $f,g$, a bound $a$, and observations $H\subseteq Z$, put

$$
[f,g]_a^H=\min\big\{v\in Y:
 C(v)\cap H=\{z\in H\cap W_a:f(z)\,\widehat E\,g(z)\}\big\}.
\tag{1}
$$

If there is no such vertex the match fails. Write $P(S)$ for the set of all full matches $[f,g]_a^Z$ on readings from $S$ and bounds $a\in S$. Require every one to exist whenever $P(S)$ is required. In $[p,z]$ the readings are the constant $p$ and the identity.

**Two rules.**

1. For each $i<n$, $P(X_i)$ exists and $P(X_i)\subseteq X_{i+1}$.
2. Set $R_n=\{b\in X_n:b>h\}$. In reverse order, let $R_i$ consist of those $b\in X_i\cap R_{i+1}$ for which some $p\in R_{i+1}$ satisfies

$$
\begin{gathered}
 \max P((X_i)_{<b})<p<b,\\
 0<[p,z]_b^{\{b\}}
   =[p,z]_b^{P(X_i\cup (X_{n-1})_{<p})}\in X_{i+1}.
\end{gathered}
\tag{2}
$$

Pass if $R_0\ne\varnothing$. The statement $\mathsf{FM}$ says **for every $n\ge1$ some graph with these data passes**. The test is primitive recursive, giving a $\Pi^0_2$ sentence. The $R_i$ are computed. There is no additional input of measures or selected rows.

### How to read the test

At the singleton observation $b$, the bit requested is $pEb$. A zero gives match $0$. A one forces

$$
u(b)=\min\{v\in Y:bEv\}.
$$

This answer depends only on $b$ in the given graph. If $b$ stays among the observations, the first match stays put precisely when this particular column still works. On every tested $z\in W_b$ this means

$$
\boxed{pEz\ \longleftrightarrow\ zEu(b).}
\tag{3}
$$

Two elementary facts account for much of the design.

- **The operation generates its own lookup answers.** If $S\subseteq X_n$ is nonempty and $P(S)$ exists, then $L(S)\subseteq P(S)$. Indeed a point $t\in L(S)$ is a constant or a lookup on constants, and $t\le\max S$. The reading $zEt$ with bound $\max S$ reproduces $C(t)$ on $Z$. Two different candidates in $Y$ differ already on $Z$ by the first symmetric difference. This also proves that $b$ stays among the observations in (2).
- **One column controls a whole region.** Use a permanently missing reading on both sides, such as the first intermediate from $z$ to $z$. Its match $w(d)=[\bot,\bot]_d^Z$ has column $W_d$ on $Z$. For every old $d<b$, the threshold puts $w(d)<p$. Thus $W_d\cap Z\subseteq[0,p)$. In particular $p$ exceeds every old point below $b$.

The subscript $n-1$ in (2) matters. A point $x<p$ may arrive many stages after $p$ was selected. Its lookup with an old parameter must nevertheless have the right answer. This is a constraint on a whole finite configuration chosen at once.

## 3. The infinite operation, in two forms

### A single evaluation across all matrices

Fix an uncountable cardinal $\kappa$ and $D\subseteq\kappa$. Ask for one map $u:\mathcal P(\kappa)\to\{0,1\}$ such that for **every** sequence $(A_i)_{i<\kappa}$ there are arbitrarily large $p\in D$ with

$$
\forall i<p\qquad \mathbf 1_{A_i}(p)=u(A_i).
\tag{4}
$$

This is equivalent to the existence of a normal measure containing $D$. To go from a measure to (4), take the large side of each column, then intersect diagonally, meaning that $p$ must belong to every chosen side of index below $p$. Intersect also with $D$.

Conversely, put $U=\{A:u(A)=1\}$. Starting a matrix with any finite list makes its evaluations agree simultaneously with evaluation at a point. This forces the Boolean laws for an ultrafilter. Arbitrarily late points exclude bounded sets, and testing $D$ gives $D\in U$. For $A_i\in U$ write $B=\triangle_i A_i$. If $B\notin U$, use $A_i\cap B^{\mathrm{c}}$ in every column. Any positive agreeing row would lie both inside and outside $B$. Thus $U$ is normal. Diagonal closure and tails give $\kappa$-completeness by padding shorter lists.

This is closely related to classical **flipping**. An important distinction is between choosing bits afresh for a matrix and committing to the very same $u(A)$ across all appearances of $A$. The graph forces a local counterpart by its least positive match.

### A partition formulation

For a uniform ultrafilter $U$ on $\kappa$, normality is equivalent to the following rule.

> For every partition of $\kappa$, either a cell is large or the set of first elements of the cells is large.

For the forward direction, if the nonfirst elements form a large set, map each to the first element of its cell. Normality makes this regressive map constant on a large set. Conversely, suppose $f(t)<t$ on a large set $A$ with all fibres small. Color the ordinals in order, giving points outside $A$ color zero and each $t\in A$ the opposite color from $f(t)$. Intersect $A$ with the large color class to get $D$ disjoint from $f[D]$. The sets

$$
\{x\}\cup\{t\in D:f(t)=x\},\qquad x\in f[D],
$$

are disjoint. Add singleton cells elsewhere. Every cell is small and the set of first elements misses $D$, a contradiction.

Write $C_x$ for the cell of $x$. Equivalently, for each partition and each $A\in U$ some $p\in A$ satisfies

$$
\forall x<p\qquad p\in C_x\ \longleftrightarrow\ C_x\in U .
\tag{5}
$$

If a cell is large, any point of it in $A$ works. When every cell is small, exactly the cell minima work. A set meeting every large $A$ is itself large. This is the cleanest explanation for why the earlier **unique path** version worked at the level of the measure argument. The sole intermediate from $x$ to a partition reads $C_x$.

## 4. From a measure to a finite graph

Assume $M_n(\lambda)$. Use membership on the set $V_{\lambda+\omega}$ with a well-order sorted first by rank. At every nonzero limit rank $\xi$ put $V_\xi$ first. At every measurable $\kappa\le\lambda$, choose a normal measure $U_\kappa$ witnessing the highest level at most $n$ available there. Put

$$
u_\kappa=\{z\subseteq V_\kappa:
       \{\xi<\kappa:V_\xi\in z\}\in U_\kappa\}
$$

first at rank $\kappa+1$. For $b=V_\kappa$ the points below $b$ are exactly its members. Also $b\in u_\kappa$, and no earlier rank can contain $b$ as an element. Hence the first outgoing neighbor of $b$ is precisely $u_\kappa$.

This choice of order does substantive work. It puts the desired measure in the winning position. Finding a canonical reason for such an order is still open here.

**Build the sample.** True full products are the actual sets defined by the right side of (1) in this universe. Their ranks are bounded by a finite increase over the bound parameter. Write $P^*$ for the operation using these sets. Start with $X_0=\{\varnothing,V_\omega,V_\lambda\}$, $h=V_\omega$, and designate $V_\lambda$. At stage $i$ add all of $P^*(X_i)$, retaining the old points. For each designated $b=V_\kappa$, choose $p=V_\xi$ below it and above the threshold, with $\xi>\omega$ limit, $M_{n-i-1}(\xi)$, and

$$
z\in u_\kappa \iff (z\subseteq V_\kappa\ \land\ V_\xi\in z)
\qquad\text{for every }z\in P^*(X_i\cup V_\xi).
\tag{6}
$$

Add $p$ and $u_\kappa$. Retain old designations and designate each new $p$. Complete and lengthen the prefix below $h$, a finite task since every finite rank is finite.

**Why (6) is possible.** For each $\eta<\kappa$ impose the required agreement on $P^*(X_i\cup V_\eta)$. Each individual answer is correct on a measure-one set of indices, and there are fewer than $\kappa$ answers by inaccessibility and finite arity. Take their intersection for each $\eta$ and then the diagonal intersection over $\eta$. At a limit $\xi$ every finite list of parameters from $V_\xi$ was present earlier. Intersect also with the required concentration set, the club of limit indices and a tail above the finite threshold. This single choice anticipates all the later small parameters.

**Why the finite restriction works.** After $X_n$ take three further rounds of true lookup closure. Keep the induced finite graph. The first two rounds supply $Y,Z$. The third preserves the readings on $Z$, including a witness whenever support $W_a$ fails. Full product columns previously inserted stay correct and distinct on $Z$. The first outgoing neighbors were retained, so (6) implies survival by backward induction.

Consequently one cardinal of Mitchell order at least $\omega$ suffices uniformly for all heights. Even one huge cardinal suffices for this upper bound by the usual closure of the huge ultrapower, as explained in [measure-copying.md](../copying/measure-copying.md), §9. Assuming Hu’s calibration and consistency of ZFC plus a huge cardinal, this separates the proposal from the Laver period assertion. If ZFC proved $\mathsf{FM}\Rightarrow\mathrm{LT}$, that huge-cardinal theory would prove its own consistency. This comparison uses only the upper construction.

## 5. From copying to the set theories

Here is the proposed reverse interpretation. This section works first in an auxiliary first-order theory. Section 6 explains how to use its proofs on finite graphs.

### 5.1 The intermediate structure

Read $E$ as membership. Use the order with $0,h$, no last point below $h$, distinct columns, the specified lookups and universal full-product equations

$$
z\in v\iff z\in W_a\ \land\ f(z)\widehat E g(z).
$$

There are only finitely many shapes. Introduce a predicate $K$ of marks above $h$, a distinguished mark $b_*$, and one fixed $u(b)$ for each mark. Given a mark $b$, any $d<b$, and four parameters $F_j$, require a marked $p$ with

$$
d<p<b,\qquad W_d\subseteq[0,p),
$$

and agreement (3) for every $x<p$ and every supported lookup answer on $(x,F_j)$. The predicate $K$ is kept **out of separation**. If one inadvertently formed the set of marks below $b_*$ and took its least element, the recursion would be contradictory.

### 5.2 Why the full products can do so much

Write $I_t=[0,t)$. Here and below a definable region that has a representing vertex is identified with its set of members.

- A permanently missing reading compared with itself gives $W_a$. The first difference between $C(z)$ and $C(t)$ is missing exactly at $z=t$. Comparing that reading with $\bot$ gives singletons.
- Let $r_s(z)$ be the first intermediate from $z$ to $\{s\}$. It is $s$ if $z\in s$, and missing otherwise. For $s\ge t$, the test $r_s(z)\widehat E r_t(z)$ says exactly $z\notin s$ and $z\notin t$. The order excludes an arrow between the actual outputs. This is Boolean NOR, giving arbitrary finite Boolean combinations within a common region.
- A path of length two detects membership in a union. We also have $I_a=\bigcup W_a$, since every $x<a$ has its singleton in $W_a$. The first difference with the empty column gives the least member of each nonempty set.

**The main encoding lemma** asserts separation for any formula of membership and order with quantifiers restricted to sets. The challenge is that a reading cannot be nested. Here is the mechanism.

Fix a low interval $I$ containing the variables and parameters. A record for a tuple carries differently tagged fields, each with exactly one low member. It has a marker for its length. A longer record contains a distinguished parent and the very same field vertices for its old slots. First and second intermediates detect existence and uniqueness of a tagged field or parent. The two first members of a field verify that its low value is unique. Every record has extensions by all low values.

To compare slots, a temporary vertex contains the record, the corresponding fields, and the one or two low members being compared. The two low positions can be tested directly for equality, order or membership. The requirement that its field vertices belong to the record ties them to the right slots. Intersecting the union of successful temporary vertices with the record set projects the result back. Existential quantification uses the same projection from children to parents. Uniqueness prevents other members of a witness from introducing false positives. See [first-matches.md](first-matches.md), §5, for the precise marker conventions.

This yields power sets by separating the subsets of $s$ inside $W_s$. Products of sets and graphs of boundedly defined functions follow. The argument has to obtain all this before it can use Replacement.

### 5.3 The step that extracts normality

For a mark $b$ put $B=I_b$ and $U=\{A\subseteq B:A\in u(b)\}$. A fixed question $A$ can be recovered as the first difference of $0$ and $\{A\}$. Reproducing answers to three fixed sets simultaneously forces the Boolean laws, including the law for intersections. Copies arbitrarily high below $b$ exclude bounded sets.

Suppose $A\in U$ and $f(t)<t$ on $A$. Form one family

$$
F=\{Z_x:x\in B\},\qquad
Z_x=\{x\}\cup\{t\in A:f(t)=x\}.
$$

There are **at most two intermediates** on paths from $x$ to $F$. One is $Z_x$, the other can only be $Z_{f(x)}$ if $x\in A$. Ask for agreement with parameters $\{A\}$ and $F$ together. The first forces $p\in A$. Now take $x=f(p)<p$. One of the two path readings returns $Z_x$. Since $p\in Z_x$, agreement puts $Z_x\in U$. Remove the small singleton. We have found a large fibre. For example, if $p$ maps to $x$ and $x$ maps to $y$, then the two possible answers at $x$ are its own tagged fibre $Z_x$ and the tagged fibre $Z_y$ that contains $x$ as an input. This is why looking at two intermediates is enough.

This recovers normality from a family prepared before $p$ is known. The earlier unique-path proof instead uses the two-color trick in §3 to make the tagged fibres disjoint.

### 5.4 The distinguished interval models ZFC

No function from a subset of $I_a$ for $a<b$ can have unbounded range in $B$. Otherwise on a tail send $t$ to the least index whose image is at least $t$. This is regressive with bounded fibres. Also $W_a$ is bounded below $b$ by the copying condition. Applying this fact a second time puts its representing vertex below $b$.

Apply both observations to $B_*=I_{b_*}$. Membership points upward, so the interval is transitive. Closure under bounded subsets gives Pairing, Union and Power Set. Relativizing a formula to the set $B_*$ makes it bounded in the ambient theory, giving internal Separation. For Collection, form the graph of the least witness for each member of a given set. Its domain lies in a shorter interval. The range bound puts the resulting set inside $B_*$. The least-member property gives Foundation and Choice. The nonempty set $I_h$ has no last point. Collapsing its well-order by set recursion gives a nonzero limit ordinal and hence Infinity. The proof here needs the set-sized collapse using Replacement, without assuming Infinity in advance.

### 5.5 How a successful row yields the next Mitchell level

For a mark $b<b_*$, $I_b$, its power set, and its induced $U$ belong to $B_*$. This only requires the restriction of $u(b)$ to that power set. On transferring to the order type of $I_b$, the preceding regressiveness argument gives a normal measure on an uncountable cardinal. In detail, a map into a smaller ordinal is regressive on a tail, giving completeness and excluding a smaller enumeration. On $\omega$ the predecessor map would violate normality.

Induct **externally on a numeral** $r$. Suppose every mark below $b_*$ gives a point satisfying $M_r$ internally. For each such $b$ form the set

$$
A_r=\{t<b: B_*\models M_r(\operatorname{otp}(I_t))\}.
$$

This is shorthand for one relativized formula, with no reference to $K$. Ask about $A_r$. The returned $p$ is itself marked and hence belongs to $A_r$ by the induction hypothesis. Agreement makes $A_r$ large. This is precisely $M_{r+1}$ at the order type of $I_b$. There is at least one mark below $b_*$ by copying once.

This explains both the reuse requirement and the separate-axiom formulation. We have a procedure for proving the interpretation of each additional axiom.

## 6. The arithmetic step still worth auditing

A compactness argument giving a model could leave it with nonstandard natural numbers. For reflection, a claimed halt must yield a finite computation in the arithmetic in which the argument is carried out.

**From reflection to graphs.** Section 4 gives one uniform ZFC construction from $M_n$. Given the numeral $n$, generate the proof of existence at height $n$ using the corresponding axiom of $T_{\mathrm{fin}}$. This is an existential arithmetic conclusion about a checkable finite object. Uniform reflection supplies the objects.

**From graphs to reflection.** The proposed proof has four parts.

1. Add witness functions to the theory of §5 to get a finite universal theory. Missing readings have definedness bits. A first tail entry witnesses failure of $W_a$ when present. Full products, the chosen $p$, the fixed $u(b)$ and a higher point below $h$ all have function symbols.
2. In a passing graph mark each point that survives at its first stage of appearance. It then survives at all later stages. A successful $p$ is new because it exceeds every old point below $b$. Choose the witness for each tuple on its first applicable stage. Every function sends inputs in $X_i$ into $X_{i+1}$, and every universal test holds on inputs from $X_{n-1}$. In particular an $x<p$ that arrives late is covered by the enlarged product set in (2). This gives partial structures of arbitrary finite length.
3. Translate a $T_{\mathrm{fin}}$ proof of a halt via §5. The goal in the auxiliary theory can say that there are time and register bounds $T,K<h$ and vertices coding the state and register histories. After these leading witnesses, quantify only over the two initial intervals through $T,K$. Express ordered pairs by the terms for finite sets. Checking the initial state, transitions, uniqueness and last state then needs no quantification over unrestricted sets. A standard finite computation embeds in the first successive points of $I_h$, regardless of its full order type.
4. Use ordinary first-order cut elimination on the translated deduction with the universal axioms moved to the left. For a cut-free proof of height $H$ and maximum term depth below $\ell$, the draft proposes $n>(H+5)(\ell+5)$. Under the assumption of no halt, follow a path of false sequents. Terms consume at most their depth in stages. A false bounded universal has a counterexample already available because the stage containing a bound below $h$ contains the entire prefix through it. A completed accepting history would describe a genuine computation. The path cannot end at complementary literals.

The key obligations for a formal check are the **uniform** construction of the interpreted axiom proofs, the precise handling of residual existential formulas during descent, and stage bounds for all expanded terms. The cut elimination is for ordinary first-order logic. No procedure eliminating cuts inside ZFC is assumed. Background includes [Quinsey, Chapter II, Corollary 2.6](https://arxiv.org/pdf/1904.10540), [Switzer’s partial models](https://nylogic.github.io/files/SwitzerSlides022021.pdf) and [Buss on Herbrand’s theorem](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/herbrandtheorem/paper.pdf). The detailed draft is [first-matches.md](first-matches.md), §8.

## 7. A smaller variant and a reproducible test

Following the uses of the operations in §§4–6 suggests three deletions. Call the resulting statement $\mathsf{FM}_{\mathrm{small}}$. Here is the complete change to §2. All unmentioned clauses stay fixed.

1. In (L) retain two path entries, two symmetric-difference entries, and just the **first** tail entry. Use this version throughout $L,Y,Z$.
2. On a parameter set $S$, allow exactly the readings in the table below. Keep the special constant $p$ in (2) as before.
3. In (2) let $c=\max (X_i)_{<b}$. Replace $\max P((X_i)_{<b})<p<b$ by $w(c)<p<b$, where $w(c)=[\bot,\bot]_c^Z$.

| Reading at $z$ | Allowed choices |
|---|---|
| Identity or constant | $z$, $\bot$, or any element of $L(S)$ |
| Member | First or second member of $C(z)$ |
| Disagreement | First member of $C(z)\triangle C(t)$, $t\in S$ |
| Path | First or second intermediate from $t$ to $z$ or from $z$ to $t$, $t\in S$ |

In particular no tail lookup with varying argument is a reading. The first element of $C(z)\triangle C(t)$ is read as $\bot$ when the two columns agree, just as in §2. The full columns still come from a single edge test.

**Why it appears sufficient.** In the forward construction every requested product was already available. The first tail witness suffices to check support. In the reverse direction $L(S)\subseteq P(S)$ still follows using the allowed constants. The first disagreement tests equality. Boolean NOR and unions use paths. The record argument reads two entries only for a column itself or a path, and tested membership in a fixed set uses a constant. The identity $I_a=\bigcup W_a$ replaces the original varying tail test for intervals. The first tail on two constants is still available to witness failure of support in §6. Finally $W_d\subseteq W_c$ whenever $d\le c$, so $w(c)<p$ gives the entire bound needed in the auxiliary theory.

In fact an original passing graph still passes the smaller test with the same stages. Each reduced full pattern is the restriction of an original pattern. The constant answers from $L(S)$ were originally readings on constants, and $\bot$ was already expressible. Its old representative belongs to the next stage and remains unique on the reduced $Z$. The reduced enlarged observation set is a subset of the old one and still contains $b$. The original winning column is in the next stage and remains the first positive answer. The new threshold is one of the old products. Backward induction now preserves survival. The converse at the level of **unbounded existence** is proposed via the common reflection calibration. There is no claim of a converse on individual graphs.

### What changes when two columns are exchanged?

Run [mitchell_matches.py](mitchell_matches.py) with Python 3.10 or newer and assertions enabled. It constructs the smaller example from scratch. The original test uses [first_matches.py](first_matches.py). In each case $n=1$, $X_0=\{0,2,17\}$, $h=2$, $X_1=V$, $b=17$ and the threshold is 15. Thus the only possible copy is $p=16$.

| Test | Vertices | Enlarged test size | First match at $b$ alone | First match after enlargement | Pass |
|---|---:|---:|---:|---:|---|
| Original | 291 | 228 | 90 | 90 | Yes |
| Original, exchange 90 and 91 | 291 | 228 | 90 | 91 | No |
| Smaller | 146 | 115 | 52 | 52 | Yes |
| Smaller, exchange 52 and 54 | 146 | 115 | 52 | 53 | No |

In the smaller example both graphs have all ordinary products and exactly the same set of tested positions. After the exchange the first candidate disagrees at position $0$. The expanded search finds a different candidate at $53$. I rechecked the two 146-vertex graphs with a separate direct set calculation. The smaller graph is a witness, with no minimality claim.

## 8. A failed simplification with an all-heights explanation

What if one keeps and tests **every available** full match while forgiving absent ones? Write $P^-(S)$ for the successful products and use it everywhere in §2, still requiring the two partial matches in (2). The original draft gives a construction of passes of every height in ZFC for this relaxation.

Use an auxiliary ordered graph with consecutive blocks $c_\alpha<s_\alpha$ indexed by $\alpha<\omega^{n+2}+\omega$, in increasing order, with

$$
C(c_\alpha)=[0,c_\alpha),\qquad C(s_\alpha)=\{c_\alpha\}.
$$

Then $W_a=[0,a]$, and the first outgoing neighbor of a cut $c_\gamma$ is $s_\gamma$. The column $\{s_0\}$ is absent. Start with $0=c_0$, $h=c_\omega$ and $b=c_{\omega^{n+2}}$. At successive stages choose another limit cut $p<b$ above the old points below $b$ and their represented products. Multiples of successively lower powers of $\omega$ leave room to repeat the choice.

Two verifications matter for the finite sample.

- When an old target is represented, insert its representative. For a missing target insert finitely many positions certifying absence. For example, a missing point followed by an included one excludes every cut. Two included points exclude all singletons. The full case split is in [first-matches.md](first-matches.md), §9.
- The parameters in $X_i\cup(X_{n-1})_{<p}$ all lie below $p$ or at least $b$. A direct check of the three lists shows that any target on them is constant on the observed **cut points** in $[p,b)$. A cut strictly between $p$ and $b$ separates itself from $p$. A singleton there distinguishes its own cut from another observed cut. Hence no represented product can lie in the gap.

The expanded test sees $b$ and sees nothing in the critical gap. The first match stays $s_\gamma$ for this elementary reason. A finite restriction preserves these facts. The checker also passes relaxed instances with stage sizes $(3,11,66)$ and $(3,11,25,122)$ at heights two and three.

The consequence is sharp for this relaxation. If it implied the proposed reflection over PA, ZFC would prove its own consistency. Assuming consistency, a useful replacement for totality must force the existence of **new distinguishing columns**. Closing under answers that happen to exist leaves a loophole.

## 9. How we got here, including the dead ends

The following are outcomes of earlier drafts, with links to their arguments. In the coherent-sequence experiments the length of a chosen sequence at $\kappa$ can differ from the full Mitchell rank. Those experiments sometimes assume much longer sequences than the present graph needs.

### Counting the predecessors of a measure

In [measure-branching.md](../interacting-measures/measure-branching.md) the operation $D_k(X)$ collects $\alpha$ carrying at least $k$ normal measures that accept $X\cap\alpha$. Testing $D_k(X)$ in $U$ counts predecessors of $U$ in the Mitchell order that accept $X$. Even shared predecessors can be detected by adding tests for finite patterns among predecessors.

The obstacle is a small-witness bound. For a Boolean expression with $m$ existential predecessor tests of total arity $B$, choose witnesses for each successful test minimizing their maximum rank. The same test fails at every chosen member, or a lower tuple would work. Successful tests persist upward, so at most $m$ successive descents are needed. The retained pattern has at most $1+B+\cdots+B^m$ points. This applies when nested tests cannot refer back to the original point.

Consequently the all-inputs existence problem for a primitive recursive family of these tests collapses to a $\Pi^0_1$ sentence. A consistent extension of PA by a single such sentence cannot prove uniform $\Sigma^0_1$ reflection even for PA, by the second incompleteness theorem. This was the reason to look for a parameter retained across a descent.

### Ordinal forests

In [measure-forest-countdown.md](../interacting-measures/measure-forest-countdown.md), let $F(a,b)$ be point number $b$, starting at zero, among cardinals above $a$ carrying an entry of index $a$ in a sufficiently long coherent sequence. Local concentration yields

$$
F(a,F(c,d))=F(c,d)\qquad(a<c).
$$

The algebra with natural sum has separating finite observations. Its term comparison reproduces the Veblen hierarchy up to $\Gamma_0$. That explains why the countdown can be strong relative to arithmetic while remaining far short of the present goal.

[measure-collapse-forests.md](../interacting-measures/measure-collapse-forests.md) uses moving measure indices and closure under earlier answers. The finite rule compares labelled forests. From a node of label $i$, explore descendants, skipping branches once a label drops below $i$. Every visible descendant must have a strictly smaller child forest than the starting node, in sorted lexicographic order. A countdown increases the size budget by one at every step and chooses the greatest smaller legal position that fits.

With natural labels and then a greatest label added, the draft connects these systems to [Buchholz’s ordinal notations](https://epub.ub.uni-muenchen.de/3841/1/3841.pdf) and proposes unprovability in $\Pi^1_1\text{-}\mathsf{CA}_0$ and $\mathsf{ID}_\omega$, respectively. Letting positions supply labels gives a further fixed point. But ordinary regular cardinals and closure points in ZFC reproduce the relevant comparisons. This approach loses the measure decisions we need.

### Saving the same selector

In [measure-selector-equality.md](../interacting-measures/measure-selector-equality.md) different ultrapowers read the same selector $f$ of local measures by $j_U(f)(\kappa)$. Coherence lets one read it again at the returned measure. On finite indices every partial strictly decreasing map can occur. Testing only whether words in this map and predecessor are defined leads to a finite-state search. Comparing endpoints of two words permits an encoding of arbitrary finite computations when the tests and selector vary. That supplies computational power without isolating the strength of the original large-cardinal assumption.

### From colors to first matches

[First witnesses](../delay-tests/first-witness.md) and [measure-copying.md](../copying/measure-copying.md) used richer tests on an ordered graph. They grouped tuples by the patterns of their possible extensions and required representatives for suitable unions of classes. One comparison from the second experiment remains particularly instructive.

| Extra parameter allowed at an ordinary copy | What the proof tries to recover | Proposed reflection target |
|---|---|---|
| None | Finite simultaneous agreement | ZFC |
| Any $x<h$ for a fixed $h$ | Countable completeness | ZFC plus a measurable |
| Any $x<p$ for the proposed copy itself | Normality and repeated concentration | $T_{\mathrm{fin}}$ |

The formal top step of that earlier problem keeps its moving parameter in every version. The table applies to those rules. Transferring it to §2 would require separate proofs.

[unique-path-copying.md](../copying/unique-path-copying.md) replaced colors with tagged records and low-arity graph lookups. Marked pairs $(b,u)$ were still supplied. Only a unique path from an earlier point to a family needed to ask a question. Its [checker](../copying/unique_path_checks.py) passes a 114-vertex height-one instance and checks the coloring argument on 40,320 partial regressive maps. The first-match construction removes supplied marks and candidate ultrafilters. The vertex counts of these different rules give no ordering of logical strength.

## 10. What to do next

### A. Audit the reflection theorem first

Separate out a general finite proof lemma for a finite universal language with partial stages, literal growing initial segments and a bounded computation predicate. Prove it in PA or formalize a sufficiently explicit proof transformation. Pin down term substitution, equality, invalid bounds, the quantifier rules, and exactly how many stages are needed. Then verify the graph interpretation against that lemma. Start with the original version to keep the target stable.

A useful falsification test is to try to make a purported history skip an intermediate time or change a value after a later stage supplies a point. The prefix rule should make both impossible. A proof that only obtains consistency should be recorded as such.

### B. Make partitions intrinsic

Formula (5) suggests a smaller object. At a bound $b$, let an existing operation induce equivalence classes by equality of outputs. Ask whether a new point is the **first occurrence of its class** or belongs to a class accepted at $b$. Reuse that point as the next bound. The difficult question is whether the induced partitions include enough tagged fibre partitions to reconstruct normality. One should try to derive those partitions from compositions, without supplying arbitrary partitions or a separate ultrafilter.

A concrete intermediate target is to recover the three fixed questions needed for Boolean closure, plus the single disjoint tagged-fibre family needed in §3. If a proposed operation cannot separate a partition of that form, locate the obstruction before attempting the rest of set theory.

### C. Make the full matches automatic

The graph proof asks for every required comparison column to exist. Try to derive that much closure by construction. For example, start from a small ordered seed and repeatedly add one vertex per new observed pattern. The obstacle is that a previously complete match can acquire new discrepancies when the observed domain grows. One needs a restriction or extension law guaranteeing that the old comparisons used in the next round remain meaningful. The cut-and-singleton example is the first test to run against a weaker rule.

An independent question concerns the order of equal-rank vertices. In §4 we deliberately put the measure first. Can the comparison operation select a coherent answer without this freedom? The column-swap experiment gives two small inputs on which any proposed canonical ordering must explain its choice.

### D. Seek a genuine growth statistic

Let $d(n)$ be the least vertex count of a passing graph of height $n$, when it exists. An earlier proof idea tries to show eventual domination of every function whose totality the interpreted theory proves. It uses a fixed proof of totality, then reads the input near the middle stage and leaves enough stages to extract a real computation. The current reflection argument alone does not establish the needed uniform control of this input. This is a separate quantitative target.

The stronger aesthetic goal is a canonical finite object at each size, computable in a weak theory, with one simple statistic whose unbounded growth requires the measures. At present we search over arbitrary graphs and their orders. That is the main remaining distance from the Laver example.

## 11. Credit and literature

The [annotated literature comparison](../../../literature/first-matches/first-matches-literature.md) gives sources, search terms and qualifications. Four comparisons are especially important.

- [Abramson, Harrington, Kleinberg and Zwicker (1977)](https://doi.org/10.1016/0003-4843(77)90005-5) introduced flipping. [Holy, §§2 and 7](https://www.dmg.tuwien.ac.at/holy/operators.pdf) treats diagonal agreement and questions available below a cutoff. [Kirby (1982)](https://doi.org/10.2307/2273151) already transferred flipping to arithmetic independence. I could check his published extract and [Bovykin’s survey](https://www.aemea.org/math/Intro_to_unprovability.pdf), which puts his principle at Paris–Harrington strength. The full article remains to be compared.
- [Friedman, §§5–7 of his 2022 revision](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2022/09/ConMathThe091922.pdf) asks for a point realizing definable positive classes. In the standard construction countably many parameter-free definitions suffice. In §5 above, the index $f(p)$ can depend on the point itself.
- [Friedman, FOM #406](https://www.fomarchive.ugent.be/2010-March/014488.html) announces finite towers carrying partial self-embeddings, with consistency bounds between a Ramsey and a measurable cardinal. The exact proof status of this announcement remains a separate issue. His [published 1998 paper](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/Annals/148_3/friedman.pdf), especially Lemma 5.84, also gives an important precedent for reconstructing set theory from ordered combinatorics.
- [Wilson, Definition 2.2 and Remark 2.3](https://arxiv.org/pdf/1907.00284) expresses extender normality through preservation of bounded projection. This is a promising alternate starting point if the finite partition approach stalls.

The candidate contribution is narrow enough to test. Does one finite matching operation generate the questions, fix the common answer, and transmit enough information through repeated copies to give exactly the reflection strength of the finite Mitchell scheme? The current draft argues yes. Neither that conclusion nor its novelty has yet been independently established.
