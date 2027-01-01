> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/three-points-and-directed-families.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Three points, two rows, and directed families

Research note · December 24, 2026

Let $T_s$ be ZFC plus the existence of a strong cardinal. The goal is a short finite principle implying that every arithmetic existential theorem of $T_s$ with a decidable bounded matrix is true, uniformly in its code. Write this reflection assertion as $R(T_s)$.

The best result here is a proposed **bounded local characterization** of strongness. Two subsets, three points, and two yes-or-no tests suffice. The points can have infinitely many predecessors. If the tests can inspect only finite sets of predecessors, ZFC supplies the whole extension for free. That gives a control experiment for any attempt at a finite version.

For Jónssonness there is a different obstruction and a useful way of avoiding the explicit $\aleph_\omega$ parameter. Sections 5–6 give finite versions of both problems using a common graph construction. They still cost a substantial general-purpose construction. I regard the proofs as research drafts, especially the formalization over PA. I am making no priority claim.

## 1. The local test

Use transitive sets $S\subseteq Y$ containing $0,1,2$ and closed under singletons and Kuratowski pairs $[x,y]=\{\{x\},\{x,y\}\}$. A row is any subset $R$ of the space. Its answer is

$$
 H_R(t,b)=1 \quad\Longleftrightarrow\quad
 \exists z\in b\quad [t,z]\in R.
$$

The query asks if a row hits a specified set of positions. In particular $b=1=\{0\}$ reads a single bit.

**Rule.** Assign each row on $S$ a row on $Y$ in advance. Put up to three points on $Y$. Ask two questions, each using any assigned row. In a question, $t$ is a term of height at most two built by pairing the points, and $b$ is a point, a singleton of a point, or one of the three constants $\{0\},\{1\},\{0,1\}$. Repetitions are allowed. Copy the points to $S$, preserving equality and membership in both directions, fixing the points already in $S$, and obtaining exactly the same answers from the original rows. Recompute each displayed term from the copied points.

No common copy is required between plays. In particular the questions are fixed before the copy. The row assignment is fixed before *all* plays. One can require the assigned rows to restrict to their original rows. The proof does not need that extra condition.

**Claim.** For inaccessible $\kappa$ and $S=V_\kappa$ the rule works for arbitrarily high $Y=V_\theta$, $\theta$ limit, iff $\kappa$ is strong. For the related one-row result with freely available labels see §2. For the two-row existence assertion one can dispense with inaccessibility and rank notation entirely. It suffices that a single transitive $S$ as above contain $\omega$ as an element, and that for every $u$ some transitive $Y$ as above contain $u,S$ as elements and support the rule.

**Forward construction.** Take an extender embedding $j:V\to M$ strong past the desired rank, with $j(\kappa)>\theta$ and enough extra height to contain $V_{\theta+\omega}$. Use $j(R)\cap Y$. Every tested position lies in $Y$. The actual points realize the finite diagram in $j(S)$ in $M$, including all negative answers, since the quantifier in a hit is bounded by $b$. Old parameters are fixed. Elementarity supplies a realization in $S$.

## 2. Why two questions suffice

First work with two rows. Write $R^*$ for the assigned row. For each $A\subseteq S$ take $R_A=\{[x,0]:x\in A\}$. For $a\in Y$ put

$$
 A\in U_a\quad\Longleftrightarrow\quad H_{R_A^*}(a,1)=1.
$$

**Two questions and an OR.** Given $A,B\subseteq S$, use the row
$$
 P=\{[x,0]:x\in A\}\cup\{[x,1]:x\in B\}.
$$
In three separate plays compare $H_{P^*}(a,b)$ for $b=\{0\},\{1\},\{0,1\}$ respectively with the dedicated bits for $A,B,A\cup B$. Each comparison asks just two questions. The two small answers always agree, so the large answers agree. On the large side the third hit is literally the OR of the first two, since all three inspect the same fixed $P^*$. Consequently $A\cup B\in U_a$ iff $A\in U_a$ or $B\in U_a$. Compare the dedicated bits for $A$ and its complement directly. Exactly one is true. The empty and full sets have the required values. These are the ultrafilter laws. At old points the ultrafilter is principal.

**Changing coordinates.** For a tuple of one, two or three points, use the ultrafilter of its pair code, with $[a,b]$ and $[[a,b],c]$ the conventions. A predicate on tuples is represented by the subset of $S$ of its true codes. Valid codes are accepted. The assigned truth of a predicate on any nonempty subtuple agrees with that of its pullback to the whole tuple. Ask its dedicated bit on the subtuple code and the pullback bit on the whole code. Both have to be evaluated on the same small points. This also handles reversed and repeated coordinates. Membership and equality between points have the actual truth values by a single question (repeat it if needed).

**The essential feedback.** Suppose a function $g:S\to V$ satisfies

$$
 \{[x,y]:x,y\in S,\ g(x)\in y\}\in U_{[a,b]}.
$$

Use $R=\{[x,z]:x,z\in S,\ g(x)=z\}$. Compare the preceding dedicated bit with $H_{R^*}(a,b)$. On the small side they must agree since $S$ is transitive. The large hit therefore supplies an actual $c\in b$. Now compare $H_{R^*}(a,\{c\})$ to the dedicated bit for $g(x)=z$ on $[a,c]$. It follows that

$$
 \{[x,z]:x,z\in S,\ g(x)=z\}\in U_{[a,c]}.
$$

A witness to the first hit supplies the input of the second play. The same assigned row must still answer it. A new point is found even when $b$ has more members than the entire old space.

### Recovering the embedding without an unbounded tuple axiom

Use terms $(g,a)$ with one index $a$ in $D=V_\lambda\subseteq Y$, where $\lambda$ is arbitrarily high of uncountable cofinality and $S\in D$. In the container version request $u=V_\lambda$. Compare two terms using equality or membership of their values on the pair ultrafilter. Reflexivity and the substitution rules follow by pulling to at most three indices and taking intersections. In particular one can change either representative separately. The map from the ordinary ultrapower at $a$ to this quotient is well defined and reflects both atomic relations.

Here is the reason three indices are enough for the full truth lemma. Every two terms can be rewritten at the common index $d=[a,b]$ by composing with the first and second decoding maps, with default $0$ on noncodes. For instance the test on $[a,d]$ that the first decoding equals the first argument is true by copying $a,b$ with the expression $[a,[a,b]]$. Thus any finite list can be rewritten at a common index by successive pairing. For formulas evaluated at one index, prove Łoś by induction. For an existential witness at another index, rewrite both sides at their pair, apply induction there and project the existential predicate back. Conversely choose witnesses on the accepted small inputs by Collection and Choice. This avoids assuming simultaneous agreement for nonstandard tuple lengths in a model of set theory.

Constant terms give an elementary $j$. The quotient is set-like. Predecessors of $(g,a)$ can be rewritten at a common index with that term and changed off the accepted set to take values in $\bigcup\mathrm{ran}(g)\cup\{0\}$. There are only set many such representatives over $D$. As usual one may use least-rank representatives in the sense of Scott's trick.

Write $s_a=(\mathrm{id},a)$ in the quotient. The feedback argument proves that the predecessors of $s_b$ are exactly $s_c$ for $c\in b$. The seed map thus preserves all bounded membership formulas by induction, even **before** well-foundedness. On $S$ it agrees with the constant map. In particular $j(\omega)=s_\omega$ has precisely the standard natural numbers as elements.

Suppose there is a descending chain $(g_n,a_n)$ in the quotient. The list $q=\langle a_n:n<\omega\rangle$ belongs to $D$ by the cofinality choice. In the quotient $s_q$ is a function on $j(\omega)$ with values $s_{a_n}$, by bounded absoluteness. Apply the $n$th function in $j(\langle g_n:n<\omega\rangle)$ to the $n$th entry of $s_q$. These values form an internal descending sequence because every internal natural number is standard. This contradicts Foundation there. This step explains exactly where the countable copy of the earlier draft went.

After collapse $s_a=a$ by induction. Hence $V_\lambda\subseteq M$ and $V_\lambda\subseteq j(S)$. Put $\kappa=S\cap\mathrm{Ord}$. Transitivity makes this an ordinal, every smaller ordinal is fixed, and $j(\kappa)\ge\lambda$. Taking $\lambda$ above the requested height gives strongness at the same $\kappa$ for all requests. Since $j(\omega)=\omega$ and $j(\kappa)>\kappa$, the critical point is uncountable. The construction uses set-indexed ultrafilters. The embedding language can equivalently be read via their set extender codes. Compare [Wilson, Lemma 2.6](https://arxiv.org/pdf/1907.00284) for the underlying reconstruction.

### One row with old labels

The following variant calibrates the comparison with one row. Permit a constant label $i\in S$ on each question, replacing $[t,z]$ in the hit by $[[i,t],z]$, with the same $i$ on both sides. For two rows the forward argument still works, and fixing one label in the proof above suffices for the converse. For one distinct row per play I get strong unfoldability. In the forward direction use a strong unfoldability embedding of a transitive $\kappa$-model containing that row and $S$, and choose an extension separately for every row.

For $S=V_\kappa$ with $\kappa$ inaccessible, take a transitive $\kappa$-model $M_0$ closed under sequences of length $<\kappa$. First suppose $S\in M_0$. Use all functions in $M_0$ with domain $S$ and the Boolean algebra $\mathcal P(S)\cap M_0$. Every predicate and graph used in the proof belongs to $M_0$ by Separation and Replacement. There are at most $\kappa$ of them externally. Include also the two-bit rows $P$ used to get OR. Give each a distinct old label $i\in S$ and store all of them in **one** row, using $[[i,x],0]$ for a bit and $[[i,x],z]$ for a graph entry, and both positions $z=0,1$ as specified for an OR row. Old labels are parameters of the questions, separate from the three variable points. The same computations use at most two questions in this one row. The list of functions in the descending-chain proof belongs to $M_0$ by closure. This gives the required elementary embedding of $M_0$.

For a given $\kappa$-model $N$ that might lack $S$ as an element, first take $M_0$ containing $N$ and $S$ as elements by the usual elementary hull and collapse, including their transitive closures. Restrict its embedding to $N$. All seeds are in $j(N)$ since $S\subseteq N$ and $V_\lambda\subseteq j(S)$. This proves strong unfoldability under the usual closed-model convention. Unlike the two-row result this argument uses access to all old labels. I have not shown the one-row result without the labels.

## 3. A sharp failure when the range of a hit is finite

Keep the full infinite rule, even allowing any finite number of questions, rows and points. Require the queried $b$ to be externally finite. Then **ZFC alone** gives the assignments for $S=V_\omega$ and arbitrary larger limit ranks $Y$. The same proof works with any infinite limit rank as source. This is a statement about the local question rule without the separate requirement $\omega\in S$ for the container formulation.

Here are details because this failure is easy to miss. Assign an unknown bit to every row at every large position, prescribing all old bits. For each play impose the condition that the answers be one of the bit vectors attainable by an eligible small copy. This is a Boolean condition on finitely many unknowns, since every hit sees only finitely many positions. It suffices by propositional compactness to satisfy finitely many plays together.

Gather their points, the queried bounds and all their members, the tested positions and all intermediate singleton and pair constructions in a finite diagram. Include the ingredients of each constructed finite set. Close downward through any additional *finite* sets in the diagram, stopping at infinite sets and old points. This adds finitely many points by Foundation and finite branching. Keep old points fixed. Process new points in membership order. For each finite set use the exact set of the images of its members. For each infinite new set use the images of its displayed members plus one fresh private tag. Choose tags of the same old rank above all old points in the diagram, more than enough distinct tags and with room for finitely many subsequent rank increases. No image is a tag. Every new image has rank above the old points, since any finite set all of whose members are old was already old. Distinct free images are separated by their private tags, and exact images are distinct by induction. This copies equality, membership and the constructed positions. Give tested positions the old row bits of their images. All finitely many plays now succeed simultaneously.

In particular, replacing the hit by individual bit reads destroys the lower bound, even if all finite plays are allowed. This also explains why simply taking a huge finite set of positions and copying every visible member is the wrong finite analogue. A successful construction needs to let a hit demand a witness beyond the currently visible list.

## 4. The Jónsson direction

Write $J(D)$ for the following rule. A family is directed if any two members are contained in a third member of that family.

> Every directed cover of $D$ by finite subsets has a directed subfamily whose union is proper in $D$ and admits an injection from $D$.

For infinite $D$ this is equivalent to $|D|$ being Jónsson. Here is a direct verification of the reduction using [Devlin's locally finite characterization, surveyed by Coleman, §2](https://testing.irishmathsoc.org/bull36/bull36_34-45.pdf).

* If $|D|$ is Jónsson, choose for each finite tuple a covering member containing it. Make countably many finitary operations returning all its elements, with repetitions or a default input when necessary. Use nonempty tuples. A proper full-sized subalgebra $B$ contains a covering member for every nonempty finite subset of $B$. The members contained in $B$ therefore work.
* If $|D|$ is not Jónsson, Devlin supplies a locally finite algebra without a proper full-sized subalgebra. Its finitely generated subalgebras form a directed cover by finite sets. Every nonempty directed union is a subalgebra since the operations are finitary.

### A simpler size condition

Say $D$ is infinite and there is a family $\mathcal B$ of subsets of $D$ such that

1. there is no injection $D\to\mathcal B$,
2. every subset of $D$ is in bijection with a member of $\mathcal B$.

Thus fewer examples than points suffice to exhibit every size of subset. In ZFC, for $\kappa=|D|=\aleph_\alpha$ this is exactly $\kappa<\aleph_\kappa$. Indeed the number of possible sizes is $\max(\aleph_0,|\alpha+1|)$ and $\alpha\le\kappa$. It is less than $\kappa$ just when $\alpha<\kappa$. In particular $\aleph_\omega$ qualifies.

Let $T_J$ be ZFC plus the existence of such a $D$ satisfying $J(D)$. By [Adolf, Theorem 1.4](https://arxiv.org/pdf/1908.01332) this implies $0^{\text{¶}}$, the sharp for a model with a strong cardinal. The relevant cut is the initial segment below the critical point of the top extender of the mouse, as in [Nielsen and Welch, Definition 5.3](https://people.maths.bris.ac.uk/~mapdw/games-ramsey-like-cardinals.pdf). The cut at that internally inaccessible point gives a transitive set model of $T_s$. Consequently $T_J$ proves $R(T_s)$, and hence $\mathrm{Con}(T_s)$. I do not know a converse from one strong cardinal. This route may have much greater strength.

### A general obstruction to finite cutoff rules

For finite $D$ a directed cover contains $D$ itself. Every nonempty directed subfamily also has a greatest member. Thus asking for a proper directed union of size at least $m$ is exactly asking whether some original proper member has size at least $m$.

There is a stronger obstruction. For a cover $\mathcal F$ put
$$
 v(k)=\max_{|A|=k}\ \min\{|B|:A\subseteq B\in\mathcal F\}.
$$
Suppose the hypothesis consists of any simultaneous upper bounds $v(k)\le f(k)$ with $f(k)\ge k$, and $1\le m<N=|D|$. These bounds force a proper union of size at least $m$ **iff** some $k\ge m$ has $f(k)<N$. Sufficiency follows by extending any $k$-set. Otherwise the family of all sets of size below $m$, together with $D$, is a counterexample. This also works for intersection-closed covers and the corresponding bounds on the size of generated closures. Even a complicated sequence of growth bounds of this form buys nothing.

As a small independent check I enumerated all directed covers of labeled sets of sizes 2, 3 and 4, respectively 8, 128 and 32,768 families. For each size I grouped the covers by their exact $v$, retained the least possible largest proper member (default zero), and compared the criterion over all vectors $k\le f(k)\le N$ and targets $1\le m<N$. All 414 comparisons agreed. This check concerns only the obstruction.

For a fixed single commutative operation the same-size obstruction has a different easy witness. On a finite cycle define $x*x$ to be the next point and use any symmetric off-diagonal values. Every nonempty closed set is the whole cycle. Passing to many simultaneous levels must add information beyond these one-space conditions.

## 5. Two finite graph problems

Here is one way to keep the two positive results while making the ambient data finite. This part replaces the matrix lists, expression labels, selector assignments to functions and answer tables in the original extender draft by one graph with nested vertex sets. It retains a significant cost in general logic. In particular the profiles below have the expressive power of bounded-depth formulas.

### The common board

For $n\ge1$ take a finite acyclic directed graph on $X_n$, with nonempty nested vertex sets $X_0\subseteq\cdots\subseteq X_n$. Write $x\in a$ for $x\to a$. All subsets, pairs, functions and families **inside a test** are named by vertices and read using this arrow. A pair is Kuratowski coded. A function is a column of pairs with exactly one output per input of its specified domain and no other entries. An injection has distinct outputs. These conventions are fixed graph patterns.

For a tuple $w$ from $X_i$ its profile $p_i^0(w)$ records the equality and arrow matrices on the tuple. Recursively put
$$
 p_i^{r+1}(w)=\left(p_i^0(w),\ \{p_{i+1}^r(w,x):x\in X_{i+1}\}\right).
$$
Compute only when there is room. Require $p_i^r(w)=p_{i+1}^r(w)$ for $|w|\le n$ and $i+r<n$. Here $|w|$ counts positions.

**Reading a test at level $i$.** Use the actual arrow and equality at leaves. Each request for some or every vertex uses $X_{i+1}$ and continues one level later. Boolean operations use the same level. Expand all fixed descriptions to this convention, including guarded quantifiers. For example $a\subseteq b$ says every $x$ pointing to $a$ points to $b$. Use the same fixed expansion throughout, with defined terms expanded by their defining graphs. A test is made only if the remaining levels cover its full depth. Thus a height smaller than a particular fixed test simply skips that test. All heights are requested.

**Basic shapes.** Designate $0,h\in X_0$. Require the actual vertices pointing to $h$ to be linearly ordered by the arrow, with least element $0$. At every level these vertices form an initial segment, strictly increasing at each step. Starting at level zero test the following fixed conditions.

* Distinct vertices have different columns. Every nonempty column has a member receiving no arrow from that column. The column of $0$ is empty.
* Columns exist for $a\cup\{b\}$, $\bigcup a$, and the family of all subcolumns of $a$, for every $a,b$. These mean exactly the membership tests $z\in a\lor z=b$, $\exists x\in a\ z\in x$, and $z\subseteq a$.
* $h$ is a transitive ordinal containing $0$, closed under successor $a\mapsto a\cup\{a\}$, and each of its nonzero elements is a successor. Here ordinal means transitive and strictly linearly ordered by membership. These conditions make $h=\omega$ in the unrestricted reading.

**Selection of profiles.** At level $i$ take any $a$ and parameter tuple $w$ in $X_i$, $|w|\le n$, and any family $P$ of depth-$r$ profiles on $|w|+2$ positions. Use the following test, with the atom $L(x,y)$ read at the level $j$ where it occurs as $p_j^r(w,x,y)\in P$. An occurrence costs $r$ additional levels. Only profiles actually present at eligible levels need be considered.

> There is a column $G$ of pairs with at most one value at each input. Every entry $[x,y]$ has $x\in a$ and $L(x,y)$. Every $x\in a$ for which some $y$ has $L(x,y)$ has an entry.

For precision the second sentence includes both that every member of $G$ is such a pair and that for all $x,y$ with $[x,y]\in G$ the condition holds. The last sentence means $\forall x\in a\,((\exists y\ L(x,y))\to\exists z\ [x,z]\in G)$. Restricting $P$ to observed profiles is harmless by taking the union of lists over all eligible levels. One can enumerate those lists directly, hence this is a finite test.

### Add one of the following two conditions at level zero

**H.** Use a designated $S\in X_0$. Require the container version of §1 with $h\in S$. Here are the coding details to fix the finite interpretation.

* $S$ and each $Y$ are transitive, contain $0,1,2$, and are closed under singletons and pairs. For every $u$ there exist $Y$ containing $S,u$ as members and a column $G$.
* For $R\subseteq S$ read its large answer at $(t,b)$ by
$$
 \exists z\in b\quad [R,[t,z]]\in G.
$$
  Read its small answer by the formula in §1. No other condition on $G$ is needed. In the unrestricted reading its sections give the assigned rows by Separation.
* For every choice of at most two such $R$, at most three variable points of $Y$, and every one of the fixed patterns of two queries, require a matching tuple in $S$ as in §1. The finite menu consists of binary pair trees of height at most two on the three input positions, the indicated choices for $b$ and the two row indices. All answers are compared with the same $G$.

**J.** Use a designated $D\in X_0$. Require an injection from $h$ into $D$, the two size conditions of §4, and $J(D)$. A finite member means a column in bijection with an element of $h$. A cover consists of subcolumns with union $D$. Directedness, containment, equality of unions and omitted points are read with the same arrows. The subfamily, union and witnessing injection are named. In particular the injection does not have to be a total function on the final external list of vertices.

Let $F_H,F_J$ say that passing boards exist at every height for their respective condition. Both are $\Pi^0_2$ after ordinary finite coding. No row is supplied by the challenger from outside the graph. All rows the graph names are tested. The board makes earlier choices survive future challenges. A positive hit can force the next level to contain a witness absent from the current one.

## 6. Proposed arithmetic bounds and checks

The claims to audit are
$$
 \mathsf{PA}\vdash F_H\leftrightarrow R(T_s),\qquad
 \mathsf{PA}\vdash F_J\leftrightarrow R(T_J),\qquad
 \mathsf{PA}\vdash F_J\Rightarrow R(T_s).
$$

### Unrestricted interpretation

Without levels, the basic shapes and selection give ZFC. Every fixed formula of quantifier depth $r$ in the graph language is constant on depth-$r$ profiles, by induction. For a formula with parameters select the family of profiles on which it holds. Apply selection to the diagonal predicate $x=y$ conjoined with any desired property of $x$. Twice taking the union of the selected graph yields Separation, since $[x,x]=\{\{x\}\}$. For a functional property the selected graph contains exactly its graph on the specified domain. Separate the range out of its double union to get Replacement. Selecting members of nonempty sets gives Choice. The basic shapes provide the other axioms. All these transformations apply one formula at a time. No truth predicate in the graph is required.

In the other direction, for any fixed finite depth and tuple length there is a finite ambient list of possible profiles, obtained by power sets starting with atomic diagrams. Each possible profile has a defining formula, by requiring that every listed extension occur and that no unlisted one occur. Thus every profile family is definable at that fixed size. In ZFC, Collection followed by Choice gives the selection graph for each such family, even when the possible hits form proper classes. The extra condition H is equivalent over ZFC to existence of a strong cardinal by §§1–2. The extra condition J is the axiom of $T_J$.

### Upper direction, numeral by numeral

In the relevant theory take actual sets as vertices and $h=\omega$. For a fixed numeral $n$, start with the designated parameters. At each round on the previous finite list realize all possible one-point extension profiles that occur in the universe, for tuples of length up to $B$ and profiles of depth at most $n-i-1$ at the next level. Choose $B$ larger than $2n$ plus the maximum number of variables and constants in any fixed expanded test. Only plays of total tuple length plus remaining depth at most $B$ need be followed. Complete the finite natural-number prefix and add at least one new natural. Repeat $n$ times. Use actual membership on the final list.

Induction on remaining depth gives the true profiles for tuples with length plus remaining depth at most $B$. Realizing all available extensions gives one inclusion, and the truth of each realized extension gives the other. Thus stability and every fixed test hold. For selection, replace each profile atom by its defining depth-$r$ formula. The chosen bound covers the parameter length and all remaining quantifiers. The constructions use a finite list of set formulas at each numeral. They supply a syntactic generator for proofs of the individual existential arithmetic instances. The tower of possible profiles is primitive recursive in its construction parameters, however impractical. A proof of the uniform assertion inside $T_s$ or $T_J$ is not being assumed.

### Lower direction, including the arithmetic witness issue

For clarity, a depth-$r$ formula on a tuple has a fixed Boolean evaluation on $p_i^r$ by ordinary induction. In particular when there is room and the tuple length is at most $n$, its truth is unchanged on moving the start to a later level. Every required instance of the selection schema for an ordinary formula therefore holds on sufficiently deep boards. Indeed use the profiles selected by this Boolean evaluation. A required sentence that is true at zero stays true at later levels with sufficient room.

Here is a way of checking the proof transfer that avoids treating compactness alone as a soundness proof.

1. For a given finite proof, translate its finitely many axiom instances to the basic shapes, the fixed extra test and finitely many selection instances. Use the preceding ZFC derivations. For H the fixed proof of the strong-cardinal axiom can use the single-index construction of §2. Only a bounded finite menu of probes occurs there. In J use the displayed size condition as the axiom directly.
2. Give each subformula of the resulting premises a relation symbol on its free tuple. Add the usual local definitional clauses for atomic tests, Boolean operations and existential quantification. For an existential, a true instance has a designated witness satisfying its child, and any true child implies the parent. These become universal clauses using a witness function. Universals can first be written via negation. Require the premises to have true root bits.
3. On a board, evaluate each bit at the first level containing the tuple and designated parameters. If true, an existential there has a child at the next level. Choose one such witness once. Stability allows a later arbitrary child to imply the parent by starting the parent at that later level and shifting the child one step. This works with a fixed reserve of levels for the largest subformula depth and one shift. Fill unused functions arbitrarily. On early inputs all the universal clauses now hold and every witness costs at most one level.
4. To extract arithmetic soundness, translate a provable machine halt to existence of a history with time and register bounds $t,b\in h$. Use columns of states and register entries, with tuple entries read via fixed pair membership formulas. After the leading witnesses, quantify only over the two initial segments through $t,b$. The order is membership and successor means no intermediate point. Test initialization with the numeral input, unique states and register values, each transition, and a terminal accepting state. This is the usual elementary coding of register computations. A genuine halt gives such a history in the interpreted theory.
5. If there is no actual halt, add the negation of this history assertion to the premises. On every sufficiently early tuple of alleged witnesses the bounded history test fails. For valid bounds both finite initial segments are already complete at the first level containing them. The pair membership formulas give consistent bits on these segments by stability, even if some coded columns are malformed. Successful checks would therefore describe a real finite run. Invalid bounds fail the guards. Consequently the negated assertion has a true root bit on a board with the required reserve. The same witness construction applies to its subformulas.
6. There is a pure first-order refutation of these universal clauses from the translated proof. By Herbrand expansion with equality, take finitely many propositionally inconsistent ground instances. Choose a board of height exceeding their maximum term depth plus the reserve above and all tuple lengths. Induction on term depth puts every input early enough. The board satisfies all those ground instances, a contradiction. This is first-order proof transformation applied to a finite proof, not cut elimination for the set theory.

For the last implication, the fixed proof in $T_J$ of $R(T_s)$ gives proofs of its individual existential instances by instantiation. Reflection for $T_J$ then yields $R(T_s)$. The use of Adolf's result is confined to this comparison. The graph calibration for $T_J$ itself needs only the definition of that theory.

For context see [Quinsey, Chapter II](https://arxiv.org/pdf/1904.10540) on fulfilment and reflection and [Buss on Herbrand's theorem](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/herbrandtheorem/paper.pdf). The remaining formal audit is to implement the proof generators, depth budgets, formula coding and arithmetic translation uniformly in PA. No mechanized verification has been done. The rules are finite and checkable but no feasible enumeration at significant height is claimed.

## 7. Assessment

I would pursue the two-row hit test first. Its answers are bits, the bound on distinct points and calls is independent of the requested height, and normality uses the output of one test as the input of the next. The main simplification still needed is to generate the relevant rows intrinsically. The proof currently uses the ability to form the graph of an arbitrary function and the bit for membership in its output bound. Dropping those rows would remove the proof of feedback.

The Jónsson formulation has a shorter infinite statement. Its general finite size-cutoff version is settled negatively in §4. The graph version uses internal injections, which avoids that objection at the price of general set-theoretic reasoning. I do not have a canonical finite family or multiplication table with the desired reflection strength.
