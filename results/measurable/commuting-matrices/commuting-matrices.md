> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/commuting-matrices.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: mention of a conversation restated. Not peer reviewed.

# Commuting samples in finite Boolean matrices

*Research note · December 23, 2026 · Proposed theorem and proof, not independently checked*

## 1. The claim

Fix a nonempty finite simple graph $G$. Think of the vertices as names of sampling operations. An edge asks that the two operations give the same bit in either order on a matrix. There are no demands on nonedges.

Write $T_G$ for ZFC plus the existence of at least $\chi(G)-1$ distinct measurable cardinals. The convention for the arithmetic reflection principle $\operatorname{RFN}_1(T)$ is that every halting assertion proved in $T$ is true, uniformly in the code of the proof and the input. One can fix a universal register machine throughout. Here $\chi(G)$ is the smallest number of colors needed to color the vertices so adjacent vertices have different colors.

I get the following equivalences over PA, for each fixed standard $G$. The two tests are defined in §2.

$$
\begin{aligned}
\text{All depths pass the sparse test for }G
 &\ \longleftrightarrow\ \operatorname{Con}(T_G),\\
\text{All depths pass the interval test for }G
 &\ \longleftrightarrow\ \operatorname{RFN}_1(T_G).
\end{aligned}
$$

There is also a growth conclusion for the interval test. If all depths pass, the minimum number of points needed at depth $d$ eventually exceeds every function provably total in $T_G$.

| Required commutations | Theory whose consistency or reflection is obtained |
|---|---|
| No edges | ZFC |
| One edge, or any nonempty bipartite graph with an edge | ZFC + one measurable |
| A triangle, or a cycle of length five | ZFC + two measurables |
| A clique of size $m+1$ | ZFC + at least $m$ measurables |

An edge changes only one equation. The common rules already have substantial strength. A triangular bit matrix will serve as membership, a prefix of a row can be saved as a column, and Boolean matrix multiplication supports existential search. The contribution of the commutation law can be isolated by varying the graph while keeping all those rules fixed.

The finite construction is a development of the project's earlier first-witness test. The main changes are the use of ordinary Boolean matrix operations, a separate symmetry at the maxima to obtain bounds, and the calibration of *several* interacting samples by a graph. The calibration uses a short argument about commuting ultrafilters. I make no priority claim for that argument.

## 2. The full finite test

Choose an integer $d\ge4$. A certificate consists of the following finite data.

* A strictly upper triangular bit matrix $E$ on $D=\{0,\ldots,N-1\}$.
* Two points $0<h<b$ and increasing sets $X_0=\{0,h,b\}\subseteq\cdots\subseteq X_{2d}=D$. Their maxima $r_i$ increase strictly. The maxima of $X_i\cap[0,h)$ also increase strictly.
* For each $v\in G$ and $0\le i<2d$, a point $p_i^v$ in $(h,b)\cap(X_{i+1}\setminus X_i)$. Different vertices may use the same point.

For the **interval test**, require in addition that $X_i\cap[0,h)$ is an initial segment of the integers at every round. For the **sparse test**, omit just this last requirement.

### Matrix operations

Set $Y_i=X_{2d-i}$. The palette $\mathcal A_0$ on $Y_0$ consists of $E$, strict order, and equality, viewed as bit matrices. Compute $\mathcal A_{i+1}$ from $\mathcal A_i$ for $0\le i<d$. Keep the old matrices and add all the following results, restricting everything to $Y_{i+1}^2$ after the operation.

1. Transposes and entrywise NANDs.
2. Boolean matrix products $AB$, with $(AB)(x,y)=\bigvee_{z\in Y_i} A(x,z)B(z,y)$.
3. Stripes $[x=a]$ for $a\in X_i$.
4. For each vertex $v$, the two projections $P_v^1 A,P_v^2 A$ obtained by replacing the first or second argument of $A$ by $p_{2d-i-1}^v$. The result is constant along the replaced axis.

In item 4, for example, $(P_v^1 A)(x,y)=A(p_{2d-i-1}^v,y)$. The superscript denotes the axis. The level of $P$ is always the current palette level. In particular, nested projections use successive, different sampling rounds. Entrywise Boolean operations below are abbreviations built from NAND.

### Tests

**Distinguish columns.** For each $i<d$, distinct points of $X_i$ have distinct $E$-columns on $X_{i+1}$.

For $0\le i<d$ and $A,B\in\mathcal A_i$ make the following checks.

**First witness.** For every $i\le j<d$ and $x,y\in X_j$, if any $z\in Y_i$ has $A(x,z)B(z,y)=1$, the least such $z$ belongs to $X_{j+1}$. The search domain remains $Y_i$ even for endpoints arriving later.

**Save a prefix.** For $a,t\in X_i$, some $z\in X_{i+1}$ satisfies, on all $y\in X_d$,

$$
E(y,z)=[y<t]\,A(a,y).
$$

**Stable samples.** For every $v$, $i\le j<d$, and $x\in X_j$, both projected answers must already be correct at round $j$.

$$
(P_v^1 A)(x,x)=A(p_j^v,x),\qquad
(P_v^2 A)(x,x)=A(x,p_j^v).
$$

**Stable prefixes at the maxima.** If $i+2\le d$, then for every $y\in X_d$ with $y\le r_i$,

$$
A(r_{i+1},y)=A(r_{i+2},y).
$$

Here $y$ may arrive much later than either maximum. That feature is important.

**Interchange.** If $i+2\le d$, require for each edge $vw$ the equality of constant matrices

$$
\boxed{P_v^1P_w^2 A=P_w^2P_v^1 A.}
$$

Equivalently, with $j=2d-i-2$, compare $A(p_j^v,p_{j+1}^w)$ and $A(p_{j+1}^v,p_j^w)$. Require this for both orientations of each edge.

This ends the definition. All operations in the checker are finite. Its straightforward running time can be very large. The interval statement has form $\forall d\,\exists C\,\operatorname{Pass}(G,d,C)$ with a primitive recursive checker. A bounded version of the sparse statement is given in §8.

## 3. Why colorings appear

For an ultrafilter $U$ on $S$ write $U_x f(x)=1$ when $\{x:f(x)=1\}\in U$. An operation on bit strings commuting with NAND preserves complementation, conjunction and the constants, hence has exactly this form. Such an operation is a projection precisely when $U$ is principal.

**Lemma.** In ZFC, the existence on a common set $S$ of nonprincipal ultrafilters $U_v$ satisfying

$$
(U_v)_x(U_w)_y A(x,y)=(U_w)_y(U_v)_x A(x,y)
$$

for every $A\subseteq S^2$ and every edge $vw$ is equivalent to the large cardinal assertion in $T_G$.

*Proof.* For each $U$ take the least cardinal $\delta(U)$ of a partition of $S$ into $U$-small parts. It is infinite. The absence of any smaller partition implies closure under intersections of fewer than $\delta(U)$ large sets. Indeed, if such an intersection were small, partition by the first failed condition, together with the leftover intersection. Push $U$ forward to $\delta(U)$ by the part index. The resulting ultrafilter is nonprincipal and $\delta(U)$-complete. Thus $\delta(U)$ is $\omega$ or a measurable cardinal.

If two values are equal, let $r,s$ index the respective partitions and use the matrix $[r(x)<s(y)]$. Each row is large for the second filter and every column is small for the first. The two orders give opposite bits. Consequently $v\mapsto\delta(U_v)$ is a proper coloring. At most one color is $\omega$.

Conversely use a free ultrafilter on $\omega$ and one measure on each of $\chi(G)-1$ distinct measurable cardinals. Place their carriers inside a common set, concentrating each ultrafilter on its own carrier. Assign one ultrafilter per color. For carriers of sizes $\lambda<\kappa$, the larger measure is $\kappa$-complete. The intersection of the $\lambda$ sets on which each row agrees with its larger-measure answer is large. On this intersection an entire column agrees with the vector of row answers. This proves interchange. $\square$

This uses only an obstruction at equal partition sizes and a construction for a specially chosen family at different sizes. No classification of all commuting pairs or GCH assumption is needed. Different partition sizes alone are not used as a sufficient criterion for arbitrary ultrafilters. For background see [1,2].


## 4. Producing finite certificates

For each fixed standard $d$, there is a proof in $T_G$ of the interval instance. It is important that this is an effective family of proofs, one for each depth.

**The ordered background.** Work in a model with a definable set-like global well-order extending membership. To justify this inside $T_G$, code a transitive set containing the finitely many measures, their cardinals and carriers by a set of ordinals $A$, and work in $L[A]$ [3]. The code recovers the same transitive set there by well-founded collapse. The cardinals remain cardinals and the measures still work for subsets and sequences in that inner model. Use rank first and the canonical well-order with parameter $A$ to break ties. Every initial segment is a set. Every nonempty definable class has a least member by taking the segment through any member. All uses of definability here permit set parameters.

Take $E$ to be membership in this ordering, $0$ the empty set and $h$ the first object of rank $\omega$. The predecessors of $h$ are the hereditarily finite sets, in order type $\omega$. Choose $b$ high enough to place the carriers from §3 inside the interval $S=(h,b)$, and transport the ultrafilters there. Let $U_v$ be the ultrafilter assigned to $v$.

**True operations.** Interpret the matrices as definable relations on the whole ordered universe. Product uses existence of an intermediate object. Projection on an axis uses $U_v$ on that axis restricted to $S$. Arbitrary stripes with currently available parameters are allowed. For any finite set of parameters and fixed $d$ only finitely many expressions through depth $d$ occur. Every slice of a definable relation on a set is a set. These observations justify every operation even though the domain is a proper class.

**Construction.** At round $j$, $0\le j<2d$, start with $X_j$. Consider the entire finite list of true matrices of depth at most $d$ with parameters from $X_j$. Include the following points in $X_{j+1}$.

* The true least intermediates for all successful products on current pairs, including products needed for evaluating the list.
* A distinguishing member for each pair of distinct current sets.
* The actual sets $\{y:y<t\land A(a,y)\}$ for each current $a,t$ and each listed $A$.
* A fresh $p_j^v\in S$ for every vertex, realizing all the $U_v$ answers on rows and columns of listed matrices at current parameters. This requires only finitely many intersections in each ultrafilter. Remove the finitely many old points before choosing.

Fill in all predecessors below $h$ of any new point below $h$, and extend that finite prefix at least one step. This is a finite task because the predecessor order below $h$ has type $\omega$.

Finally choose the next maximum. Keep an unbounded definable class of candidates, initially the whole universe. Refine it by the tuple of profiles

$$
\big(\{y\le r_j:A(x,y)=1\}: A\text{ on the current list}\big).
$$

There are set-many possible profiles. One fiber must be unbounded. Otherwise Replacement on the set of realized profiles, taking the least bound for each, bounds the whole class. Keep such an unbounded fiber for all later choices and choose $r_{j+1}$ from it above everything already added. At any fixed finite stage these classes are definitions with set parameters, so no class choice principle is needed.

**Verification.** Each computed depth-$i$ matrix agrees on $Y_i$ with its true interpretation. For a product, every true positive on $Y_{i+1}$ has its true least witness in $Y_i$, and every finite witness is genuine by induction. For a projection, the point chosen at round $2d-i-1$ realizes exactly the required answers at all parameters in $Y_{i+1}$. The stripe parameters of a depth-$i$ expression have arrived by round $i$, which is early enough for all these checks. If two distinct expressions coincide as finite matrices, one may verify each expression separately.

The same construction gives the early least witnesses, exact prefix columns and stable samples. For $A$ born at level $i$ and a parameter $x$ arriving at $j\ge i$, both the probe at $j$ and the probe at $2d-i-1$ realize the same true answer at $x$. Nested fibers give the maxima rule even on points added after the maxima. Interchange follows by applying §3 to the true matrix restricted to $S^2$. Renumber the finite sample in order. Because all early prefixes below $h$ were filled, they remain integer intervals in the final numbering.

**Uniform proof production.** For clarity about the metatheory, use formula templates for true matrices, with slots for stripe parameters. At one step the list is extended by swapping variables, applying a Boolean connective, binding a product witness or taking membership in a fixed measure of a separated subset of $S$. For each template the preceding verification adds the corresponding logical or Separation instance. At a maximum step, combine the finite list of profile formulas into a single definable set-valued tuple and use the corresponding Replacement instance. The nested candidate class is a finite conjunction of earlier profile equalities. These are syntactic recursions on finite lists and the stage counter. The $L[A]$ interpretation is fixed and its scheme proofs are obtained by relativization. PA can verify by induction on these constructions that the output is a $T_G$ proof of the indicated numeral instance. No uniform set-theoretic truth predicate for all depths is used.

In particular $\operatorname{RFN}_1(T_G)$ suffices for the interval statement, by applying it to the search for a certificate.

## 5. Reading a universe from the matrices

Here is a single argument that works for ordinary arithmetic and for the nonstandard proof codes needed in §7.

Let $M$ be any model of PA in which certificates exist at every depth. Take an elementary extension $M^*$ with $d$ larger than every member of $M$, by compactness with the elementary diagram. Choose a passing certificate at depth $d$ there. Work externally. Call an integer **small** if bounded above by some member of $M$. The small integers form an initial cut $K$ closed under addition, multiplication and the increasing primitive recursive bounds used below. This follows by elementarity, using monotone majorants. No end-extension assumption is needed.

Put

$$
X=\bigcup_{i\in K} X_i.
$$

Use the internal order and bits on $X$. Let $\mathcal R$ consist of the restrictions to $X^2$ of all matrices in $\mathcal A_i$ for small $i$. Each is defined on all of $X^2$. In statements about internal arrays, “in $X_i$” includes every member of that internally finite set. This point matters for nonstandard parameters.

### Matrix calculus on the cut

$\mathcal R$ contains individual point stripes for every parameter in $X$ and is closed under Boolean operations, transpose and genuine relational composition on $X$. To see the last assertion, pass both matrices to a common early palette. A product computed there uses a larger search space than $X$. To bring a positive answer back, take a small stage containing the endpoints and both matrices. If the product was formed from $\mathcal A_i$ and the endpoints arrive by $j\ge i$ in the cut, the minimum over $Y_i$ itself lies in $X_{j+1}$ whenever a witness exists. Conversely a witness anywhere in $X$ lies in $Y_i$. This proves the composition claim, including the stage bound. In particular every nonempty unary predicate in the calculus has a least point, by using a product with the all-ones matrix.

Similarly, restriction of a projected matrix gives the eventual sample answer on each line with a fixed early parameter. The stable-samples check identifies that answer with the projected entry for every small round containing both the parameter and the matrix. The answer depends only on the relation on $X$, since all early sample points belong to $X$. Denote the resulting operation on unary predicates by $L_v$. It preserves the Boolean operations, since any fixed finite list of answers can be read at a common sufficiently late small round. More explicitly, if a line has bit function $f(x)$, this means $L_v(f)=f(p_j^v)$ for all sufficiently late $j\in K$. If two early descriptions give the same line on $X$, their values thus agree.

Every bounded unary predicate in the calculus is exactly a column, by saving a prefix at a stage containing its matrix, an anchor and a strict bound. The agreement on $X_d$ covers all of $X$. Extensionality follows because a distinguishing point for any pair in $X_i$ is present by $X_{i+1}$.

### Why binary matrices suffice

Write relations in path order, so $AB$ means first $A$, then $B$. Identify a unary predicate with its replicated row or column. Projections to a domain or range use the all-ones matrix and transpose. For a unary predicate on the diagonal, multiplication on the right by the all-ones matrix replicates it down the second coordinate.

The bits represent pairs. To obtain $\{a,b\}$ save the union of two point stripes up to a bound strictly above both, available by the next round of maxima. Apply this twice to get $K(a,b)=\{\{a\},\{a,b\}\}$. There is a fixed constant $c_0$ such that a pair of points in $X_i$ has a code in $X_{i+c_0}$ for every small $i$. This bound follows by counting a fixed number of mask operations and saves. It holds simultaneously for all pairs at that stage.

For explicit decoders put $H=E^\top$, $P=HH$, $Q=H\bar H$, $A=P\cap\bar Q$, $B=P\cap Q$. A bar means entrywise complement. Write $\mathrm{dom}(B)$ for the diagonal on its domain, $\Delta$ for equality, and
$$
\mathrm{one}(C)=C\cap\overline{C\bar\Delta}.
$$
The two partial functions used to decode a pair are
$$
L=\mathrm{one}(A),\qquad
R=\mathrm{one}\big(B\cup((\Delta\setminus\mathrm{dom}(B))A)\big).
$$

Here $A$ finds a grandchild common to all children, $B$ a grandchild missing from some child. The fallback gives the correct answer for $a=b$. The guards ensure functionality even on malformed data. Every pair has a code, and any node with both outputs can serve as a pair of those outputs. Both decoded points occur below the code.

Use a stack of pairs with head $L$ and tail $R$. A variable lookup is a fixed path $R^kL$. An atom with lookup paths $P_1,P_2$ and binary predicate $C$ is the diagonal of $P_1 C P_2^\top$. Boolean combinations use pointwise operations. An existential quantifier takes a unary set of successful extended stacks, intersects it with the domain of $L$, and takes its image by $R$. Every push is possible and a successful pop always yields a legitimate head. Consequently every ordinary first-order formula in the expanded structure with any fixed finite list of $\mathcal R$ predicates has its unary and binary instances in $\mathcal R$. For two free variables use a bottom pair with lookups $L,R$ (rather than a two-push stack with a terminator), prepending $R$ to those paths once per binder. The desired matrix is then $L^\top \Delta_{\mathrm{success}} R$, with any fixed parameters supplied by stripes.

The same translations allow any fixed finite number of parameters. For example a point stripe intersected with equality fixes a parameter on the diagonal. Multiplying on the left by the all-ones matrix makes a constant lookup path to that point. A variable-free truth test uses the same bit on every stack. No coding of truth is postulated in the finite test.


## 6. Bounds, sets, and measures in the recovered structure

The points $r_i$ for $i\in K$ are cofinal in $X$. For every $A\in\mathcal R$ and $a\in X$, the rows $A(r_i,-)$ eventually have **one common trace on the whole interval through $a$**. To see this, start at a small stage containing $a$ and $A$, then chain the maxima equalities. They apply to all points through $a$ in $X_d$, even those not yet present. Chaining between any two small indices is again an internal induction.

This has two consequences.

**Bounded images.** Let $f$ be any definable partial function with bounded domain, allowing parameters and predicates from the calculus. Suppose its image is unbounded. On a bounded interval containing the domain consider the rows

$$
A(x,y)=[y\in\operatorname{dom} f\ \land\ x\le f(y)].
$$

Every sufficiently late row at a maximum is nonempty, and they have the same trace. Any point in that trace gives a value above cofinally many maxima, impossible.

**Bounded families of subsets.** Fix $a$. Suppose the points $z$ with $E$-column supported below $a$ are unbounded. Let $f(x)$ be the first such $z$ at or above $x$. It exists by the least-point property. Apply the trace conclusion to $A(x,y)=E(y,f(x))$ through $a$. The late values $f(r_i)$ then have identical columns by the support bound, hence are equal by extensionality. This contradicts $f(r_i)\ge r_i$.

Read $x\in y$ as $E(x,y)$. Each set is bounded because the matrix is triangular. Every bounded definable class is a set by prefix saving. This gives the empty set, pairing, union, and Separation. For union, all grandchildren of a point lie below it. For a subset of a set coded by $a$, all members lie below $a$, so the second bound gives a bounded region containing every subset code. Prefix saving therefore gives Power Set. Bounded images and prefix saving give Replacement. The least element of a nonempty set has no member in that set, giving Foundation. Taking least elements gives Choice. These deductions work also for Separation and Replacement with the extra matrix predicates, for each ordinary formula.

The predecessors of $h$ form a set $J$ with a first point, no last point, and a least point in every nonempty subset. This yields Infinity. One can use the well-order collapse on a set, proved by well-founded recursion and Replacement without assuming Infinity, to get a nonzero limit ordinal. For the interval test, every nonfirst point of $J$ also has an immediate predecessor. Thus internally $J$ has order type $\omega$. The actual labels in $J$ form an initial segment of the integers of $M^*$ containing $K$.

**Representing the probes.** The interval $S=(h,b)$ of $X$ is a set. For any internal $z\subseteq S$, use the bit $L_v(x\mapsto E(x,z))$. As a predicate of $z$ this belongs to the calculus by projecting $E$. Separate it on $\mathcal P(S)$ to obtain an internal set $U_v$. Finite Boolean identities follow by reading the answers at a common late small round. A singleton has value zero by freshness. Thus these are internal nonprincipal ultrafilters.

Every internal matrix on $S^2$ is the restriction of a relation in $\mathcal R$, by the pairing calculation. For each row the $U_v$ answer is its projected value, since all samples lie in $S$. For the next reduction the set of success indices is again an internal set by Separation. For example the inner projection on the second axis is a column of repeated answers indexed by the first coordinate. Its outer projection on the first axis reads the ultrafilter value of that very column on $S$. Interchange therefore holds on the cut by the two nested matrix projections in the test. Therefore the internal universe satisfies the hypotheses of §3 and is a model of $T_G$.

A useful check is the order matrix $A(x,y)=[x<y]$. Nothing requires a probe to commute with itself. In fact, for any genuine internal nonprincipal ultrafilter a partition matrix as in §3 witnesses failure of self-commutation. The two different rounds used by the two projections are essential.

## 7. The arithmetic reversal

Producing a model of $T_G$ alone would not prove arithmetic soundness. Two further details matter. Proofs seen by $M$ can have nonstandard length, and a halting history inside the recovered universe could have nonstandard length even when $M$ is standard. This section treats the two issues separately.

### 7.1 A bounded-cost truth check

Use a relational first-order Hilbert calculus for set theory with equality, without function symbols. Use Boolean connectives and existential quantification as primitives, with the usual equivalent universal rules. Axioms of a scheme may be taken with free parameters. Proof conversions to these conventions and the expansion of abbreviations are primitive recursive. In particular all sizes for a proof coming from $M$ are small in $M^*$. Use a standard coding with proofs presented as explicit lists of formulas and an axiom-instance witness where needed.

Here are details of the truth check for such proofs. They explain how much induction on expressions is legitimate in the external cut. Compile formulas to unary predicates of assignment stacks by the matrix instructions in §5, working **internally in $M^*$**. Start with an ordered list covering the variables of the proof. At a binder push the new value in front of the old environment, using the nearest occurrence for lookup. Use $0$ as the terminal tail of a newly constructed stack. A stack is also allowed to be any chain with the required single-valued head and tail decodings. Values farther down than the list are irrelevant.

For a size bound $m$ on the proof in $M$, all matrix depths, list lengths and compilation costs are bounded by primitive recursive functions of $m$. For example, each lookup needs at most the whole list length in compositions, and each logical connective adds a fixed number of matrix instructions beyond its children. Palette restrictions are inserted to align levels. No formula truth predicate is added to the certificate.

The following bookkeeping gives the local truth clauses even for internally long formulas.

1. **Uniform room.** Use a small stage $q$ larger than the compilation bounds. If inputs are in $X_j$ for small $j\ge q$, any one product test has a successful intermediate by $j+1$, and any proposed intermediate from the cut makes the product true if both factors hold. A fixed block of instructions costs at most a fixed additional number of rounds along a branch. The bound holds simultaneously for every instruction in every compiled expression, since the first-witness rule ranges over the full palette. Pointwise Boolean operations are exact.
2. **Stacks.** A tuple of internally bounded length $l\in K$ with entries in a single $X_j$ can be stacked by $j+c_0(l+1)$, increasing $c_0$ if necessary. The same bound applies to the list of all intermediate codes. For an internal implementation take the first code with the required two decodings in the next allowed stage. The uniform one-pair assertion holds on *every* such stage in the cut. If this internal iteration ever failed within the budget, its first failure would contradict the one-pair assertion at a small stage. For lookup, a successful composed path can be unpacked one product at a time. Every step has an early witness, and functionality of the two decoders forces the endpoint of the designated path. Conversely a valid path makes each required product true. All intermediate nodes of a lookup from an early stack are present within a small common bound. This proves the atomic clause, including for nonstandard lookup lengths.
3. **Quantifiers.** A positive existential test on a stack gives an extended stack with the specified tail and a defined head, within a fixed additional number of rounds by the product and domain tests. Conversely any head from the cut can be pushed and its successful child test suffices. Negation gives the universal clause. All statements about an internally indexed family of stacks here concern stacks whose whole lists lie within one small stage. These suffice throughout.
4. **Invariance under changes of presentation.** If two occurrences of the same subformula, possibly after a free-variable substitution or a bound-variable renaming, disagree on corresponding assignments, follow the disagreement down their internal parse trees. At a connective choose a disagreeing child. At an existential take the successful extended stack from one side and push the same head on the other. The negative side must remain negative under that extension. At a universal use the dual rule. Variable correspondence is preserved by capture-free substitution. Each step uses only the preceding bounded searches. At an atom the lookups agree, a contradiction.

For precision, the last descent is an internal finite algorithm, with smallest available witnesses and a failure flag, run in $M^*$. It need not be a well-founded descent externally. From an initial common stage $j\ge q$, a bound of the form $j+(m'+1)^2(c_0+c_1+1)$ suffices for $m'$ steps with lists of length at most $m'$, taking $m'$ above all expanded syntactic lengths and $c_1$ above the fixed instruction block lengths. One can restart with a larger primitive recursive bound to include restacking at each step. If the algorithm flags failure, the first flagged local step has all its data in this same small window and violates one of the clauses just proved. If it runs to completion it encounters the atomic contradiction. The existence of a first flagged step and the length bound use internal PA induction, never induction on the external cut.

Consequently a failed conclusion of an internally coded proof from $M$ can be traced to a failed nonlogical axiom. Trace a false line backwards through the proof, choosing a false premise at modus ponens and using a counterexample at generalization. Instantiation is sound by item 4, as are the substitution axioms for equality. Use propositional axiom schemes of fixed shape. Restack an assignment when necessary. The trace uses at most the internal number of lines, with all costs still bounded by a small primitive recursive function of the proof size and initial stage. A closed universal prefix can be stripped by the same procedure.

Fixed axioms hold by §6. For a possibly nonstandard Separation instance freeze the parameters in the failed assignment. Its matrix formula now defines an **ordinary unary predicate** in $\mathcal R$. For Replacement use the corresponding binary predicate. To see this, impose the frozen entries at their lookup paths by intersecting their tests and take the relational image on the free entries. This is an internally bounded matrix construction. Point stripes for the whole frozen list are available at one small stage. Require each slot to have a defined lookup and the stack to have the specified length of defined tails. A positive image has an early stack by the product tests. A requested assignment can be encoded by the stacking bound. Item 4 identifies all its occurrences. Hence the surrounding fixed axiom template is true by the expanded Separation or Replacement of §6. This rules out the last possible source of a false line. In the sparse case it already proves $M\models\operatorname{Con}(T_G)$.

### 7.2 Reading an actual computation

Now take the interval version. Suppose $M$ has a $T_G$ proof of a halt at input $a$ but no such halt. Use the universal register machine convention. For definiteness, the fixed program has increment, conditional decrement with a zero branch, and halt. Its state and number of registers are fixed, with the program to be simulated included in its input. Formal elementary set theory converts this proof to one asserting that on **any** set ordered like $\omega$, starting at the point in position $a$, a correctly labeled halting history exists. The history has a final time and a common bound for the registers, both in the order. Use one binary relation of times and values per register, and one unary predicate of times per state. The verification after these data are supplied uses only the two bounded intervals, order, equality, the initial point, successor and the listed relations. This is the usual transport of a finite computation along the order isomorphism. The proof transformation is uniform. Position $a$ may be written by nesting the predecessor test $a$ times from the initial point, so only this part of the conclusion needs a size depending on the input.

Instantiate the conclusion on $J$ and its internal order relation. The point with label $a$ lies there. Its position test succeeds even for nonstandard $a\in M$: the labels from $0$ through $a$ are present by stage $a+1$, and a failure along the asserted successor chain could be traced using these very labels down to zero by the bounded check above. Thus the history conclusion holds. After fixing its initial point the assertion about the history is a standard formula, so this supplies actual elements of $X$ for the history and all its bounds.

If the time and register bounds appear by a small stage $j$, **all integers of $M^*$ up to those bounds** are in $X_j$. This is the interval rule. The tables of times, values and states are restrictions of actual internal matrices by §5. On those intervals their elementary verification is therefore a bounded check in $M^*$ with exactly the same answers. This gives a coded halting run in $M^*$, contradicting elementarity of $M\preceq M^*$. This step does not infer arithmetic soundness just from a model of set theory.

The argument works for every model $M$ of PA satisfying the finite principle. First-order completeness now gives the proposed implication over PA. This is a semantic proof of formal provability. The internal compilation and counterexample traces above are the parts that require special care in a formalization.


## 8. Two checks on the claimed strength

### A numerical bound in the sparse case

In §4 omit filling the prefix below $h$, adding just a point larger than the current maximum below $h$. The total number of points has a primitive recursive bound. For example, with $g=|V(G)|$ and current size bound $s$, put

$$
C_0=s+4,\qquad C_{k+1}=8(C_k+s+2g+4)^2,\qquad C=C_d.
$$

This bounds the number of true matrices of depth at most $d$ using the $s$ point constants, including inherited ones. Start at $s_0=3$ and take

$$
s_{j+1}=s_j+(C^2+C+2)(s_j+1)^2+g+3
$$

with $C$ recomputed at $s=s_j$. This covers all pair witnesses, difference witnesses, saved rows, probes, the next low point and the next maximum. Use $s_{2d}$ as the bound on $N$.

PA verifies a generator of $T_G$ proofs of these *bounded* numeral instances as in §4. A failure of one bounded instance would give a $T_G$ proof of its negation by evaluation of a primitive recursive predicate, uniformly verifiable in PA. Thus $\operatorname{Con}(T_G)$ gives all the bounded instances over PA. The bounded test implies the unbounded sparse version, whose converse consistency implication was proved in §7.1. The bound is a bound on the size of a sufficient certificate, not on every certificate.

### Growth for the interval test

Let $f$ be computed by a deterministic register program whose totality is proved in $T_G$. Suppose at arbitrarily large depths $d$ there are passing interval certificates with $N\le f(d)$. Take an elementary extension of standard arithmetic with such an infinite $d$ and certificate. Equivalently use compactness with the displayed failure and the conditions $d>n$ for all standard $n$.

Write $l=\lceil\log_2 d\rceil+2$. Use the cut consisting of integers bounded by $l^k$ for some standard positive $k$. All these bounds are below $d$. For §§5–6 only closure under ordinary fixed finite costs and sums is needed. All formulas in this growth argument are standard, so the nonstandard proof compilation of §7.1 is unnecessary.

There is a small but important issue. The depth $d$ itself must be an **available label** in the recovered set $J$. The interval rule supplies $0,\ldots,d$ by round $d$, but that round is outside the cut. To bring the point in earlier, form the Boolean $d$th power of the strict order matrix by a balanced product tree of height at most $\lceil\log_2 d\rceil$. For $u,v\le d$ its entries are $[v-u\ge d]$ with the equivalent interpretation $[v\ge u+d]$. This follows by internal induction on the balanced tree, since every search domain used contains all integers through $d$. No increasing path can use a point outside its endpoints. Align shallower subtrees by restriction. The least successful intermediate from $0$ for the product of this matrix with the all-ones matrix is exactly $d$. The first-witness check therefore brings label $d$ into $X_{l+1}$.

The recovered structure satisfies $T_G$. Apply the standard totality theorem to the label $d$ of its $\omega$-order $J$. Read the bounded history as in §7.2. In the ambient elementary extension the output of the deterministic program on $d$ is a label below $N$. This contradicts $N\le f(d)$. Thus, if all depths pass, the minimum $N$ eventually strictly exceeds $f(d)$.

## 9. Two attempts that stay weak

### More Boolean combinations of the original questions

Here is why I moved away from simply asking the tournament construction to answer more questions. Say a partial gate is $t$-local if on any $t$ or fewer inputs in its domain one coordinate agrees simultaneously with all answers. Suppose we want $t\ge 3$ and want the gate defined on **all** Boolean combinations of at most $m$ initial inputs, including repetitions. The initial inputs may be all the rows and columns of its own witness to failure of self-commutation.

Take a tournament where any $tm$ vertices have a common out-neighbor. For each bit vector constant on the common out-neighborhood of some set of at most $m$ vertices return that constant. This is unambiguous and $t$-local by taking the union of the witnessing sets of vertices. The row of a vertex is constantly one on its out-neighborhood, the column constantly zero there. Any Boolean combination involving up to $m$ of these rows and columns therefore has a defined answer. The whole tournament matrix still gives opposite answers under the two evaluation orders.

If a partial gate has arity $a$ and another is $(a+1)$-local, they commute whenever both orders are defined. The coordinate matching the $a$ rows and the vector of column results witnesses the equality. Increasing the locality parameter successively thus gives arbitrarily long cliques of such partial gates under this weak commutation convention. The familiar tournament union bound $\binom nk(1-2^{-k})^{n-k}<1$ with $k=tm$ gives a primitive recursive size bound [5]. For example $n=16^k$ suffices. This covers arbitrary bounded leaf count in Boolean formulas built from the specified initial data. It says nothing about all possible stronger ways of generating new tests.

### Losing the order of evaluation

If both successive projections in the interchange check are replaced by lookups at one and the same round, the two sides are literally the same matrix entry. The graph then makes no difference at all. With the other rules unchanged this is the edgeless theorem. In the actual rule the inner projection happens one round later, when a point selected by the outer projection has already arrived. This is where the difference between the two evaluation orders enters.

## 10. What the result would and would not explain

The graph dependence is entirely in a genuine interchange identity. In particular, requiring the swaps along a five-cycle costs two measurables even though no three probes are required to commute pairwise.

The finite rules have another source of strength. They let the computation construct its own data by saving rows, supply witnesses on schedule, and prevent a large family of different rows with bounded support from escaping every bound. The edgeless case already has ZFC strength. There is no claim that arbitrary partial Boolean gates with the interchange law alone suffice, or that a canonical table of each size has been obtained. The proof gives a natural place to try weakening the background rules. The stable-prefix condition is used only for bounded images and bounded families of subsets.

There is a useful finite monotonicity check. A graph homomorphism $G\to H$ lets one pull any passing $H$-certificate back to $G$ at the very same size and depth. Give a vertex the probes of its image. Every generated matrix is still among the old ones, and each requested interchange was already checked. For example, any bipartite graph with at least one edge and a single edge have the same minimum certificate size at each depth, since there are homomorphisms both ways. The proof of arithmetic equivalence for graphs with equal chromatic number does not in general imply equality of these sizes.

The algebraic test for an individual board has no formulas of set theory or proof codes as inputs. Nevertheless the matrix calculus can implement logic. The price of the current construction is explicit enough to evaluate separately from the graph law.

## References and scope

1. Thomas Jech, [*Set Theory*, chapter 10, Measurable Cardinals](https://fa.ewi.tudelft.nl/~hart/37/onderwijs/set_theory/Jech/10-measurable_cardinals.pdf), especially the partition argument around Lemma 10.2.
2. Gabriel Goldberg, [*On products of ultrafilters*](https://math.berkeley.edu/~goldberg/Papers/OnProductsOfUltrafilters.pdf), especially Definition 1.4 on the two orders of tensor product. The harder equivalences about products in this paper are not needed here.
3. Thomas Jech, [*Set Theory*, chapter 13, Constructible Sets](https://fa.ewi.tudelft.nl/~hart/37/onderwijs/set_theory/Jech/13-constructible_sets.pdf), Theorem 13.22 and Lemma 13.23 on relative constructibility.
4. Harvey Friedman, [*Finite functions and the necessary use of large cardinals*](https://annals.math.princeton.edu/articles/13028), especially §5 on passing from finite configurations to an interpretation of set theory. This is related background. No consistency lower bound from that paper is used in the proof here.
5. Linyuan Lu, [*Probabilistic Methods in Combinatorics*, lecture on the basic method](https://people.math.sc.edu/lu/probmethod/probmethod1.pdf), Schütte’s tournament problem and the Erdős bound. Reverse every arrow to exchange common in-neighbors and common out-neighbors.

The equivalences and finite test here are a research argument developed for this question. The references supply background and ingredients. They do not independently verify the proposed results. The proposed PA equivalences depend in particular on the uniformity arguments of §§4 and 7. A formal proof checker has not been run.

