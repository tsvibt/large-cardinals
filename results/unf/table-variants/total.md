> **Provenance.** Imported 2026-12-31. Source: branch cardinals/unf-variants, commit a87919a0b174, path jobs/2026-12-29-unf-variants/total.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 6 links remapped. Not peer reviewed.

# Unique normal forms in a total left-distributive table

Paper proposal. All implications between finite statements below use PA. The upper bound uses the project's complete-tree construction. No Lean verification.

## The short statement

Use a finite table with an element $e$ and left multiplication $L_x$ satisfying

$$
e*x=x,\quad x*e=e,\quad x*(y*z)=(x*y)*(x*z).
$$

Require $x\le y\iff L_x^2(y)=e$ to be a total preorder. Write $\delta x$ for the level of $x$, $\infty=\delta e$, and $x(\delta y)=\delta(x*y)$.

On the levels below $\infty$, undo any strict move $i\mapsto x(i)$. Call a level with no undo a root.

**For every $n$, can one arrange unique normal forms, at least $n$ roots, and**

$$
\forall b<d\text{ consecutive roots }\quad
\forall a<b\quad\exists x\quad \delta x=a,\qquad x(b)<d\ ?
$$

Here $a$ runs over all ordinary levels. The value $x(b)$ is automatically strictly above $b$. The exponent two is essential to the following translation. This is a parallel principle to [UNF][N], in the language of [F][F]. Two strengthenings below imply UNF itself. The first adds only a filtration by congruences.

## What follows in a finite table

Here is the finite action argument from [the lower audit, L1][L], specialized to exponent two. Set $U_x=L_x^2$. All the maps in use are endomorphisms preserving $e$. Thus $DU_x=U_{Dx}D$. Reflexivity gives $U_xx=e$ and hence $U_xL_x=L_{U_xx}U_x=U_x$. Then $U_x^2=U_x$. We have

$$
x\le y\iff U_xU_y=U_x,
$$

by commuting $U_x$ through $U_y$ in the forward direction and evaluating at $y$ in the reverse. The top is a singleton since $U_e$ is the identity. Endomorphisms preserve the preorder. If $x<y$, write $w=U_yx\ne e$. Since $U_yw=w$, we get $w<y$, and therefore $U_w=U_wU_y=U_yU_x$. Now $U_wx=e$ and $U_xw=U_xU_yx=U_xx=e$. Thus $w$ ties with $x$. For $Dx\ne e$ this gives $U_{Dy}Dx=Dw\ne e$. Consequently every such endomorphism acts strictly increasingly until saturation, hence extensively on the finite chain of levels.

On levels $U_x$ fixes everything below $\delta x$ and sends the rest to $\infty$. Thus $L_x$ fixes below $\delta x$, and whenever its finite range reaches the moved part it sends it strictly past its entire finite domain. Indeed $x(x(\delta x))=\infty$.

**Extracting the copying laws.** For every $x,A$ with $\delta x\le A$ and $x(A)<\infty$, take the label $(x,A)$ with action $x$ restricted through $A$. For $y(D)<A$ take

$$
(x,A)*(y,D)=(x*y,x(D)).
$$

Left distributivity gives $(x*y)(x(i))=x(y(i))$ and $\delta(x*y)=x(\delta y)$. Thus the product is eligible as a label and has exactly the required critical point, domain and target. On triples both row names agree by left distributivity, and the domain coordinates agree by the same square. Every undo is represented by some label. Use $A=b$ for supply.

This gives copying, confluence and label left distributivity. It supplies the finite hypotheses explicitly used in [the arithmetic argument, §1][A] and [the set interpretation, introduction and §1][S]. Any reliance on the latter paper's subsequent proposed bounds still requires verification of those proofs. I have not shown injectivity in the right argument or low-label fixation in this translation. Thus this argument alone does not identify the short statement with UNF.

## A strengthening by a filtration of congruences

Equip the table with a decreasing chain of congruences $\equiv_i$ indexed by ordinary levels. Require

$$
 x\equiv_i e\iff\delta x>i,
 \qquad
 x*y\equiv_{x(i)}x*z\iff y\equiv_i z\quad(x(i)<\infty).
$$

Equivalently, with the prescribed identity classes, each left translation induces an embedding from the quotient at $i$ to the quotient at $x(i)$ whenever the latter exists. These two requirements suffice for the full statement of UNF.

Take the previous labels $(y,D)$, with endpoint $B=y(D)$, and identify two with the same domain and endpoint when their rows agree modulo $\equiv_B$. Agreement modulo $\equiv_B$ implies equality of levels if either level is at most $B$, since the first $i\le B$ at which a row differs from $e$ detects that level. Applying this observation to products with a common right factor shows agreement of all point values whenever either output is at most $B$. Thus equivalent labels give exactly the same jump.

For the product $(x,A)*(y,D)$, changing the left row within its class gives congruent products at $x(A)$ and hence at the smaller endpoint $x(B)$. Changing the right row within its class gives congruent products at $x(B)$ by the forward transport of congruences. Conversely, if two products with this left row agree, the domains and endpoints of their right inputs agree by strict increase, and reflection of congruences gives equality of the right labels. If $B<\delta x$, we have $x\equiv_B e$ and so $x*y\equiv_B y$. All data through $B$ are fixed. This is low-label fixation. The quotient inherits the square and left distributivity. Consequently PA proves that the filtered statement implies UNF, without losing a root or a level.

## Another strengthening using distinguished rows

Say a row is active if $x(\delta x)<\infty$. Write $A_x$ for its last ordinary input with ordinary output, and $B_x=x(A_x)$. In the short question require a family $J$ of active rows witnessing the supply with $A_x=b$. For $x,y\in J$ with $B_y<A_x$ require

* $x*y\in J$ and $A_{x*y}=x(A_y)$,
* $y\mapsto x*y$ injective on these inputs, with $x*y=y$ if $B_y<\delta x$.

This implies UNF. Start with all roots. Close under adjoining required witnesses in $J$ for the points already present and the original consecutive roots, adjoining eligible products of retained rows, and adjoining row data and all evaluations on present points in domain. Inductively every added point has an undo path to an original root using retained rows. For a supply generator the critical point and domain were already present, and its target is an evaluation. For a product all three data are evaluations on earlier data. Strict evaluations supply undo steps, and fixed ones need none. Finiteness gives a closed subsystem. Full-table uniqueness guarantees uniqueness there, and the roots are exactly the old roots. Restrict to the present levels. All endpoint and critical data, squares, distributivity, injectivity and fixation persist.

## Upper bound for all three statements

Assume a Vopěnka cardinal. Use the positive-cell coloring $C$ and classes $E_i$ below the least such cardinal $\Delta$ from [Normal-forms §4][N]. For each desired length choose distinct colors for the proposed roots. Every $E_i$ meets each cell unboundedly. Old levels lie in $E_{i+1}$ when embeddings preserving $C,E_0,\ldots,E_i$ are requested. One can add a fixed background predicate to all the requests, including the definition of the $E_i$. We will use this to make the tree computations absolute.

### The complete trees used in the proof

The input from [the upper audit, U1–U2][U] is the hierarchy $F_s$ of complete trees at ordinal width $s$. Here are the properties used and the specific rank-embedding specialization.

* A tree has a mask, a subset of $s$ enumerated increasingly by $a$ with domain of length $r$. Continue $a$ by the marker $s$ on inputs from $r$ through $s$. The identity $e$ has full mask. A proper tree $x$ has $r<s$ and first move $c=d(x)$, with $d(e)=s$. It has a child rule $C_x:F_r\to F_s$ preserving product and identity, with all its children below it in the well-founded tree order. The product is $x*y=C_x(R_r y)$, where $R_t$ restricts to width $t$. The action satisfies $d(x*y)=a(d(y))$.
* Restriction intersects masks with the shorter width and is a homomorphism. If $R_t x$ is proper and $q=\operatorname{otp}(\operatorname{mask}(x)\cap t)$, then $C_{R_t x}(R_q u)=R_t C_x(u)$ for $u\in F_r$. Raw trees pad unchanged into larger widths, preserving product and restricting back to themselves. The canonical cut $P_i$ has mask $[0,i)$ and its child rule is padding. At width $i$ use $P_i=e$. Thus $P_i*y$ is restriction to $i$ followed by padding.
* Finite subsets generate finite subalgebras. At a proper left factor of length $r$ only the finitely generated algebra of restrictions to $r$ matters, finite by width induction. Every product with that left factor is one of the corresponding finitely many children. Follow these edges from the generators, stopping at $e$. Tree rank descends, so finite branching gives finiteness. This is the local finiteness argument of U1.

We can code all complete tree sets, operations, restrictions, and any auxiliary subfamilies used below, for widths less than $\Delta$, as a single tagged predicate on $V_\Delta$. Inaccessibility and the size argument of U2 ensure that each object at an individual width lies in $V_\Delta$. Require all the chosen rank embeddings to preserve this predicate. Choose the original source rank high enough to contain all objects through width $b+1$ before taking an embedding at mark $b$. By the tagged predicate their images are the corresponding actual objects through width $j(b)+1$. For auxiliary predicates depending on $E_i$, include their tags in the next extendibility request after $E_i$ has been defined. There is no self-reference. At a fixed finite stage the needed tags can be coded separately. At an inaccessible $c$, $F_c=\bigcup_{u<c}F_u\subset V_c$ by the bounded-tree argument in U2.

### The subalgebra needed for coloring and the exponent

For a fixed unary predicate $Q$ on ordinals below $\Delta$, define $T_s(Q)\subseteq F_s$ by recursion on width and then on tree rank at a width. Include $e$. For a proper tree of length $r$, action $a$ and first move $c$, require

$$
r\le a(c),\qquad Q(i)\leftrightarrow Q(a(i))\quad(i<r),\qquad
C_x(P_i^r)=P_{a(i)}^s\quad(i<r),\qquad
C_x[T_r(Q)]\subseteq T_s(Q).
$$

A superscript denotes the ambient width. To obtain the filtered statement add, for all $i<r$ and $u,v\in F_r$, the test

$$
 R_{a(i)+1} C_x(u)=R_{a(i)+1} C_x(v)
 \iff R_{i+1} u=R_{i+1} v.
$$

Apply this construction separately to each color cell and each $E_i$. The separate conditions allow later stages to discard individual predicates without any monotonicity assumption on the recursive definition.

Padding preserves membership by induction on child rank, since the proper length and child rule are unchanged and cuts below the old width pad to cuts. Restrictions preserve membership as well. Use induction on width and child rank. For $R_t x$ proper, the new length is $q\le r$. The jump and predicate conditions survive truncation. For $i<q$ restrict the cut equation, using $R_q P_i^r=P_i^q$. For $u\in T_q(Q)$ pad $u$ to $T_r(Q)$ and use $C_{R_t x}(u)=R_t C_x(u)$ and the induction on children. For the extra test, take any $u,v\in F_q$, pad them to $F_r$, and use $a(i)+1\le t$ for $i<q$. Restricting the outputs to $a(i)+1$ therefore gives exactly the original comparison, and the input restrictions to $i+1$ are unchanged. The case $R_t x=e$ is immediate. Canonical cuts lie in these families since their rule pads. The product rule now gives closure. In particular

$$
x*P_i=P_{x(i)},\qquad P_s=e
$$

at width $s$, including saturation. On such a subalgebra $L_x^2(y)=e$ iff $d(x)\le d(y)$. Indeed the level action fixes below $d(x)$ and saturates after two steps from there on, and only $e$ has marker level.

### The generating trees

For the chosen embedding $j$ at $b$, set $B=j(b)$ and use the U2 row of length $b+1$, mask $j\,''(b+1)$ at width $B+1$, with rule $u\mapsto j(u)$ on $F_{b+1}$. Its first move is $c=\operatorname{crit}(j)$, and $j(c)>b$. Here U2 only needs the elementary action on the actual complete hierarchy, supplied by the predicate above. There is no ultrapower closure requirement in this use.

For clarity, for each $t\le B+1$ put $q_t=\operatorname{otp}(j\,''(b+1)\cap t)$. Then $t\le j(q_t)$. For $t\le c$ take the identity. Otherwise $q_t<t$, since either $t\le j(c)$ and $q_t=c$, or $t>j(c)>b$ and $q_t\le b+1\le j(c)$. The latter inequality gives strictness in that case. Use mask $j\,''q_t$ and rule $u\mapsto R_t j(u)$ on $F_{q_t}$. The critical orbit saturates in at most two steps. This rule preserves products and identity. At inputs $j(i)<t$ its child acts by $j(u(i))$ clipped at $t$, and the first move of the child is $j(d(u))$ clipped at $t$. Its mask intersects $j\,''q_t$ in exactly the direct image of the child input mask. For $v<t$ we have

$$
R_v R_t j(u)=R_v R_{j(q_v)}j(u)=R_v j(R_{q_v}u).
$$

Thus the shorter rule is the required restriction, including the full-prefix case $v\le c$ since $F_v\subset V_c$ there. When $c<t\le j(c)$ the rule is raw padding since $F_c\subset V_c$. This verifies the U1 legality tests by induction on $t$. The child codes form a set and are already well-founded. At full width this tree belongs to every currently required $T_{B+1}(Q)$ by preservation of $Q$, the cuts and the tagged $T$-families. The extra test holds because $R_{j(i)+1}j(u)=j(R_{i+1}u)$ and $j$ is injective. Pad it to any larger working width.

### Finitely many stages and the cutoff

Start with $e$ and a cut at the first proposed root. At every later working root $b$ above all old widths add $P_b$ and one such generator for **each** older ordinary level, using that level as critical point. At the last root add only its cut. Choose roots in $E_n$ of distinct colors as in [Normal-forms §4][N]. All widths and all generated elements are below $\Delta$ by the finite-generation assertion. At each step all ordinary levels continue to lie in each retained $E_i$, by the action identity for $d(x*y)$, generator critical points, and predicate preservation.

Every ordinary level $i$ of the current algebra has its cut $P_i$ present. This holds for generators since their levels were previously present or supplied as cuts. For products it follows from $x*P_i=P_{x(i)}$. Consequently no new level below $b$ appears. Indeed $R_b$ fixes every old tree, sends $P_b$ to $e$, and sends every new embedding generator to the cut at its critical point, already present. It is a homomorphism and keeps every critical point below $b$ unchanged. Thus the supply extends to every level required in the final algebra. The next root was chosen above all outputs of that stage.

By induction on generation, every ordinary level has an undo path to a chosen root. A generator level was chosen or already present. A product level $x(d(y))<\infty$ is either $d(y)$ or admits the indicated undo. Colors are preserved along every such edge, so distinct chosen roots cannot be connected. No chosen root can have an undo since it would then lead to a smaller chosen root of its own color. This proves uniqueness and the short question.

### The filtration

At each ordinary level $i$ of the generated table use the kernel of $R_{i+1}$, taking the successor of the actual ordinal $i$ before renumbering. The witnessing width need not be a level of the finite table. These are congruences by U1 and decrease by coherence of restrictions. A tree restricts to $e$ precisely if its first move is above $i$. When $x(i)$ is ordinary and $x$ proper, apply the extra test to $u=R_r y$ and $v=R_r z$. Since $i+1\le r$, their restrictions at $i+1$ are the original restrictions. This proves the required equivalence. For $x=e$ it is automatic. The finite table with these congruences therefore witnesses the filtered statement.

### The distinguished rows

For the strengthening take the closure of the embedding generators under eligible products in the finite table. Keep the following invariant. Each of these rows comes from an actual embedding $j$ acting on the hierarchy through its true source width $A+1$, with true mask ending at $B=j(A)$, and both $A,B$ occur as ordinary levels. Thus $A$ is its last finite input on the finite table. For generators, $A$ is the current cut level and $B$ is its image.

When $B_y<A_x$, the entire raw tree for $y$ belongs to $V_{A_x}$ by inaccessibility. It restricts unchanged at width $A_x+1$. Therefore $x*y=j_x(y)$ literally. In particular it is injective on these inputs and fixes trees with $B_y<\operatorname{crit}(j_x)$. The new mask has length $j_x(A_y)+1$ with final value $j_x(B_y)$ by elementarity. Both are visible as levels in the sense that $j_x(A_y)$ and $j_x(B_y)$ are evaluations on ordinary levels. The new critical point, domain and target are inaccessible, as for the original generators.

To justify continued use of elementary images, it suffices to carry the generating embeddings restricted to the ranks $V_{A+\omega}\to V_{B+\omega}$ together with their action on the smaller tree hierarchy. The tree codes through width $A+1$ fit by using finite sequences coded by finite graphs and the inaccessibility argument of U2. Alternatively choose a background function $h$ with $h(A)>A+\omega$ large enough for all the required hierarchy data at $A+1$, and $h(A)<\kappa$ whenever $A<\kappa$ and $\kappa$ is inaccessible. Such bounds follow from U2, taking least sufficient heights for the complete hierarchy and its basic operations, whose definitions are independent of the colors. Include the graph of $h$ as a background predicate. Restrict generators to $V_{h(A)}\to V_{h(B)}$ after choosing a sufficiently high source. The data verifying the embedding and its tree action for a right argument $y$ fit below $A_x$ whenever $B_y<A_x$. Taking their image gives the same property for the copied row, exactly as in [Normal-forms §4][N]. The $T$-families are needed only for the original generators since the entire table is already closed in each retained family.

This proves the strengthened upper bound on paper. The main unresolved comparison is whether the short question alone recovers UNF, or conversely follows from UNF.

## A version using only the table and the order of its levels

One can also recover the filtration from the table at the price of doubling the levels. Require the ordinary levels to occur in consecutive pairs $i,i'$ in that order. Call the first of each pair even. Use only even levels for the undo graph, roots, and the supply question. Require the following.

1. Every finite image of an even level is even. If $x(i')$ is finite then $x(i')=x(i)'$.
2. There is a unique row $p_i$ of level $i'$, and $p_i(i')=\infty$. Write $y\equiv_i z$ for $L_{p_i}^2 y=L_{p_i}^2 z$.
3. For $x(i)$ finite, require $x*y\equiv_{x(i)}x*z\Rightarrow y\equiv_i z$.

These kernels are congruences, their identity classes have the prescribed form, and they decrease by $U_v U_w=U_v$ for $v\le w$. Forward transport follows from $L_x U_{p_i}=U_{x*p_i}L_x$. Indeed the row $x*p_i$ is either $p_{x(i)}$ or the identity $e$. In the latter case equal inputs modulo $\equiv_i$ give literally equal outputs. Thus the filtration proof applies to pairs $(y,D)$ with $\delta y$ and $D$ even. Products stay in this family. Any strict move between even levels comes from an even row because an odd row fixes below its own level and saturates thereafter. Thus the paired statement implies UNF.

Here is the upper bound using the same hierarchy. Work at ambient width $\Delta$. Add the hereditary test $a(i+1)=a(i)+1$ whenever $i$ is inaccessible and $i+1<r$. It survives restriction and padding, holds for cuts and for the generating embeddings, and thus holds in the generated subalgebra. Also close under the unary operation at width $s$

$$
D_s(x)=
\begin{cases}
P_{d(x)+1}^s & d(x)\text{ inaccessible and }d(x)+1<s,\\
e & \text{otherwise}.
\end{cases}
$$

Restrictions commute with this operation, including the case when the new cut restricts to the identity. The extra operation still gives local finiteness. Induct on width as in U1. From a proper node $x$ of length $r$, product edges $x\to x*y$ still branch finitely by restricting the generated algebra to $r$, and there is at most one extra edge $x\to D_s(x)$. Stop at $e$. Infinite reachability from finitely many generators would give an infinite simple path by taking shortest paths and using finite branching. Product edges descend in tree rank. After a new cut $P_{c+1}$, the next edge on such a path must be a product, yielding a tree padded from width $c+1$. Further product edges stay at that width by padding. Thus the next extra edge must give $P_{d+1}$ for $d\le c$, and equality is excluded by simplicity. An infinite path would require infinitely many strictly decreasing ordinals. This proves finiteness.

At each working root $b$ request the embedding generators for the previously present even levels only. Ordinary levels at any stage are inaccessible ordinals and their immediate successors, with both members of every pair present. To prove this, the extra operation supplies a successor cut for every inaccessible level. A successor level first arising from an ordinary product $x*y$ with $d(y)=i+1$ has the visible predecessor $x(i)$ by the hereditary test and the presence of $i$. Finite images of inaccessibles stay inaccessible by the retained predicate $E_0$. Successor rows are canonical cuts by induction on generation, since a product of successor level has a canonical cut as right operand and $x*P_i=P_{x(i)}$. The same reasoning shows that all even levels have their cuts present and still lie in the currently retained $E_j$. The extra operation only produces cuts of odd level or $e$, so the previous induction giving paths for the even levels and the color argument go through unchanged. The cutoff proof with $R_b$ is unchanged by commutation with $D$, since $b$ is inaccessible.

At each even level represented by the actual ordinal $i$, the kernel of $U_{p_i}$ is now precisely the kernel of $R_{i+1}$. Therefore the same hereditary extra test as for the filtered statement gives requirement 3. This construction distinguishes the successor ordinal $i+1$ from the next visible inaccessible ordinal. Substituting the next level of the original undoubled table for $i+1$ has no justification here.

[F]: ../../f/full-domain-triples/README.md
[U]: ../../f/full-domain-triples/reports/F-upper-bound-audit.md
[L]: ../../f/full-domain-triples/reports/F-lower-bound-audit.md
[N]: ../copying-jumps/Normal-forms.md
[A]: ../copying-jumps/UNF-reflection.md
[S]: ../copying-jumps/UNF-sets.md
