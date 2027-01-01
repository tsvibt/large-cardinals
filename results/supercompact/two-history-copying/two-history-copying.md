> **Provenance.** Imported 2026-12-31. Source: branch cardinals/two-history-copying, commit ca70cfa997c5, path jobs/2026-12-27-two-history-copying/two-history-copying.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 6 links remapped, one working word changed. Not peer reviewed.

# Two histories of one copied graph

Supercompactness project · 26 December 2026 · Research draft

[Criteria](../../../method/criteria.md) · [Copy trees, especially §6](../finite-operations/supercompact-copy-trees.md) · [Earlier ordinal shifts, §§4–6](../finite-operations/supercompact-lift-tables.md)

**Yes to both questions in the copy-tree note, in the same relative-consistency sense as its §5.** One source graph and one pair of copiers suffice. With exactly the same one-point tree, the second history can distinguish $AB$ from $BA$ and can carry arbitrarily many independent bits. In a specified family the number of different tables through length $n$ is $\exp(\Theta(n^{1/3}))$. This estimate is for that family, with no proposed universal upper bound.

There is a sharp difference between the two inputs of a table. In the construction, on an entire initial segment, the point-supplying words $ABBA$ and $BABA$ are interchangeable. As graph-supplying words they can be distinguished. Letting copies themselves supply the points breaks the identity already at depth one. There is an exact finite rule for the order information recovered at every depth.

The finite results have ordinary proofs. I would redirect the independence search away from this family of ordinal actions. Section 6 identifies the hypothesis responsible for the loss of order, and a test for getting outside it.

## 1. The experiment and a small example

Use the conventions of the copy-tree note. Inside a common transitive target let $G_A,G_B$ act on $V_{\delta+\omega}$ there, with $G_i(\delta)=\delta$. More precisely each is elementary into a transitive model contained in this rank, without a surjectivity requirement. Let $B_i=G_i|V_\delta$. Put $G_{iw}=G_i\circ G_w$ and let the empty word act as the identity. In this notation **the rightmost letter acts first** on a point. Observe
$$
 C_{\alpha,i}(u,v)=[\,G_u(B_i)(G_v(\alpha))>G_v(\alpha)\,],\qquad
 D_\alpha(u)=\{i:C_{\alpha,i}(u,\varnothing)=1\}.
$$
Brackets denote a bit. The point $\alpha$ has the same simple tree in the whole counting experiment,
$$
 D_\alpha(\varnothing)=\{A,B\},\qquad D_\alpha(u)=\varnothing\quad(u\ne\varnothing).
$$
Both original maps move it, and every nontrivially copied graph fixes it.

Consider pairs $(p,q)$ of nonnegative integers in lexicographic order, starting at $(0,0)$. The ordinary letters are
$$
 A(p,q)=(p,q+1),\qquad B(p,q)=(p+1,q).
$$
Thus $AB$ supplies $(1,0)$ and $BA$ supplies $(1,1)$. The copy of $A$ by the history $ABA$ increments the column starting at column 1 of row 1, acting nowhere else. Consequently
$$
 \boxed{C_{\alpha,A}(ABA,AB)=0,\qquad C_{\alpha,A}(ABA,BA)=1.}
$$
Using $BA$ as the graph history works on this grid too. The longer word $ABA$ keeps the distinction when we put many other coordinates into the same test point.

Here is the full arithmetic behind the example. Write a pair as $\omega p+q$. Its addition is
$$
 (p,q)+(r,s)=(p+r,\;s\ \text{if }r>0\ \text{else }q+s).
$$
Assign weights $w_A=1,w_B=\omega$ and sum in written order to get $w(u)$. For a graph copied at $a=w(u)$, with original weight $b=w_i$, its action on grid index $x$ is
$$
 I_{a,b}(x)=
 \begin{cases}
 x & x<a,\\
 a+b+z & x=a+z .
 \end{cases} \tag{1}
$$
The tail $z$ exists uniquely in the second case. The ordinal labeling of the grid in the embedding construction is not the identity. Section 4 proves that (1) holds there, including the part below $a$ where cancellation gives no information.

We also use a line with weights $w_A=P,w_B=Q$ for positive integers $P,Q$, and start at $z<\min(P,Q)$. On the line (1) gives the simple test
$$
 C_i(u,v)=[w(u)\le w(v)+z].
$$
It is independent of $i$. For example $(P,Q,z)=(2,3,1)$ accepts $u=AA,v=B$ with equality. Both the line and the grid have the displayed one-point tree.

## 2. How much can be observed at that same tree?

**Complete finite question.** Keep the one grid above, and choose any finite list of triples $(P,Q,z)$ as above. Compute the table by taking the logical OR of the grid answer and all the line answers, entry by entry. How many different tables $N(n)$ on $i\in\{A,B\}$ and $|u|,|v|\le n$ are possible? The list can be empty.

One can also state this as a bounded finite enumeration. For each line only the signs of $aP-bQ-z$ for $|a|,|b|\le n$ matter. A bound on integer parameters is given at the end of this section. The reason for OR is that an ordinal coding a finite tuple moves exactly when one of its entries moves. We will realize this operation on the actual observations.

**Theorem.** $\log N(n)=\Theta(n^{1/3})$. Every table being counted still gives the two boxed answers in §1, since on each line $w(ABA)-w(AB)=w(ABA)-w(BA)=P>z$.

### Independent bits

For $m$ desired bits set $c=m^2$, $M=c+1$. For $1\le i,j\le m$ define
$$
 a_i=c+Mi+i^2,\qquad b_i=a_i+i,\qquad
 Q_j=M+2j,\quad P_j=Q_j+1,\quad z_j=c-j^2 .
$$
These satisfy $0\le z_j<\min(P_j,Q_j)$. Test the $i$th bit with $C_A(A^{a_i},B^{b_i})$. The grid gives zero since the point has left row zero. The line with index $j$ gives one exactly at $i=j$, by
$$
 P_j a_i-Q_j b_i-z_j=(i-j)^2 .
$$
Include just the lines corresponding to desired ones. No graph or letter needs to change between the $2^m$ possible answers in the realization. Only the tuple chosen as the test ordinal changes. The longest word has length $m^3+2m^2+2m$.

For example, at $m=2$ the tests use $(a_i,b_i)=(10,11),(18,20)$ and the available lines are $(8,7,3),(10,9,0)$. Taking only the second line gives bits $0,1$. At $m=3$ there are eight patterns by length 51.

### Upper bound

For a table entry put $a=\#_A u-\#_A v$ and $b=\#_B v-\#_B u$. The line contribution is the disjunction of
$$
 aP-bQ\le z.
$$
When $a,b>0$ write $r_j=P_j/Q_j,\ \epsilon_j=z_j/Q_j\in[0,1)$ and $\rho=\min_j r_j$. The empty list is a separate case. Every lattice point with $b\ge\rho a$ is accepted. Every point with $b<\rho a-1$ is rejected. Only the strip
$$
 1\le a,b\le n,\qquad \rho a-1\le b<\rho a
$$
is undecided. Its rejected lattice points are an intersection with strict half planes $b<r_j a-\epsilon_j$. They are therefore exactly the lattice points in their convex hull. The strict inequalities persist in a finite convex combination.

The strip has area at most $n$, and its membership and the two outside regions change at only $O(n^2)$ breakpoints for $\rho$. [Bárány and Pach, *On the number of convex lattice polygons*](https://www.renyi.hu/~barany/cikkek/48.pdf) bound the number of lattice affine equivalence classes at area $s$ by $\exp(O(s^{1/3}))$. There are only $2n$ positive half-integer area values here. Given a representative polygon, choosing where three of its specified noncollinear vertices go gives at most $n^6$ placements. Empty sets, points and segments cost only polynomially many choices. This gives $\exp(O(n^{1/3}))$ possibilities in this quadrant.

For $a,b<0$ interchange the letters and use $(-b,-a)$ with the swapped weights. In opposite quadrants and on the axes the answer is forced by $0\le z<\min(P,Q)$. Multiplying the two upper bounds and adding the fixed grid gives the result. In particular arbitrary list length does not by itself account for the growth.

**Bounding the enumeration.** Normalize $P+Q=1$ in the real cone. In coordinates $(P,z)$ include the bounding lines of $0\le P\le1,\ 0\le z\le P,\ z\le1-P$ and all lines $(a+b)P-z=b$. Each nonempty sign pattern satisfying the original strict bounds is a relatively open face in this compact arrangement. At every vertex the two coordinates have a common positive denominator at most $4n+4$ by the two-by-two determinant formula. Select a vertex, the midpoint of two endpoints, or the barycenter of three noncollinear vertices of the closed face, according to its dimension. This point is in its relative interior. Clearing denominators yields a valid integer triple bounded by $3(4n+4)^3$. Duplicating a triple never changes an answer. Thus the finite enumeration and the lower construction make sense over PA. The counting argument above uses the cited polygon theorem in ZFC.


## 3. When the point can move by copied graphs

On the grid the value of an ordinary word is the number of $B$'s followed, as second coordinate, by the length of its final run of $A$'s. Exchanging which map is higher gives the other two statistics. Together they are exactly the two letter counts and the final run, including its letter. The distinct statistics at length $l\ge1$ number $l(l-1)+2$. For each mixed pair of counts, either letter can be last with any admissible positive final run, giving $l$ possibilities.

Thus $ABBA$ and $BABA$ supply the same point. This identity is classical for ordinal addition. See the example $xyyx=yxyx$ in [Choffrut's introduction](https://arxiv.org/pdf/2404.13661#page=1). In §4 the identity will hold beyond the particular grid, throughout the specified ordinal segment. We next change just what can be substituted for a letter.

### A finite question about two moves

In this section only, words in $X,Y$ are in **execution order**, from left to right. Choose a depth $d\ge0$. A move has a location $(r,s)$ with $r+s\le d$. It is either horizontal or vertical.

* A horizontal move adds 1 to the column only on row $r$ at columns at least $s$.
* A vertical move acts at and after $(r,s)$ in row-major order. It adds 1 to the row. When starting on row $r$ it also subtracts $s$ from the column. On higher rows it preserves the column.

All other points stay fixed. These are precisely (1) with $a=\omega r+s$ and $b=1$ or $\omega$. The history $B^r A^s$ has length $r+s$, and no shorter one has that weight. The subtraction in the vertical move matters, for example $(1,5)$ goes to $(2,3)$ at location $(1,2)$.

> Choose a move for $X$ and one for $Y$, with repetitions allowed. Start at $(0,0)$ and execute a word. How long are the shortest two different words giving the same endpoint under **every** choice?

For words through length $l$ the square $\{0,\ldots,l\}^2$ suffices. The answer is
$$
 \boxed{2d+4.}
$$
In fact equality from the origin is equivalent to equality from every starting point. There is an exact test with no moves to enumerate.

**Prefix test.** Record the two total letter counts. Then retain the shortest prefix in which all the following have happened, or the entire word if there is no such prefix.

1. Each letter has occurred at least $d+1$ times.
2. An $X$ has occurred after at least $d$ copies of $Y$.
3. A $Y$ has occurred after at least $d$ copies of $X$.

Two words are equivalent exactly when these records coincide.

**Recovering the prefix.** For $0\le t\le d$ take $X$ to be vertical at $(0,0)$ and $Y$ horizontal at $(t,0)$. The endpoint is
$$
  (\#X,\ \#\{Y\text{ with exactly }t\text{ earlier }X\text{'s}\}).
$$
Do this also with the letters exchanged. The results reconstruct the path of both counts until each exceeds $d$, or the whole word if one count never does. Indeed while the $X$ count is $t\le d$ we know exactly how many $Y$'s occur before the next $X$, and the symmetric data apply whenever the $Y$ count is small.

For the extra conditions take $X$ horizontal at $(0,0)$ and $Y$ vertical at $(0,d)$. Until the first $Y$ after at least $d$ copies of $X$, all $X$'s count and all $Y$'s are ignored. At that $Y$ the column becomes the number of preceding $X$'s minus $d$, and the final row counts that $Y$ and all subsequent $Y$'s. With positive final row this determines the exact position of the triggering $Y$. Row zero signals its absence. Exchange letters for the other test. Once both counts exceed $d$, if one trigger is still missing, the extension until it occurs consists solely of the opposite letter followed by the trigger, or the word ends. This recovers the entire retained prefix.

**Sufficiency for all starts.** If a suffix remains, the prefix has met all three conditions. We show that subsequent order is immaterial.

* With two horizontal moves the row is fixed. If either is initially active, it has made at least $d+1$ increments by the end of the prefix. Thereafter each move either always increments or always stays. If neither was active they both stay forever.
* With two vertical moves any initially active one remains active, so the row ends above $d$ and both now add one with no subtraction. Again if both were inactive nothing changes.
* With one of each, an initially active vertical move likewise takes the row above $d$. If it starts inactive and the horizontal move is active, a higher required row can never be reached. The only remaining possibility is a column threshold on the starting row. Until the first vertical success every horizontal step increments. The trigger condition guarantees a vertical success by the end of the prefix. It permanently disables the horizontal move and all further vertical moves simply advance.

Thus the remaining counts suffice. Every argument is elementary and uniform in $d$.

**Sharpness.** For two distinct words with the same record, their retained prefix has length at least $2d+2$ and the two remaining suffixes must each have length at least two. The prefix $X^dY^{d+1}X$ meets all conditions. Append $XY$ and $YX$ to it. This proves the formula. At the first collision length, the number of unordered colliding pairs is
$$
 {2d+2\choose d+1}-2{2d\choose d-1},
$$
where the last term is zero at $d=0$. Indeed the prefix must have exactly $d+1$ of each letter. Failure of one trigger is precisely that the final two letters are the same. Each successful prefix contributes exactly one pair.

For instance the execution words $ABBA,BABA$ agree at depth zero. At depth one assign $A$ vertical at $(0,0)$ and $B$ horizontal at $(1,0)$. They finish at $(2,2)$ and $(2,1)$. In the original outermost-first convention one may instead evaluate the strings by reading them backwards with this same substitution. The endpoints again differ. A final move test with the vertical copy at $(2,2)$ reads this difference as a single bit. In general, for two distinct grid points the vertical move based at the larger one separates them. The depth bound in the theorem concerns the **two substituted moves**. A final observer, when used, can have a longer history.

These are ordinary composites of the ordinal restrictions of copied graphs. We never require a copied graph to act as an elementary embedding on arbitrary new sets. The order recovery comes from arranging when a row of the grid is visited. It has a PA proof and gives no evidence of arithmetic independence.


## 4. The ordinal calculation, including interference from other coordinates

This section works in one universe of ZFC. It can be used inside the common target of §5. The ingredients are normal measures on possibly many different cardinals. A block at $\mu$ is a finite list of normal measures on $\mu$. The list can be empty. Its action is ordinary composition of the associated ultrapower maps in written order, outermost first.

### 4.1 Finitely many relevant cardinals

For an ordinal $\beta$ let $K(\beta)$ consist of the measurable cardinals at which some normal measure moves $\beta$. By [Kunen's finiteness lemma, as recalled by Wehrung](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/volume/9E471CBFDE48A663F7CBA6D34BB3FA2E?pageNum=2), this set is finite. Here are proofs of the facts we need.

Measures at distinct cardinals $\nu<\mu$ commute on sets. For the larger ultrapower $J$, the smaller measure $U$ is fixed. The target of $J$ is closed under $\mu$-sequences, so its internal ultrapower by $U$ computes the restriction of the external map $j_U$ to that target. For each input there, the functions on $\nu$ into the transitive closure of the input are all available, giving the same collapse. By elementarity $Jj_U=j_UJ$. In particular a measure at one cardinal preserves both movement and nonmovement at every other cardinal, by injectivity.

For the finiteness lemma suppose $\beta$ is the least counterexample. Pick increasing $\nu_i$ and normal measures $U_i$ there all moving $\beta$. Put $j=j_{U_0}$. In the target of $j$, each ultrapower by $j(U_i)$ for $i>0$ agrees on ordinals with the external $j_{U_i}$. To see this, write an ordinal as $j(f)(\nu_0)$ with $f$ ordinal valued. The internal map fixes $\nu_0$ and sends $j(f)$ to $j(j_{U_i}(f))$. By commutation this is also what the external map does. Thus in the target the particular ordinal $\beta<j(\beta)$ is moved at every cardinal of the image tail sequence. Reflection contradicts minimality. This proof uses no uniform ordering of measures at the same cardinal.

**Absorption.** If $U\triangleleft W$ are normal measures on $\mu$, meaning $U\in M_W=\operatorname{Ult}(V,W)$, then
$$
 j_Uj_W(\beta)=j_W(\beta)\qquad\text{for every ordinal }\beta. \tag{2}
$$
Inside $M_W$, $U$ is a normal measure on $\mu=[\mathrm{id}]_W$. Write it as $[\,\nu\mapsto U_\nu\,]_W$, with $U_\nu$ normal on $\nu$ almost everywhere. Only finitely many of these cardinals can move the fixed $\beta$. Łoś gives that the internal $U$ fixes $j_W(\beta)$. Closure under $\mu$-sequences gives the same external ordinal calculation. In contrast $j_Wj_U(\mu)>j_W(\mu)$ by strict increase. The absorption in (2) is an ordinal statement. It does not identify the two maps on arbitrary sets.

### 4.2 Simultaneous products

For a set of such blocks use the finite-support product of the [copy-tree note, §4.2](../finite-operations/supercompact-copy-trees.md). Take full finite blocks as units of support, ordered by increasing cardinal. Within a block keep the indicated order. The first measure has the outermost almost-everywhere quantifier. Dummy coordinates give the transition maps. The finite product is the ordinary composition on ground inputs, by currying representatives. The quotient for all finite supports is well founded. From a countable descent one could assign coordinates in order, preserving all countably many required measure-one sections by countable completeness. Each comparison has only finitely many coordinates, so the resulting assignment would witness an actual descent.

We need the following extra assertion about its collapsed ordinal action. If $J$ is the product, and $J_\mu$ is the map of block $\mu$, then
$$
 J(\beta)=\left(\prod_{\mu\in K(\beta)}J_\mu\right)(\beta). \tag{3}
$$
Missing blocks are identities. The order in this finite product is immaterial. Even if the block set accumulates at one of its elements, (3) holds **on ordinals**.

Here are the transition details. For a finite set of blocks $F$, the coordinate projections in the collapse have as values, at slot $l$ of block $\nu$, the image of $\nu$ by the earlier factors of that block. Indeed a single normal ultrapower has seed $\nu$. In a finite product, currying sends a later seed to its image by the preceding maps and leaves the earlier seeds as the outer coordinates. Earlier blocks at different cardinals fix $\nu$ and commute with these factors. Thus the displayed seed values are independent of the other blocks present. Equivalently one can verify the description by evaluating the coordinate functions in the two-stage ultrapower and then inducting over the slots.

Every element at stage $F$ has the form $J_F(f)$ evaluated on this tuple of seeds. Adding a different block $\mu$ fixes the old seeds by commutation and the fact that each normal measure fixes other inaccessible cardinals. This last fact follows from small index size and regular strong limit at a higher inaccessible, or the critical point at a lower one. The transition on the collapsed stage is therefore the restriction of the external $J_\mu$, since this holds on the displayed evaluations.

An ordinal $\gamma$ at stage $F$ becomes constant once we have added every remaining block indexed by $K(\gamma)$. All other blocks continue to fix it by commutation. Identifying each representative with this eventual value preserves and reflects order, by moving any two to a common stage followed by stabilization. Every ordinal occurs, by starting with it at a stage containing its finite support. This identifies the ordinal part of the direct limit with the true ordinals and proves (3). The argument can be made below an inaccessible bound fixed by the blocks as well.

**Consequence for point words.** Suppose at each cardinal the measures used by two systems of blocks lie in a common finite Mitchell chain. On any starting ordinal, no new relevant cardinal outside its original $K$ can appear, by the distinct-cardinal commutation and (3). Evaluate the whole word on those finitely many coordinates, grouping the factors by cardinal. Within each group relation (2) deletes a lower measure immediately preceding a higher one. The surviving nonincreasing sequence is calculated by ordinal addition of powers of $\omega$ with the chain ranks as exponents. It is enough here that equal reduced sequences give equal maps on ordinals.

For two nonzero ordinal weights, if the leading degrees agree, their sum over a word depends only on the counts and last letter. The leading coefficients add and only the final lower tail survives. If one degree is higher, all occurrences of the lower weight before the final higher one disappear. The counts and last run again suffice. This also holds with a zero weight. Consequently words with the same statistics have identical ordinal action throughout such a system. It suffices to assume comparability for the blocks below the inaccessible bound under discussion. Higher ones fix the entire segment. This argument allows cofinal lower supports, which can have large effects on **graph** histories.

### 4.3 The grid and line inside one product

Take an isolated block at $\mu$ with all earlier blocks bounded strictly below $\mu$ and choose an inaccessible $\theta>\mu$ before any later block. At this block alone take $A=j_U$, $B=j_W$ with $U\triangleleft W$, or take $A=j_U^P$, $B=j_U^Q$. In this paragraph these letters denote just the local maps. The other blocks can differ between the two systems.

In the first case label the grid by
$$
 \lambda_{p,q}=j_W^p j_U^q(\mu).
$$
All labels are below $\theta$. They strictly increase in row-major order. Indeed $j_U$ fixes $j_W(\mu)$ by (2), and $j_U(\mu)<j_W(\mu)$ follows since $\mu<j_W(\mu)$ and $j_U$ is strictly increasing. The same bound holds for every finite $U$-iterate, and $j_W^p$ transfers the comparison. Relation (2) now gives exactly the row and column moves in §1. For the line take $\lambda_z=j_U^z(\mu)$. In both cases every label has $K(\lambda_x)\subseteq\{\mu\}$ by commutation, so (3) proves that the full maps have the indicated ordinary action there.

**Why earlier copies cannot fill the gap.** This needs more than the ordinary word calculation. Work with ordinal restrictions on $\theta$, and let $h_i$ be the ordinal action of the product of the earlier blocks. Let $l_i$ be the local ordinal action at $\mu$. The full graph of the ordinal action below $\theta$ is $h_i\circ l_i$. For a word $u$ write $H_u$ for the compositions of the earlier product embeddings on sets and $L_u$ for the local embeddings on sets.

On subsets of $\theta$ and ordinal graphs on $\theta$, the full action of the word is $H_u L_u$. For one letter one can discard the higher coordinates by completeness for ordinal representatives below $\theta$, including in membership tests. The remaining original product is earlier blocks followed by the one finite local block. Currying that finite inner block gives the asserted factorization. More explicitly, on each finite earlier support the collapsed values range in the earlier ultrapower of the local target. Passing to all earlier supports keeps that description, since representatives still use only finitely many earlier coordinates. For clarity, the finite stages for this calculation are the earlier ultrapowers of the local target. They are transitive submodels of the same earlier ultrapowers of the universe. Their transition maps agree on the shared elements by the seed description above. The direct limit of the submodels is transitive in the larger limit, since membership of two representatives is decided at a common finite stage and the submodel at that stage is transitive. This gives the same collapse for the value in question.

Each local factor commutes with each earlier product **on sets**. The parameter describing the whole earlier system is in $V_\mu$ by boundedness. It is fixed, and the local target is closed under $\mu$-sequences. For an input there, all functions on a finite earlier support into its transitive closure are in the target. This identifies the internal and external earlier product collapses on the input, proving commutation just as for one small measure. In particular $L_u(h_i)=h_i$ on $\theta$, by the same calculation of the earlier ordinal map and the fact that $\theta$ is fixed. This is the reason to isolate the experimental blocks. We are not using such commutation for a cofinal system below $\mu$.

Let $a=w(u)$. On a point $\lambda_x$ with $x<a$, the graph $L_u(l_i)$ fixes $\lambda_x$, since its first moved ordinal is $L_u(\mu)=\lambda_a$. Also $h_i$ fixes every $\lambda_x$. Hence $L_u(h_i\circ l_i)$ fixes $\lambda_x$. The remaining outer $H_u$ fixes this point, so its image graph still fixes it. For $x=a+z$, apply preservation of evaluation directly to the full word at $\lambda_z$. Its result is $\lambda_{a+w_i+z}$. This proves (1) for the full copied graph on the entire grid or line.

To encode a finite list of these starting points by a single ordinal, use the ordinal pairing that orders pairs by maximum and then lexicographically, coding by the order type of predecessors. Iterate it with a fixed bracketing. It stays below any common inaccessible bound and is absolute between the transitive models here. The original maps preserve it, and every transported ordinal graph does also, since the defining equations on ordinal pairs transfer. An injective pairing is unchanged exactly when all coordinates are unchanged. All the maps on ordinals are increasing. This proves the OR rule for every pair of histories.


## 5. One fixed source and one fixed pair of copiers

**Relative realization claim.** Starting with one supercompact $\kappa$, in a fast function extension $W$ one can choose a single set map $G$ on $V_{\kappa+\omega}^W$ and two supercompactness embeddings $J_A,J_B:W\to M$ agreeing on all ordinals, with the same target and critical point $\kappa$. Put $\delta=J_A(\kappa)=J_B(\kappa)$. Inside $M$ take $G_i=J_i(G)$ and $B_i=J_i(G|V_\kappa^W)$. For a common inaccessible bound $\Theta$ of $M$ between $\kappa$ and $\delta$ the following hold.

1. All the grids, lines and finite tuples of §§1–2 occur at points in $(\kappa,\Theta)$. The same copies work simultaneously for all lengths, triples and bit choices.
2. The same pair realizes all finite binary trees of the earlier one-point experiment in this interval.
3. Two ordinary histories act identically on the ordinals below $\Theta$ if and only if their counts and last runs agree. The same equivalence holds if equality is tested by all the observations $C_{\alpha,i}(u,\cdot)$ there, even when the starting points in that test are restricted to the single simple tree of §1.

This is a construction of a pair with the advertised properties. It need not hold for every pair realizing the earlier trees. It also does not assert that forcing is unnecessary.

### 5.1 Preparing a supply of blocks

Use the hierarchy of the [copy-tree note, §4.1](../finite-operations/supercompact-copy-trees.md). Let $H_0$ be the strongly inaccessible cardinals, $H_{r+1}$ those with a normal measure concentrating on $H_r$ below them, $E_r=H_r\setminus H_{r+1}$, and $H_\omega=\bigcap_{r<\omega}H_r$. The classes decrease by induction. A supercompact belongs to $H_\omega$ and is a limit of members of $H_\omega$. For the first claim induct on $r$, choosing a supercompactness embedding with target closed far enough to compute all the measures and the finite hierarchy up to the critical point correctly. Use its derived normal measure. The same closure gives the whole countable conjunction in the target, hence the limit claim.

At $\mu\in H_{r+1}$ one can choose a normal measure concentrating on $E_r$. Minimize $j_U(\mu)$ among measures concentrating on $H_r$. If $U$ concentrated on $H_{r+1}$, its target would have a normal measure at $\mu$ concentrating on $H_r$ below it. This is a true measure by $\mu$-sequence closure, and its value at $\mu$ is calculated correctly there since all $\mu$-functions to $\mu$ are present. That value is below the internally inaccessible $j_U(\mu)$, by counting such functions internally. This contradicts minimality. In particular each $E_r$ is unbounded below any member of $H_\omega$.

When a tree at $\mu\in E_t$ requests two child codes $r<s<t$, first choose the measure concentrating on $E_s$. Its target sees $\mu\in H_s$. There choose the lower measure concentrating on $E_r$ by the same lemma. The lower classes below $\mu$ are computed correctly. This gives a genuine Mitchell-comparable pair in the original universe. Equal child codes can use the very same measure. If only one child is wanted just choose that measure. A member of $H_\omega$ similarly supplies a pair $U\triangleleft W$.

**Schedule.** In any universe with $\kappa$ supercompact, make a continuous increasing sequence of boundaries below $\kappa$, beginning at zero. After a boundary $\tau$ use the following interval.

* Let $\xi$ be the first member of $H_\omega$ above $\tau$. In $(\tau,\xi)$ realize binary trees exactly as in the earlier note. Enumerate finite binary trees by natural numbers so children have smaller codes. At $\mu\in E_t$ use the measure for the indicated child code for each active letter, and an empty block for an inactive letter. Choose the two measures together as above.
* Above $\xi$ use a strictly increasing sequence of members of $H_\omega$ for one two-level grid, the grid with letters interchanged, and one line for each pair $(P,Q)$ of positive integers. Leave an inaccessible point unused between successive experimental cardinals and between $\xi$ and the first one. At a grid use the two members of a Mitchell-comparable pair. At a line use $P$ and $Q$ repetitions of the same normal measure.
* Take the next boundary to be a member of $H_\omega$ strictly above the supremum of these countably many choices. Take suprema at limit stages. Use least eligible cardinals at each step and fixed recursive enumerations throughout.

All unused blocks are empty. This defines the **locations** without any choice of particular measures. Regularity and the supply just proved suffice for the recursion. At the top of the copied schedule $\kappa$ itself will be a boundary by continuity. We need the two copiers to choose different letters only in the interval starting there.

### 5.2 Synchronizing the actual measures

A point requiring care is that different generic lifts can choose different measures even at identical locations. Simply asking the two copies to use the first and second entries of an arbitrarily chosen pair would leave this gap. Here is how to make them read the very same pair.

Start in $V$ and force with Woodin's fast function forcing $\mathbb F_\kappa$, with generic function $f$. Use [Hamkins, *The Lottery Preparation*, Fast Function Theorem 1.8 and Flexibility Theorem 1.11 with its proof](https://arxiv.org/pdf/math/9808012). The former preserves supercompactness. The latter gives a lift $J_A$ with $J_A(f)(\kappa)=0$ and the same closed target as a chosen supercompactness ultrapower. Take the starting ultrapower by a lifted standard supercompactness measure, with closure width as large as needed. The small-value case of the flexibility proof keeps the target and seed.

At a fixed inaccessible coordinate the forcing admits the automorphism exchanging values 0 and 1 there and fixing all other coordinates. The size and closure-point tests on conditions are unchanged. Switch that single value at $\kappa$ in $J_A(f)$ to obtain the other lift $J_B$. More explicitly evaluate the same ground images of forcing names using the switched target generic. It contains the image of the source generic on ground conditions, since each individual condition has bounded support and is fixed below $\kappa$. The switch preserves genericity and gives the identical target extension. Both embeddings agree on the ground universe and hence all ordinals. Equivalently one can take the identical tail and auxiliary condition in the flexibility construction for 0 and 1. The restrictions needed here are sets in $W$, as in the standard measure construction. For the switch one can also compute the new restriction from $J_A$ on a set of ground names for the given domain. Closure and the common value of $J_i(\kappa)$ supply the advertised supercompactness width.

In the ground universe fix a forcing name $\dot D$ for a complete assignment of the **pairs** of blocks at all the scheduled locations, with the properties in §5.1. Such a name exists by preservation and the forcing maximum principle. In $W$ construct **one** product as follows.

* At boundary $\tau$, skip its interval unless $f(\tau)$ is 0 or 1.
* In an active interval evaluate $\dot D$ using the generic with that single bit normalized to 0. If it is already 0 use the actual generic. If it is 1 use the switched generic. In either case this is the same extension, so the locations and validity requirements agree. Read the entry of the pair specified by the **original** bit, 0 for $A$ or 1 for $B$.

This instruction is a set definition from $f$, the ground name, the forcing and $\kappa$. Only the condition that $\kappa$ be supercompact is needed to justify that the schedule and choices exist. It need not single out any later point of evaluation. Call the resulting embedding restricted to $V_{\kappa+\omega}$ in $W$ the map $G$. One can form it by the product on that rank directly. Equivalently restrict the product ultrapower of the universe. Its critical coordinates are below $\kappa$ and it fixes $\kappa$ by (3). The target of the restriction is transitive and contained in $V_{\kappa+\omega}$, by fixing $\kappa$ and its finite successors and relativizing to the indicated rank. Its restriction to $V_\kappa$ is a set in the domain.

In $M$ the two schedules coincide since the locations are defined from $\delta$ in the same universe, and all boundaries indexed below $\kappa$ are fixed. The boundary at index $\kappa$ is $\kappa$. At this boundary the two lifted generics have bits 0 and 1. Their normalizations are identical, and the two images of $\dot D$ are identical since it is a ground set. This proves that the two inner maps use the required entries of **one common assignment** in this entire interval. The earlier support data below $\kappa$ are identical since the bounded individual blocks belong to $V_\kappa^W$. Take $\Theta$ to be the next boundary in $M$. No synchronization of assignments beyond $\Theta$ is needed or claimed.

### 5.3 Verification and the two different word equivalences

Work in $M$. Each experimental block in this interval satisfies the isolation hypotheses in §4.3. Earlier support may accumulate at $\kappa$ or in the tree interval, but is bounded strictly below each experimental block. Later blocks are above its chosen inaccessible cutoff. Thus all the required labels and their finite tuple codes lie between $\kappa$ and $\Theta$. Formula (1) and the tuple argument apply without altering the two maps or source. These statements of movement on specified ordinals are absolute back to $W$.

For the tree interval let $X_{w,i}$ be the ordinals below $\delta$ moved by $G_w(B_i)$. Then $X_{aw,i}=G_a(X_{w,i})$. At an inaccessible $\mu$ in the interval, no local measure for letter $a$ means $\mu$ is fixed by $G_a$, by (3). With an active letter, the single local normal projection represents precisely $\mu$ in the product. In the finite block containing this coordinate alone it is the normal seed. The transition argument of §4.2 keeps its ordinal value $\mu$ when other blocks are added. Thus for any $X\subseteq\delta$, membership of $\mu$ in $G_a(X)$ is membership of $X\cap\mu$ in the selected local measure. The measure sees the child class inside the same interval because it contains the tail above $\kappa$. Induction on the word now realizes the specified tree at every code.

At each cardinal below $\Theta$ the two local lists jointly use at most two comparable measures. The older coordinates are identical in the two maps. Hence §4.2 proves the upper bound on ordinary point histories everywhere below $\Theta$. Conversely, the two grid orientations recover both counts and both final run lengths. A difference in one grid gives distinct points, and the vertical copy based at the larger point distinguishes them using the corresponding word $B^rA^s$ or its letter exchange. Both grid starts have the simple tree. This proves assertion 3 of §5.

In the graph argument, **no** two different words agree on every point. To separate them take a finite binary tree giving different active sets at their endpoints. For incomparable words use their prefix paths and give just one endpoint a further edge. For comparable words use the longer path ending in a leaf. The tree realization applies, with empty second word. Thus the symmetry of the point words is not a symmetry of the full two-input table.


## 6. Evidence, limits and next test

### Computations

Run the companion file with Python 3.10 or later, assertions enabled. It checks the arithmetic rules independently of the set-theoretic construction.

| Depth | Available moves | First collision length | Classes at that length | Additional commutation checks |
|---:|---:|---:|---:|---:|
| 0 | 2 | 4 | 14 | 32 |
| 1 | 6 | 6 | 60 | 1,296 |
| 2 | 12 | 8 | 244 | 27,648 |
| 3 | 20 | 10 | 984 | 400,000 |
| 4 | 30 | 12 | 3,956 | 4,536,000 |

For each depth the program enumerates every word at each length through the first collision and every assignment of its two moves. It checks equality of the partition from the prefix rule with the observed endpoint partition at the origin. For prefixes giving a first collision it checks commutation on starts in $\{0,\ldots,d+1\}^2$. It also checks 82,863 ordinary ordinal word evaluations, 10,368 copies against (1), 55 rational weights paired with the grid, 338,350 entries of the square-difference calculation and all 1,024 subsets for ten bits. The positive-weight examples without offsets reproduce the earlier Farey counts. None of the code checks forcing, direct limits or the general counting upper bound.

### Comparisons and scope

The most relevant archive entries are the two cited at the start. The lift tables already use ordinal addition and the insertion calculation. Their bounded-length quotient deliberately excludes the high insertion after a low final digit. The vertical subtraction in §3 retains this case. The copy trees already give arbitrary single-point branching and the separate one-map formula. Their §6 varies the pair in the weighted example. Here all weights, ordered grids and the tree observations occur under two fixed copies, and the construction uses one ordinal to combine many earlier choices.

The [measurable branch](../../measurable/sampling-orders/README.md) studies changes in the order of sampling. Its output is a legality test on permutations. Here (2) is an identity of ordinal maps. [Dougherty's work on critical points](https://arxiv.org/abs/math/9205202) and [Van Name on generalized Laver tables](https://arxiv.org/abs/1812.02761) treat richer operations. We have not promoted a copied graph to an outer embedding on the entire domain. The grid moves are increasing, never take a point backwards and have no nontrivial periodic orbit. With one ordinal level the action reduces to shifting a tail of the natural numbers. No formal comparison over PA with LT is claimed.

I checked the project's supercompact, measurable and neighboring embedding notes, and searched by commuting ultrapowers, movement under normal measures, identities for ordinal addition, order-preserving injections, finite transformation semigroups and lattice polygon counts. The ordinal identity itself and the polygon estimate are prior results. I found no earlier exact account of the fixed-copy counting question or of this depth-dependent prefix test. Priority is open.

### Decision and a specific reversal of direction

**Redirect the independence search.** Each of the finite rules above has an explicit ZFC analysis. Even the exact recovery of arbitrarily long histories in §3 has an elementary proof. The two key set-theoretic uses of the supercompact are to make the two copies live in one target and to get a synchronizable choice of measures after forcing. The two-level grid calculation itself needs only a Mitchell-comparable pair. The finite problem asks for neither of those set-theoretic resources. There is no finite consistency or arithmetic soundness lower bound here.

**First unresolved test in this work.** Can two normal measures on the same $\mu$ give maps $A,B$ such that
$$
 ABBA(\mu)\ne BABA(\mu)
$$
with outermost letters first? Equivalently can $AB$ and $BA$ disagree at $BA(\mu)$? A positive example immediately gives a two-history bit on the simple one-point tree. Choose the word with larger value as graph history and compare both words as point histories. The first moved ordinal of that copied graph is exactly the larger value. The smaller point is fixed and the larger moves.

Within products of normal measures, any failure of the four-letter identity on ordinals requires a coordinate with incomparable measures by §4. Incomparability alone is insufficient. Distinct normal measures can have the same ultrapower and hence agree on ordinals, as discussed in [Goldberg, *The uniqueness of elementary embeddings*](https://math.berkeley.edu/~goldberg/Papers/UniquenessOfElementaryEmbeddings.pdf). Nor should one assume incomparability is freely available in a canonical model. [Goldberg's work on the Ultrapower Axiom](https://math.berkeley.edu/~goldberg/Papers/UABook.pdf) gives linearity of the Mitchell order on normal measures under that additional axiom. These are constraints on a possible example. Neither settles the displayed question here.

A useful alternative closer to supercompactness is to test the same equation for **two normal fine measures on overlapping index sets** with common critical point. In trying this, check first whether the target of one contains the other measure and computes all the functions needed for its ordinal ultrapower. The proof of (2) used both closure and concentration on genuinely smaller critical points. Changing to fine measures removes the immediate application of Kunen's lemma to the index set. Establishing a failure would remove a concrete obstruction to preserving order. It would still be necessary to find a separate simple finite principle with a credible lower bound.

