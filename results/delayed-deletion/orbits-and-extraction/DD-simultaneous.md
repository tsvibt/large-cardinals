> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-simultaneous.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Simultaneous transport of finite monoids for DD

27 December 2026

**Main result, draft proof.** The 2-huge selection can preserve the entire multiplication table of any finite set of right operands closed under composition. It also transports the first difference between the visible ranges of any two of those operands exactly. These two assertions hold on the whole final countable order, including points introduced later. The squares relating an answer to its parents are still guaranteed on prescribed finite sets. The maps selected in different rounds need not agree.

This addresses the question of whether the embedding proof gives more than individually ranked answers. A 13-element finite monoid shows that the first-difference assertion is genuinely additional, even with exact forward and inverse tests on the old family. It has a 36-element version with all cuts. On the question of an infinite counterexample I give two obstacles to building one. I have no example defeating all finite extractions with the starter retained, and no proof of DD from 2-hugeness.

## 1. Statement

On a well-order with last element $s$, called the marker, a mask is a strictly increasing list of visible points below $s$, followed everywhere by $s$, with $s$ fixed. Equivalently it enumerates a subset of the visible points, padding with the marker. Write $AB=A\circ B$, $1$ for identity, $P_u$ for the cut fixing points below $u$ and saturating from $u$ on, and $\delta A$ for the first move, default $s$. Each mask is extensive. We require each proper mask to **cross**, meaning some finite iterate takes its first move to the marker. Consequently it has no fixed point from its first move through the last visible input. Let
$$
 A^-(x)=\min\{i:A(i)\ge x\},\qquad
 \Delta(B,C)=\min\big((\operatorname{ran}B\mathbin{\triangle}\operatorname{ran}C)\cup\{s\}\big).
$$
The second quantity is the first output in just one of the two lists. In particular $\Delta(B,1)=\delta B$. Agreement below $t$ in this metric means $P_t B=P_t C$.

**DD.** For each natural $k$, find a finite family on a finite order with a starter $h$ moving $0$ and $h^k(0)<s$, answering each ordered pair by a member $D$ satisfying
$$
                    \delta D=A(\delta B),\qquad DA=AB.               \tag{1}
$$
For $k=1$ take all four lists $(),(0),(1),(0,1)$ at width two. On the left $(1)$ uses $(0)$ against $()$ and itself and identity otherwise. A left cut at $u$ clips the right list at $u$ if its first move is below $u$, and uses identity otherwise. There is no multiplication-table or first-difference requirement in DD.

**Theorem.** Over ZFC assume 2-hugeness, with the measure convention and finite chain of embeddings of [the selection note, §4](DD-selection.md). For every $k\ge1$ there is a countable monoid $M$ of crossing masks and identity on a countable well-order with marker. It contains all cuts and a starter $h$ as above with $h^k(0)$ the greatest visible point. There are ordinal ranks with identity at zero. For any proper $A\in M$, finite submonoid $N\subseteq M$ containing identity, and finite test set $X$, there is a unital monoid homomorphism $T:N\to M$ such that for every $B,C\in N$
$$
\begin{aligned}
 \operatorname{rank}(T(B))&<\operatorname{rank}(A),\\
 \Delta(T(B),T(C))&=A(\Delta(B,C)),\\
 T(B)(A(x))&=A(B(x)) &&(x\in X),\\
 T(B)^-(A(x))&=A(B^-(x)) &&(x\in X,\ A(x)<s).
\end{aligned} \tag{2}
$$
For identity on the left one uses the inclusion and omits the rank inequality. The first-move law follows from (2) with $C=1$. In particular, with $r=A^-(s)$,
$$
                T(B)=T(C)\quad\Longleftrightarrow\quad P_rB=P_rC.     \tag{3}
$$
Thus the image is an isomorphic copy of the right monoid clipped at the length of the left operand, with the projected identity interpreted as identity. The countability here allows finite orders.

Two qualifications matter. First, we can ask for any finite set of right operands since every finitely generated such monoid is finite. Second, the quantifiers are $\forall A,N,X\ \exists T$. There is no claim of a single map valid for every test or of agreement with the next map on an enlarged monoid.

The nearest comparison is the actual application algebra in [Dougherty and Jech](https://arxiv.org/abs/math/9209202) and [Dougherty](https://arxiv.org/abs/math/9205202). We transport finite composition tables and first differences. We impose no rule transporting one choice of application into another, or left distributivity for those choices.

## 2. The finite information to carry

**Local finiteness.** Take finitely many crossing masks. Choose a generator $f$ with least first move $a$ and a number $m$ with $f^m(a)=s$. Any word containing $m$ copies of $f$ equals $P_a$, since the other letters are extensive and fix the points below $a$. All remaining words split into at most $m$ words on the other letters separated by $f$'s. This gives a finite bound on the number of products, by induction, depending only on the finite list of first moves and crossing counts. Identity letters can just be deleted. Products cross by the same comparison with any factor of least first move.

Call this bound $L$. In a monoid with at most $L$ elements each product has a representative of length at most $L-1$, by deleting a repeated partial product. It suffices to know all equalities and first differences among words of length at most $L$ to recover the whole table. Indeed equality of a representative times a letter with another representative allows reduction by induction on word length.

**Partial records.** I use the record construction of the selection note, with the following modification explained fully below. Width $s$ here is an ambient ordinal. In sort $\nu$, an infinite cardinal, a record specifies identity or the first move, length, full finite crossing orbit and at most $\nu$ explicit value and inverse observations. The data must be realizable by a total mask. Observations of the crossing orbit are included. The length determines the saturated tail. Extendible means that any one request for up to $\nu$ additional value inputs and inverse arguments can be met by an extension in the same set, keeping the old data. This allows a finite succession of requests.

A finite tuple of records can also carry a finite list of assertions
$$
                      \Delta(U,V)=z                                \tag{4}
$$
for words in the coordinates, including the empty word. We use the following precise partial interpretation.

* Whenever a common input has both word values explicitly evaluated and they differ, their minimum must be at least $z$.
* For $z<s$ require a specified input with explicit different values and their minimum equal to $z$. For $z=s$ require no witness.

For two total masks the least of the smaller values at differing inputs is exactly the first difference of their ranges. Indeed the two lists agree up to the first differing input, and the smaller of the next two entries can never occur later in the other list. This proves the interpretation, including when a list ends. An explicit word computation means the successive constituent evaluations are recorded or forced by the identity or saturation data. One may always ask to record the needed finite evaluations.

For a given pool of individual records, call a tuple **feasible** with its assertions if it belongs to an extendible set of such tuples with those assertions and witnesses, all of whose coordinates belong to the pool. Requests can be made in every coordinate at once. The greatest such set is obtained by starting with the pointwise requirements and deleting all tuples unable to meet some request, iterating to stability. We do not assume a union of a countable chain is feasible.

### How to compare independent records

Given an actual current member of any extendible set of tuples, we may commit to (4) for two more words. Over extensions in this set consider the possible smaller values at an explicitly differing input. If none are possible, impose $z=s$. Otherwise choose the least possible smaller value and a realizing extension, retaining its witness. Every further extension in the set satisfies the partial interpretation by minimality. The cone above the chosen extension is still extendible. This works for finitely many comparisons in succession. It also works after joining independent groups by a Cartesian product of their extendible sets.

The choice uses possible future extensions, including extensions at points outside today's tests. Merely comparing the observed values today would not justify (4).

## 3. Admission and transport

Define the new individual pools $W_s^\nu$ by induction on width and within a width by increasing ordinal stages, starting with identity at stage zero. Use every infinite cardinal sort up to the desired bound, with dependencies only on the same or smaller sort. At stage $\beta>0$ keep the earlier records and add the union of all extendible sets of proper records $p$ satisfying the following requirements.

1. For every $t<s$ there is an admitted projection at width $t$, preserving the clipped first move and clipped observations. Values are clipped at $t$. For an inverse argument at most $t$ clip the recorded input at $t$. Require the corresponding explicit observations.
2. Put $r$ equal to the length of $p$. For every $\rho\le\nu$ in the sorts, take as challenge any finite feasible tuple of records in $W_r^\rho$ with any finite list (4). Require a feasible answer tuple at width $s$ in sort $\rho$ using only individual records admitted **strictly before** $\beta$.

In requirement 2 impose the old prescriptions coordinate by coordinate. Write $A$ for the left record and $B,D$ for one challenge and answer. Require $\delta D=A(\delta B)$ when that evaluation is recorded. For recorded $B(i)=j$ and $A(i),A(j)$ prescribe $D(A(i))=A(j)$. For recorded $B^-(x)=i$ and $A(x),A(i)$ with $A(x)<s$, prescribe $D^-(A(x))=A(i)$. Use $A(r)=s$. Identity on the right requires identity. As in the original construction, the prescriptions concern the recorded observations, not every value on an unrecorded domain.

For each (4) with $A(z)$ recorded, require (4) on the same words in the answer tuple with value $A(z)$. If the witness input $i$ also has $A(i)$ recorded and $A(z)$ is visible, require that witness at $A(i)$. Otherwise an appropriate witness can be chosen for a visible first difference. The marker value $z=r$ always transfers to $s$. Require the displayed observations and witnesses in the answer record, so no later extension can drop them.

These tests use only completed smaller widths and the individual records of earlier stages at the current width. The two greatest-set deletions, for tuples and for the admitting individual set, are thus ordinary recursions on sets. A record has rank its first admission stage and can be extended without increasing that bound, within its admitting set.

### Three details about the recursion

**Smaller records.** From sort $\nu$ to $\rho\le\nu$ we may forget observations, keeping basic data, without increasing admission rank. Induct on width. The smaller projections are obtained by the same deletion at the earlier widths. The required tuple challenges were already among the larger record's tests, with the same answer sort and fewer prescriptions. The smaller records form an extendible set by first extending the larger record and then keeping the requested observations. The same argument works for feasibility of a tuple in reduced sorts when retaining its finite assertions and witness computations. Each coordinate uses the individual result. Forbidden explicit discrepancies cannot be created by deletion.

**Projection of a feasible tuple.** At a shorter width $t$, the new assertions are (4) with $z$ replaced by $\min(z,t)$, dropping witnesses that become invisible. Here it is essential to project an entire extendible set together. Before projecting a member, obtain the individual cuts at $t$ and the finitely many orbit observations needed for the projected basic data. Keep just these data, the clipped observations and the visible witness computations. These individual records are admitted by requirement 1 and deletion. A witnessing projected record in requirement 1 really has the stated basic data, since the cut at $t$ and the orbit through first reaching $t$ have been recorded. A projected identity has all its evaluations understood.

The resulting tuples, taken over extensions in the old set with these observations, form an extendible set. A projected request lifts to a request in the old set at the same arguments, followed by clipping. A projected explicit discrepancy below the asserted bound would give one upstairs. To check this last point even for a computation using automatic saturation or a projected identity, ask upstairs for both whole word computations at that input. Clipping commutes with composition by extensivity. The already recorded projected values are unchanged and the smaller value of this discrepancy is below $t$, a contradiction. One can record any extra finitely many desired clipped evaluations in this construction.

**Absoluteness.** In a transitive target closed under $\mu$-sequences from the universe these recursions agree at every ordinal width in sorts through $\mu$. The individual realizability test is absolute by the least-increasing-completion argument in the selection note, §2. Equivalently one imposes the bounds from inverse observations and at each visible input takes the least allowed value above all earlier values, subject to the fixed prefix, strict motion and specified values. A possible realization bounds this recursion pointwise. The tuple conditions only concern explicit computations and finite word data. The individual objects, finite tuples and requests are the same in the two calculations. By induction the deletions at each stage remove the same elements, with intersections at limits. This avoids assuming that a whole external extendible set belongs to the target.

### The use of hugeness

Let $j$ be a set ultrapower embedding with target closed under $\mu$-sequences. Given a feasible tuple of sort $\rho\le\mu$ at width $r$, its image is internally feasible in sort $j(\rho)$ at $j(r)$, by elementarity. Words are finite, so each asserted first difference and witness is transported by $j$ on its ordinal arguments. Inside the target keep only the pointwise images of the observations, including all basic and witness data, and reduce to sort $\rho$. These images belong to the target by closure. By absoluteness this gives an externally feasible tuple with the desired observations. The tuple need not be a tuple of total functions already present in the target before this operation.

Iterate for a finite composition $g$ of such ordinal actions. For its clipping at $s$, assuming it crosses, prove admission of every small actual record by induction on clipping width. The actual records form an extendible set, with projections by induction. For a challenge at the left length $r$, transport the feasible tuple to $g(r)$ and project together down to $s$ if necessary. This is possible since $g(r)\ge s$. It gives all the stated prescriptions, including (4) and the clipped images of witnesses. The individual answers obtained are already in the final pools. The extendible set certifying tuple feasibility there uses individual records from a set of ranks. Take a stage strictly above all individual ranks of the final pools at this width over the relevant sorts. Then every such tuple is feasible using earlier records. This proves the second test with one common bound for the seed. No assertion is made that the seed itself has minimum rank.

Under 2-hugeness use the chain $\lambda_0<\cdots<\lambda_k$ and $g=j_0\circ\cdots\circ j_{k-1}$ of the selection note, §4. The input needed here is the same finite chain of ordinary huge measures, with each $j_i(\lambda_i)=\lambda_{i+1}$, fixing the later inaccessible points and having closure through $\lambda_1$. For recall, the 2-huge embedding with critical sequence $\kappa_0,\kappa_1,\kappa_2$ supplies both inclusion and restriction as elementary maps $V_{\kappa_1}\to V_{\kappa_2}$. Move an $n$-edge chain up by restriction, prepend the projected huge measure from $\kappa_0$ to $\kappa_1$, and reflect back by inclusion. Use the projected index sets of size at most the target cardinal of each edge, which gives fixation of subsequent inaccessibles by the usual bound on representatives and continuity there. The indicated composition sends $\lambda_i$ to $\lambda_{i+1}$ for $i<k$. Take $s=\lambda_k+1$. For the present countable conclusion one can use just the infinite countable sort in the external run. Reduction of larger sorts inside each target is still needed.

## 4. Constructing the countable monoid

Run countably many finite stages starting with the actual clipped seed $h$ and identity. Retain an extendible set of tuples for each joint choice already made, restricted above the observations made since. Keep the seed within its actual records. For independent groups use their Cartesian product. Each ordinary coordinate stays within its original rank bound since the tuple set witnessing its birth was chosen in the pool below its parent's bound. It is these fixed bounds that are used as label ranks, with identity always at zero.

At each stage there are only finitely many labels.

1. Take the finite word bound in §2 on the old labels. Commit to all comparisons of words up to that bound by the least-discrepancy procedure. Retain the witnesses. If the same words were compared earlier, the earlier constraint already forces the same result.
2. Include the points previously named, in particular all earlier first moves, in the tests. For each proper left label $A$, prepare the joint challenge of the old labels at its length $r$. Use the projection argument of §3. Before projecting, request enough evaluations to know $A$ on all the clipped comparison values, witnesses and first moves. Also include every forward and inverse observation needed on the given tests. For a forward test request $B(i)$ and $A(i),A(B(i))$. For an inverse test at $x$ with $A(x)<s$, request $B^-(x)$ and $A(B^-(x))$ as well as $A(x)$. Clipping $B$ at $r$ leaves the prescribed results unchanged since $A$ saturates at $r$. The requests for all left operands can be made together, in finitely many extension rounds.
3. Apply the admission test to introduce a fresh feasible tuple of answers for each left label. Use separate new groups, so no new constraint is imposed on extensions of the old groups. The explicit comparisons and prescriptions are permanent. Repeat every old request at later stages with the enlarged tests.

Name all inputs, outputs and inverse data used in the construction, as well as the orbit and marker. Ask for values and inverse cuts of every old label at every previously named position at each new stage. We may keep the working records countable. The union of named points is a countable suborder. Every label acts totally on this order, since it is eventually inspected at each point. Recorded cuts give its actual inverse cuts on this order, using the inequalities enforced by each finite record. Each word comparison holds there, since its witness is retained and a violation anywhere on the order would appear in a finite computation at a later stage. This argument does not need simultaneous total completion of the tuples on the original uncountable width.

All labels fix the points below $\lambda_0$ by the first-move law. Restrict to the named points at or above $\lambda_0$ and renumber from zero. Forward and inverse tests there are unchanged. No removed point can witness a difference, since every word fixes the removed prefix. The last visible point is $\lambda_k$.

For each single proper left label $A$ and any specified list of finitely many right labels, use a stage where all these labels and all desired inputs are already available. The comparisons give (2) on the representative words of §2 and all one-letter extensions. Substitution of answer labels therefore gives a well-defined unital homomorphism on the entire monoid of the right labels. For the empty word one uses identity. The same representative argument proves (2) for every pair of elements. These are equalities of total actions on the countable order.

For the squares for arbitrary words, choose representative words in advance and include the finitely many intermediate evaluations of right factors as tests, using a sufficiently late stage. The same argument works for inverse cuts using $(FG)^-=G^-F^-$. The inverse arguments needed along the way are at most the starting argument by extensivity, hence have visible $A$-images whenever the starting argument does. The forward equations also hold after any intermediate image saturates, by extensivity and the fixed marker. Labels for a prescribed finite submonoid need only generate a monoid containing it. Restrict the resulting map to that submonoid.

Now close the labels under products and call the result $M_0$. Give each proper action the least possible maximum label rank in a representing word. For a proper left word take such a representation, omit identities, and transport a finite right monoid through the factors from innermost to outermost. At each step the image is again finite. For tests carry the original input set through the successive left factors. This gives the asserted forward and inverse rules for the full left word. The first-difference formula composes by ordinary substitution. At the last step every image is a word in finitely many labels whose ranks are all strictly below the bound of the outermost left factor. This gives the strict rank inequality in $M_0$. No minimum-rank compatibility of the different individual label choices was assumed.

### Adding every cut

Here are details since the countable test order need not initially consist of first moves. Take
$$
                     M=\{P_uF:F\in M_0,\ u\le s\}.
$$
This is a monoid since $(P_uF)(P_vG)=P_{\min(u,F(v))}FG$. All proper members cross. For each proper member minimize the width $u$ of its representation first. At that width give the cut $P_u$ a top rank above all other second coordinates. For a non-cut minimize the $M_0$-rank of the base $F$. Use this lexicographic well-order of pairs, with identity put first. If the member is a non-cut then its base is proper and moves a point below $u$.

Write $A=P_tF$ in the minimizing representation, using $F=1$ for a cut. Choose representations $B=P_uG$ for the finitely many right elements and also retain representations obtained by multiplying two of them. Choose a map $T_0$ for left $F$ on the finite monoid of their bases, using inclusion for $F=1$. The provisional substitution before clipping at $t$ is
$$
                 P_uG\longmapsto P_{F(u)}T_0(G).                    \tag{5}
$$
Include the finitely many cut positions as forward tests so that $T_0(G)(F(v))=F(G(v))$. The product formula above now gives multiplicativity for the retained representations.

To see independence of representation, compare $P_uG,P_vH$ with $u\le v$. If $\Delta(G,H)<u$ the old difference persists below $u$, and the new one is its $F$-image, allowing saturation. Otherwise the first possible difference is the least visible output of $H$ at least $u$, provided it is below $v$. Use the marker if there is no such output. Include $u$ as an inverse test and $H^-(u)$ as a forward test. When $F(u)$ is visible these give
$$
 T_0(H)\big(T_0(H)^-(F(u))\big)=F\big(H(H^-(u))\big).
$$
This is exactly the corresponding first output at or above $F(u)$ with the marker convention. When $F(u)=s$ the two new lists already coincide. This proves (2) for (5) with left $F$, hence also independence of representation. Only finitely many extra tests were used. The forward rule for (5) follows by clipping, and the inverse rule follows from $(P_uG)^-(x)=G^-(\min(u,x))$, with these additional arguments included.

Finally clip all images at $t$, interpreting the cut $P_t$ in that clipped monoid as the full identity. This is a unital homomorphism because a product is the clipped identity exactly when both factors are. Clipped equality and all visible differences below $t$ are preserved, so the first-difference law now has left $A$. The substitution of full identity for $P_t$ leaves its values and inverse cuts below $t$ unchanged. At forward tests where $A(x)=s$ both sides saturate. This proves all the required equations.

A proper output has a representation at width at most $t$. At width exactly $t$ it cannot be $P_t$, by the identity convention. For $F=1$ its rank is therefore below the cut. For proper $F$ its base in (5) has strictly lower $M_0$-rank unless it was identity, in which case the only possible proper result is a cut at a smaller width. This finishes the rank proof and the theorem. $\square$

## 5. What the additional coherence buys

**A square is forced at every first move of the right monoid.** This holds even for maps for which no explicit forward tests were requested. If $u=\delta C$ for $C\in N$, then a power of $C$ is $P_u$, by crossing. The only idempotent masks are cuts, since a moved visible value could not be fixed upon reapplication. Therefore (2) and multiplicativity give $T(P_u)=P_{A(u)}$. Now
$$
       \Delta(B,BP_u)=B(u)
$$
with the same formula for the marker. Apply (2) and multiplicativity to get
$$
       T(B)(A(u))=\Delta(T(B),T(B)P_{A(u)})=A(B(u)).              \tag{6}
$$
In particular, if $N$ contains the starter and has such maps back into itself for all its proper left elements, its finite set of first moves already gives a DD board. The set is invariant up to the marker by the first-move law and contains the starter orbit. The hard point is the phrase “back into itself.”

**A fixed pair of projected challenges.** Let $t$ be a position and $q=A^-(t)$. Within one choice of $T$,
$$
       P_tT(B)=P_tT(C)\quad\Longleftrightarrow\quad P_q B=P_q C .
                                                                    \tag{7}
$$
This follows by comparing (2) with $t$. It applies to products of the right operands as well. Thus any finite collection of right challenges with the same visible projection through the left length at a cut can be answered with literally one common projected list. It is not necessary to match interpolations at the skipped inputs separately.

This statement is about the whole countable order of the theorem. It need not pass to an arbitrary thinned set, since that set can lose the first distinguishing output. If one uses the first $\omega$ points of the whole order and $A$ starts there, then $q$ at their upper cut is finite by crossing. Only finitely many projected challenges occur, no matter how large the finite right monoid is.

### Where a proposed infinite example breaks

A natural way to force growth is to begin with a fixed $A$ and $R$, choose right lists $B_i$, and require $D_i$ answering $A,B_i$ to contain a new, larger free entry. Then try to make the answer to $D_i,R$ present that entry to $A$ on the next step. In particular, suppose
$$
        \delta R<\delta D_i,\qquad D_i R(\delta D_i)=s .
$$
Here $D_iR$ itself answers $D_i,R$, since $D_i$ is fixed below its first move and the product saturates from there on. In the trial construction the first move of $D_i$ was at the first input sent high by $A$. In this situation take any finite batch of the $D_i$ and $R$ on the right, and suppose $A(\delta D_i)\ge t$. One then has
$$
                  P_tT(D_iR)=P_tT(D_i)T(R)=P_tT(R).              \tag{8}
$$
More precisely, $T(D_i)$ fixes all points below $t$, by the first-move law. There is no forced succession of larger low answers in this batch. Even before imposing (2), the product rule allows the intermediate answer to be omitted as a generator. A construction using this mechanism would have to show why fresh batches force the low list for $R$ itself to change, or prevent the product substitution altogether.

### A finite test for where agreement between rounds could fail

Suppose $w$ has exactly $\omega$ predecessors on the order of the theorem and $A$ starts below $w$. Put $q=A^-(w)<w$. We can require the right monoid to contain all the finitely many masks
$$
                  \mathcal R=\{P_qB:B\in M\},
$$
and the cuts $P_i$ for $i\le q$. These are actual elements of $M$, with saturation outside the finite range. Require $q$ among the inverse tests. For any $B$ in the enlarged monoid the projected answer below $w$ is determined by $T(P_qB)$, by (7).

For $R\in\mathcal R$ other than $P_q$ let $l$ be its length. We have $l<q$ since a list of length $q$ below $q$ is the whole prefix. Then
$$
              \text{length}(T(R))\le A(l)\le A(q-1)<w.               \tag{9}
$$
Indeed (6) at $l$ gives saturation at $A(l)$. If $A(q)$ is visible, the inverse test at $q$ says $T(R)^-(A(q))=A(l)$, forcing visibility before it. In this case the first inequality in (9) is an equality. If $A(q)=s$ the upper bound suffices. The case $l=0$ follows from the cut rule. The excluded $P_q$ maps to a cut fixing every low point. If $q=0$ there are no other cases.

More precisely, the following give a necessary condition for a low output to escape every finite bound as the request grows.
$$
  l>0,\qquad R(l-1)=q-1,\qquad A(l-1)<i<A(l).                              \tag{10}
$$
For if $R$ omits $q-1$, then $P_{q-1}R=R$ and its image has every output below $A(q-1)$ until saturation. Otherwise (6) gives $T(R)(A(l-1))=A(q-1)$, bounding all earlier values, and (9) handles later values outside the gap. This confines unbounded low variation to one fixed finite open interval per relevant representative, independent of the full right operands.

There is an exact dichotomy for fixed $A,w$. Either there is **one choice of the finitely many projected lists** $P_wT(R)$ that can be realized for every finite enlargement of the right monoid and tests, or for each integer $n$ there is a finite enlargement such that every permissible map has a value strictly between $n$ and $w$ at some slot (10). To prove this, a uniform bound on the low outputs in those slots gives just finitely many possible collections of projected lists. If none works universally, take a finite union of requests excluding them all and generate its finite monoid. This contradicts the bound. The converse follows by taking the maximum of the finitely many finite entries in the fixed lists other than the projected identity.

When $A(q)=s$, one can in fact make a single choice on the entire right monoid. Take the finite request containing $\mathcal R$, all the above cuts and all inputs below $q$, and set $\widehat T(B)=T(P_q B)$. Clipping commutes with composition, $T(P_q)=1$, and $A$ ignores all values at or beyond $q$. These facts give the first-difference law and all forward and required inverse equations for $\widehat T$. The rank bound is unchanged.

For $A(q)<s$ the dichotomy gives agreement **between all rounds** for the projected row of $A$ whenever all the indicated gaps are empty. In general the obstruction concerns a fixed finite collection of terminal intervals, even if infinitely many right operands are eventually used. The dichotomy pertains to choosing maps in the monoid already constructed. Even a positive answer to this boundedness question for each $A$ would leave the dependence on different left lifts to be handled.

## 6. A strict separation from the old answer hypothesis

Here is a finite example in ZFC. At width 17 use the following 13 lists, in order of strictly increasing allowed rank from identity. Concatenation in this display means appending entries, not composition.
$$
\begin{gathered}
  1,\quad (),\quad P_2,\quad C=(2,4),\quad B=(2,3),\quad
  P_5,\quad (5,7),\quad P_{10},\quad (10,13),\quad (10,16),\\
  E=(0,1,2,3,4,10,12,16),\\
  D=(0,1,2,3,4,10,11,13,14,15),\\
  A=(5,7,10,13,16).
\end{gathered}
$$
They are closed under products. For each pair one can find an answer satisfying (1) and the entire inverse law, earlier than the proper left operand. The companion script checks this directly by enumerating the lists. One can even adjoin every list prefix including every cut. The resulting 36 masks are again closed under composition and admit strictly decreasing ranks by the same exhaustive check with ranks reassigned.

The two right operands first differ at 3. Thus their answers with left operand $A$ would have to first differ at $A(3)=13$. But the square for $B$ requires the output 13 at input 7 with first move 5, and the square for $C$ requires 16 there with the same first move. The only possibilities even in the enlarged collection are $D$ through at least its entry 13, and $E$ through its entry 16, respectively. Their first difference is 11. Adding the inverse tests forces the entire displayed $D,E$. Hence no choice of answers inside this monoid can satisfy (2), even just for this pair of right operands.

This is a separation of two hypotheses on an auxiliary family. It is a finite board itself. It does not refute finite extraction, nor does it imply that the finite DD problem requires (2).

## 7. A bound on one way of forcing infinitely many labels

This second restriction uses only the old forward equations. Work in the endpoint case on an order with the first $\omega$ positions followed by $w$, and with greatest visible point $d$. Suppose every mask starting below $w$ sends $w$ to $d$ or the marker. Suppose $A$ starts low and $A(w)=d$. Let $r$ be the first finite position with $A(r)\ge w$, which exists by crossing. Any label $F$ starting below $r$ satisfies
$$
                              F(r)\ge w.                          \tag{11}
$$
Indeed if $F(r)<w$ then $AF(r)<d$, while an answer to $A,F$ starts below $w$ and at input $A(r)\ge w$ must give at least $d$. This is the endpoint observation from [the least-value note, §4](DD-least-landing.md).

Consider successive steps
$$
        B_{j+1}\text{ answers }F_j,B_j,\qquad
        \delta B_j,\delta F_j,\delta B_{j+1}<r .
$$
Use exact forward tests on the first $r+1$ inputs. Discard product cases where $b=\delta B_j<a=\delta F_j$ and $F_jB_j(a)=s$. Then the number of steps is bounded solely in terms of $r$, even if the $F_j$ are changed arbitrarily and the label ranks are unbounded.

**Proof.** The first move $b$ never decreases. During a run at constant $b$, every left move $a$ is strictly greater than $b$. For a step having left move $a$, the product at $a$ is visible, so $B_j(a)\le w$ since $F_j$ saturates strictly above $w$. Consequently
$$
       a\le B_j(a-1)<w,\qquad
       B_{j+1}(a-1)=F_j(B_j(a-1))>B_j(a-1).
$$
The first inequality uses strict motion from $b$. This equality is also exact under the old last-value relaxation because the later product at $a$ is visible. In a stretch where all left moves are at least $a$, steps with larger left move cannot decrease the value at $a-1$, since their left mask fixes that input. Again the product at their first move is visible.

Each occurrence of left move $a$ therefore consumes one of the possible values $a,\ldots,r-1$ or takes a value already at least $r$ to at least $w$ by (11). The latter ends all occurrences of $a$ in the stretch. There are at most $r-a+1$ occurrences. Set $L_r=0$ and work downwards with
$$
                   L_a=(r-a+1)+(r-a+2)L_{a+1}.
$$
Splitting the stretch at those occurrences proves the bound $L_a$ when left moves are at least $a$ and the right first move stays constant. For $r>0$ the total is bounded by $r-1+\sum_{b<r} L_{b+1}$, allowing strict increases of $b$. For $r=0$ there are no steps. $\square$

For comparison, in a step with an exact square put $p=F_j^-(r)$ and $m=F_j(p-1)$. These are defined since $F_j(b)<r$. Since $B_j(p-1)\ge p$, the answer must reach $r$ by input $m$. This bounds the **number** of its outputs below $r$ by $m$. A tempting stronger assertion bounding their maximum strictly below $m$ is false locally. With $r=3$, $F=(1,2)$, $B=(1)$, the list $(0,2)$ answers the forward equations and still has maximum 2 below $r$.

Thus a chain staying in this region cannot grow forever purely through successive right uses. A chain purely through proper left uses is already well-founded by rank. These separate facts do not bound paths alternating the two roles. The estimate concerns a fixed $r$, on an order satisfying the endpoint hypothesis. It places no global bound on the appearance of new such regions.

## 8. Checks and decision

Run `python3 check-DD-simultaneous.py` with assertions enabled. It verifies every ordered pair in both versions of §6 including rank descent and inverse equations. It checks 200,704 instances of the cut formulas at width six, and the local inequalities for 142, 1,230 and 7,704 eligible triples at $r=2,3,4$ in finite tests with the endpoint bounds imposed. Those finite tests found the incorrect maximum bound mentioned above. They do not check the transfinite admission argument.

**Continue with coherence between finite monoids.** The new theorem rules out incompatible projected replies within any one finite request on the unthinned order. It leaves a specific quantifier problem. Fix a proper left mask $A$ and a cut $t$. Even if there are only finitely many right projections at $A^-(t)$, the possible common image of one projection may have to change as the finite right monoid and test set grow. No finite intersection argument is valid without controlling the possible image lists. The first thing to test is whether the finitely many slots (10) admit a common bound for fixed $A,w$, or can be forced to drift in a family satisfying (2). This would address the difference between one batch and all later batches. The ordinary DD statement remains unchanged. Neither $H(2)\Rightarrow\mathrm{DD}$ nor a separation from LT follows here.
