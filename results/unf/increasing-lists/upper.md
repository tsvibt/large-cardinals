> **Provenance.** Imported 2026-12-31. Source: branch cardinals/unf-increasing-lists, commit 350968181299, path jobs/2026-12-31-unf-increasing-lists/upper.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# One infinite family of increasing lists

31 December 2026 · Paper proof in ZFC from one Vopěnka cardinal · No Lean verification

**Goal.** For each $y\in\mathbb N$ choose $S_y\subseteq[0,y)$ as in the [finite question](README.md), satisfying the row law and giving every proper initial segment of $[0,b]$ as $S_y\cap[0,b]$ for some $y$ with $|S_y|=b$, for each $b>0$. We get the stronger property that these are the only traces and each requested trace occurs arbitrarily late.

The two sources are [the one-graph-per-endpoint recursion][P] and [the countable tree argument][J]. Previously a color of the domain determined the depth of all contenders at a target. Here the same domain may appear in requests at many depths. Putting smaller depths first would threaten starvation. Closure under their first genuine answers will rule this out. No splitting of a filter or coloring of the ordinals is used.

## A countable tree

A node is a finite history of finite tables of the type in the question. Require each $S_y$ to have trace $[0,a)$ on $[0,d_y]$ for some $a\le d_y=|S_y|$. Require the row law. Each table is a proper initial segment of the next. Begin with the two minimum rows at 0 and 1. For each extension from a table through $m$, require for every $0\le a\le b\le m$ a row with $d_y=b$ and $S_y\cap[0,b]=[0,a)$ whose first moved value is above $m$. For $a=b$ the first move is the last input $b$ itself. Include the one-table history as the root.

An infinite branch gives the desired sequence. If the tree is well founded, all ranks are countable. For an arbitrary countable ordinal $\rho$ we will show the root has rank at least $\rho$. The auxiliary ordinal construction can depend on $\rho$. The tree itself is fixed.

## The predicates

Let $\delta$ be a Vopěnka cardinal. By [Hamkins, Theorem 8][H], for every predicate $P$ on $V_\delta$ the following set $E(P)$ is stationary in $\delta$. It consists of critical points $c$ such that at every $c<\lambda<\delta$ a predicate-elementary embedding
$$
 (V_\lambda,\in,P\cap V_\lambda)\longrightarrow(V_\theta,\in,P\cap V_\theta)
$$
exists with critical point $c$, $j(c)>\lambda$ and $\theta<\delta$. Multiple predicates may be combined by tagging. For countable lists use natural number tags and critical points above $\omega_1$. One can take a larger source height and then restrict. We will use that countably many such requirements hold simultaneously at the critical points for the combined predicate above a fixed bound, which are stationary.

For an arbitrary partial table $T$ on ordinals below $\delta$, let $T|b$ denote its graph on indices strictly below $b$. Regard $T$ as a predicate of ordered pairs. Values at inaccessible $y$ will be graphs in $V_{y+\omega+1}$, with all other slots empty. Define decreasing sets $E_i$ for $i\le\rho$ and clubs $D_i,Q_i$ for $i<\rho$. Only their definitions are needed before $T$ has been constructed.

* $E_0$ consists of the inaccessibles above $\omega_1$.
* $D_i$ is a club of limit heights $B>\omega_1$ such that $(V_B,\in,T\cap V_B)$ computes $E_j$ correctly below $B$ for $j\le i$.
* $Q_i$ is the club of limit ordinals closed under the partial function of three ordinal arguments $(c,b,L)$ returning the **first genuine recorded answer at depth $i$**, defined below. Closure means that if the arguments are below $B$ and the answer exists anywhere below $\delta$, then it is below $B$.
* $E_{i+1}$ consists of members of $E_i\cap D_i\cap Q_i$ extendible as above for $T$ and the tagged $E_j,D_j,Q_j$ through $i$.
* At a limit take the intersection of the earlier $E_i$.

Only $E_j$ for $j\le i$ appear in the definition of genuine service at depth $i$. Thus the recursion makes sense. The combined-predicate argument and intersections of clubs show that every $E_i$, including $E_\rho$, is stationary. Critical points for the combined predicate are inaccessible, for example by deriving a measure from an embedding of sufficiently high rank.

**Precise convention for $D_i$.** Use $L_{\omega_1,\omega}$ formulas over $(V_\delta,\in,T)$ throughout this countable recursion. A countable list of earlier unary formulas gives one tagged predicate by a countable disjunction. To express extendibility, name bounded restrictions of that predicate by sets via their membership definitions and use first-order satisfaction for the resulting set-sized structures. Limits take countable conjunctions. To define $D_i$ take the countable fragment consisting of the formulas defining the $E_j$ through $i$ and all subformulas. Require agreement for every formula in this fragment at all arguments in $V_B$. This is expressed by relativizing each formula to $V_B$ and taking the conjunction of the agreement assertions. This prescription applies successively to earlier $D_j$ definitions inside later formulas. All formulas are built externally by well-founded recursion.

The agreement set contains a club, by closing ranks under witness bounds for the existential subformulas. Indeed $|V_B|<\delta$, so the ranks required at any one height are bounded below $\delta$. Closure points give agreement by induction on formulas. Agreement for the whole fragment is closed at limits by the same induction, since the finitely many arguments of each existential assertion already occur at one earlier height. Take those agreement points above $\omega_1$ that are limit ordinals. At inaccessible $B>\omega_1$ the local tests of $E_j$ are thus determinate from $T|B$ alone, whether or not $B$ belongs to $D_i$. No truth predicate for a proper class is needed.

## Choosing one graph per endpoint

A request $(i,c,b,L)$ has $i<\rho$, $c\le b$, and $b$ inaccessible. Give priority to smaller $i$, then smaller $\max(b,L)$, then lexicographically to $(b,c,L)$. At a fixed depth each request has fewer than $\delta$ predecessors of that depth.

A **genuine answer** at $Y$ is a graph $g$ with $Y$ inaccessible, $b,Y\in E_i$, and
$$
\begin{aligned}
 &g:V_{b+\omega}\longrightarrow V_{Y+\omega}\text{ elementary for membership},
 \quad \operatorname{crit}(g)=c,\quad g(c)>\max(b,L),\quad g(b)=Y,\\
 &g(T|b)=T|Y,\qquad
 g(E_j\cap b)=E_j\cap Y\quad(j\le i).
\end{aligned}
$$
The case $c=b$ is intentional. At inaccessible $b$ all earlier table entries belong to $V_b$, so the bounded table belongs to $V_{b+\omega}$. An answer is **recorded** if $T(Y)=g$. This finishes the definition of $Q_i$.

Construct $T$ by transfinite recursion on $B<\delta$, leaving slots empty except at inaccessibles above $\omega_1$. At such a stage, evaluate the defining formulas for $E_j$ in $(V_B,\in,T|B)$, getting approximations $E_j^B$. Consider requests with $c,b,L<B$. To test a graph at $Y\le B$, use the displayed conditions with these approximations, omitting only the test $Y\in E_i^B$ when $Y=B$. Use the ambient universe to check graphs and elementarity. Choose the first request with a candidate at $B$ and no earlier recorded graph passing the tests **now** for the same request. Enter any one such candidate, breaking ties by a fixed well-order. Otherwise leave the slot empty. The check at $Y=B$ uses only $T|B$.

At $B\in E_i\cap D_i$ the tests through depth $i$ are correct for every request at those depths, including the comparison with earlier slots. Indeed $B$ belongs to every required $E_j$ and all the needed approximations agree below $B$. If a depth $j<i$ wins, its first genuine recorded answer is now at $B$. But $B\in Q_j$, contradicting closure. At depth $i$ itself any one request can win at most once at such correct stages.

**Availability.** If $b\in E_i\cap D_i$ and $c\le b$ is in $E_{i+1}$, there is a genuine recorded answer for every $L$. Take embeddings at $c$ preserving the indicated predicates at arbitrarily high source ranks above $b+\omega+1$ and $L$. The images $B$ of $b$ are unbounded and lie in $E_i\cap D_i$. Restriction through $V_{b+\omega}$ gives a candidate at $B$, including the bounded predicate equalities by elementarity. If no genuine answer were ever recorded, each such stage would have to serve a same-depth predecessor for the first time genuinely. Fewer than $\delta$ predecessors cannot account for unboundedly many stages. The recorded answer obtained this way need only carry the **strictly earlier** table to the strictly earlier table at its target. This argument does not assert that an externally chosen embedding must itself occupy its image slot.

There are unboundedly many empty slots in $E_\rho$. For instance take points there also in every $D_i\cap Q_i$ for $i<\rho$. Any winner would be a first genuine service contradicting its own closure club. These slots give the two initial points.

## Finite closure

Work with jumps indexed by actual ordinals, using $A_f$ for the last input and $B_f$ for its image. The same graph provides a jump by restricting its ordinal action through $A_f$. For $B_g<A_f$ set $f*g=f(g)$. We use only the jump laws listed in [the reference statement](squares.md#reference-statement-and-pruning) for the following two lemmas.

**Finite generation.** Close finitely many labels under eligible products. Any genuine new child $h=f*g\ne g$ satisfies $A_f<B_h<B_f$ because $B_g$ must be moved. If the closure were infinite, some copier would have infinitely many genuine children. Indeed, assign each new label to a left parent in an earlier generation. Finite branching with finitely many roots and no infinite branch would give a finite forest. Choose the least domain $t$ of a copier with infinitely many genuine children.

Every label ending below $t$ can be generated with only copiers of domain below $t$. In a shortest term for such a label inspect the left spine. If there is a copier $p$ of domain at least $t$, take the one closest to the result, so the term is
$$
 ((p*g)*r_1)\cdots*r_k.
$$
If $k=0$ a low endpoint forces fixation. Otherwise $p(A_g)<t$, so $A_g<c_p$. Slide $p$ to the outside by distributivity. At each step the current copied domain is below $t$ and fixed, so the next right operand ends below that fixed domain, is fixed by $p$, and the inner product is legal. At the end the small endpoint again erases $p$, contradicting shortest length. If all spine copiers have small domain, the right operands end below $t$, so induction on term size handles them. The closure using only those smaller-domain copiers is finite by the same forest argument and minimality of $t$. Yet it contains every possible right operand at $t$, a contradiction.

The point closure of finitely many seed points under finitely many such maps is finite. Along any strictly increasing evaluation path, each jump can move a point at most once, since its first move leaves its domain behind.

## The short-domain cutoff

Start with a closed finite system through $M$, meaning its old points include all jump data and are closed under evaluation, with labels closed under products. Adjoin finitely many generators at old critical points and old domains whose **every moved value exceeds $M$**. Close labels and points. No new point at most $M$ appears.

The [earlier argument][J] inferred $f(A_g)=A_g$ from $f(A_g)\le M$. That inference needs a hypothesis on $f$ because an old copier can move a domain to another old point. The following factorization supplies the missing step.

Call a row high if all its moved values exceed $M$, regardless of its domain. By induction on terms, every label is high or is an old label preceded by a string of high left multiplications, each fixing the old label's domain point. In particular every label ending at or below $M$ is old, since all high multipliers giving a low endpoint fix the operand by low fixation.

For $h=f*g$ there are three cases.

1. If $A_h>M$ then $h$ is high.
2. If $A_h\le M$ and $f$ is high, it fixes $A_g$ and the whole prefix through it. Hence $h(i)=f(g(i))$ there. If $g$ is high so is $h$. Otherwise append $f$ outside the representation of $g$.
3. If $f$ is not high, let $f_0$ be the old inner label in its representation. Then $B_g<A_f=A_{f_0}\le M$, so $g$ is old by induction. Each outer multiplier fixes $A_{f_0}$ and hence $g$. Distribute all multipliers to the outside to obtain the same string acting on the old $f_0*g$. If the new domain is above $M$, case 1 applies. Otherwise this string takes $A_{f_0*g}$ to a point at most $M$. All its maps are extensive and high, so **each fixes this domain as well**. This last inference uses the final low value. In general $f_0(A_g)$ can exceed $A_{f_0}$.

Every label thus sends old points to old points whenever the output is at most $M$. For a high row this is fixation. For the other rows use the representation, the square at each fixed domain, and the fact that a final low value means each high multiplier fixes the intermediate output. All the new generator data below the cutoff were old. Product data are evaluations, and a high input cannot give a low output. Induction gives the claimed point cutoff.

## Extending a history

A realization at depth $\alpha\le\rho$ has a finite set of selected points, all in $E_\alpha$. Each selected point with an occupied slot indexes a selected graph and conversely. These labels are closed under application and their data and evaluations are selected. Require the membership-elementarity, jump and table equalities from genuine service for every selected graph, with preservation of $E_j$ on the bounded predicates for $j<\alpha$. No original request parameter $L$ is retained. Old tables in the history are the previously renumbered systems. Start with two empty slots as above.

For $\beta<\alpha$, all selected points are in $E_{\beta+1}$. For each pair $c\le b$ of selected points choose a genuine recorded graph of depth $\beta$ with these parameters and $L$ the old maximum. This is possible since $E_{\beta+1}\subseteq E_\beta\cap D_\beta$. Adjoin these graphs and close under application and evaluation. By the lemmas this is finite and adds points only above the old maximum.

Here is why the closure gives the required graphs and preserved predicates. For $B_g<A_f$ the graph $g$ and the rank structures needed to check its elementarity fit below the inaccessible $A_f$. The table equation for $f$ gives
$$
 T(f(B_g))=f(g).
$$
All the bounded requirements for $g$, using the table below $A_f$ and the predicate cuts there, transfer to $f(g)$ by membership-elementarity of $f$. In particular the equalities for the **entire** bounded predicates transfer, so a copied map preserves them even outside the range of the copier. The critical point, domain, endpoint, square and distributivity follow by evaluation of graphs under $f$. Graphs are distinct when required by injectivity and are fixed if their endpoint is below the critical point. The old labels preserve the predicates through $\beta$ because $\beta<\alpha$, as do the new ones by genuine service. Proper evaluations therefore preserve membership in $E_\beta$, and terminal values are in $E_\beta$ by service or transport of endpoints.

For a proper input $i<A_f$ the table equation says $T(f(i))$ is occupied iff $T(i)$ is, with value $f(T(i))$ in the occupied case. A terminal evaluation lands at a selected graph. Every added point arises by evaluation, including the data of products. Thus every occupied selected slot still indexes a selected graph. We have a realization at depth $\beta$.

## Reading the lists and concluding the rank argument

Renumber the selected points in increasing order. At an empty slot $y$ put $S_y=[0,y)$. At an occupied slot $y=B_f$ take the images under $f$ of the selected points strictly below $A_f$, using renumbered indices. Then $d_y$ is the index of $A_f$ and the row lists the proper images, the terminal image $y$, and then repeats the index of the critical point. All moved values lie beyond the domain, so the required trace condition holds.

For $x,z<d_y$ verify the row law. An empty outer slot acts identically on the prefix, which is closed because $xz\le x$. For an active outer row, an empty inner slot stays empty and the equation follows from preservation of minimum. An occupied inner slot is copied by application. For $z$ through its last input use the square, and above that input use transport of domain and critical point. The old rows persist under renumbering by the cutoff and the uniqueness of the graph at an occupied slot. The requested witnesses have their first moved values above the entire old segment. Thus each extension is an edge of the countable tree.

If that tree is well founded, induction on $\alpha$ gives rank at least $\alpha$ to every node with a realization at depth $\alpha$. From the two initial empty slots the root therefore has rank at least the arbitrary countable $\rho$. This contradicts countability of its rank, proving the infinite-family assertion. Taking finite histories directly requires only finite predicate depths for the finite-round consequence, since each extension supplies all pairs from the preceding stage.

[H]: https://arxiv.org/pdf/1606.03778#page=7
[P]: ../table-variants/priority.md
[J]: ../../program/quantifier-tradeoffs/Jumps.md
