> **Provenance.** Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/mp-width.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Full domains in the moving-point principle

26 December 2026 · Follow-up to *Moving points under copied maps* · Proof draft

**The full-domain requirement does not get MP past a measurable.** There is a construction of the stronger $\mathrm{MP}^+$ using only finite orders of subtlety. It also works if different paths between the same endpoints must give different answers at one common point, and if the auxiliary rows must be carried forward under every available copy. Section 7 gives a stronger test in which the copied receiver actually acquires new starting points in the gap between two transported ones.

The argument uses the exact definitions in §§1–2 of [supercompact-moving-points.md](supercompact-moving-points.md). Below I restate the requirements used in the proof. The old supercompact proof can be replaced in its entirety.

## 1. Calibration

Write $S_k$ for the assertion that a $k$-subtle cardinal exists. Distinguish the single assertion $S=\forall k\ge1\ S_k$ from the theory $T=\mathsf{ZFC}+\{S_k:k=1,2,\ldots\}$ with one axiom per standard positive integer.

**Theorem.** For a final block of size $n\ge4$, one $(n-1)$-ineffable cardinal suffices for every instance of $\mathrm{MP}^+$, with no bound on the arity or complexity of the finite test. In particular $S_n$ suffices. For MP with $n$ slots use a final block of size $n+2$.

Combining the theorem with the lower reduction in §3 of the earlier note gives, over ZFC,
$$
 S\ \Longrightarrow\ \mathrm{MP}^+\ \Longrightarrow\ \mathrm{MP}
 \ \Longrightarrow\ \operatorname{Con}(T).
$$
The last arrow uses the argument after Lemma 5.3 in [Friedman's paper](https://arxiv.org/pdf/math/9811187), culminating in Theorem 5.91. The upper bound uses the hierarchy facts in Theorems 2.1–2.3 of the same paper. In particular an $n$-subtle cardinal has smaller $(n-1)$-ineffables, and the cardinal used here is strongly inaccessible. This is a pair of bounds. It is not an equivalence of the two end statements.

**Consequence.** Put $M=\mathsf{ZFC}+\text{“a measurable cardinal exists”}$. If $M$ is consistent, then even $\mathsf{ZFC}+\mathrm{MP}^+$ cannot prove $\operatorname{Con}(M)$. Indeed $M$ proves $S$. To see this directly, a normal measure on $\kappa$ homogenizes binary colorings of increasing tuples of any fixed finite length on a measure-one set, by induction and diagonal intersection. For a regressive list $F(a)\subseteq\min a$, homogenize the bit $\xi\in F(a)$ separately for each $\xi<\kappa$ and intersect diagonally. This gives coherence on a measure-one set and thus $k$-subtlety for every finite $k$. The proof is uniform in $k$. A proposed implication to $\operatorname{Con}(M)$ would therefore violate Gödel's second incompleteness theorem for $M$.

## 2. What has to be built

The table has one point per level and move tokens on those same levels. Write $h$ for level, $D_x$ for domain, $x[t]$ for application. A move $x$ sends its first moved point $p_x$ to $q_x>p_x$, fixes everything strictly below $p_x$, takes inputs strictly below $q_x$, and gives outputs strictly below $h(x)$. It is injective, respects points and moves, preserves and reflects level comparisons, and carries levels and endpoints along with their tokens. A wide move takes **every** token through some level.

For a move $y$ and any token $z$ in $D_x$, with $y\in D_x$, definedness of $y[z]$ is equivalent to that of $x[y][x[z]]$. When defined,
$$
 y[z]\in D_x,\qquad x[y[z]]=x[y][x[z]]. \tag{1}
$$

For $U$ set $I(U)=\{L\in D_U:L\text{ a move},\ q_L=p_U\}$. There is a tested set $A_U\subseteq I(U)^r$ closed under coordinate reselection. A row $a$ has height $H(a)=\max_j p_{a_j}$. A fixed Boolean test of point equalities using application, starting points and earlier scores is applied to $U,a$ and $t$ rows of strictly smaller height with their scores. A successful group nominates the starting point of the first entry of its first row. The score $f_U(a)$ is the least nomination, defaulting to $H(a)$. Undefined expressions fail an equality. Copies must transport scores whenever both rows are present,
$$
 f_{x[U]}(x[a])=x[f_U(a)]. \tag{2}
$$

For $\mathrm{MP}^+$ we will produce successive increasing point lists $P_m$ of lengths $m=1,\ldots,n$ and moves $d^m_i$ sending $P_{m-1}$ onto $P_m$ with slot $i$ omitted, starting at slot zero. In a row the domains coincide, the first moved point is the first of $P_{m-1}$, and neighbors $i,i+1$ agree below slot $i$ of the source list. We need the actual token equations
$$
 d^{m+1}_i[d^m_j]=d^{m+1}_{j+1}[d^m_i]\qquad(0\le i\le j<m). \tag{3}
$$
There must be a wide edge between the two points of $P_2$ whose successive copies are all wide, with the last edge of $P_3$ able to copy the first. The finite core $K$ consists of all tokens generated by that edge, the first point and the copiers under application, levels and endpoints. Each $A_U$ for a move $U\in K$ must contain $(I(U)\cap K)^r$.

## 3. The construction that removes supercompactness

### 3.1 Blocks with one edge per pair

Index blocks by ordinals $i<\kappa$. Block $B_i$ begins with a point $p_i$. After it put one level for each $a<i$, in increasing order of $a$, with a point $h_{ai}$ and the move $W_{ai}$ at that level. Put a separate level $G_i$ after the whole block and before the next one. It holds a point and additional moves specified below. The $G_i$ levels are outside the blocks. Use the vertex notation $p_i$ here for the initial point of a block, and keep $p_X$ for the start of a move $X$.

For $i<j$ let $W_{ij}$ take **everything** through the end of $B_i$, including all earlier $G$ levels. Fix everything before $p_i$. On the block itself set
$$
 p_i\mapsto p_j,\qquad h_{ai}\mapsto h_{aj},\qquad
 W_{ai}\mapsto W_{aj}\quad(a<i). \tag{4}
$$
All outputs precede the level of $W_{ij}$ because the slots for $a<i$ precede slot $i$ in $B_j$. In the infinite construction the full domain through $B_i$ may have no last level. Its intersection with a finite table containing $p_i$ always has a last level, exactly as required by the finite definition.

Why does (1) hold? If the inner move is earlier than $p_i$, its entire graph is fixed. For an inner $W_{ai}$, the old and new domains are identical, through $B_a$, and are fixed pointwise by $W_{ij}$. On $B_a$ the two successive replacements of the final index have the same effect as the direct one. Inputs outside that domain stay outside it. This proves both (1) and reflection of definedness.

In particular
$$
                     W_{jk}[W_{ij}]=W_{ik}.
$$
A finite picture already explains the issue. To copy every earlier graph, a move only needs room for a copy of each earlier slot in its target block. The target acquires one more slot for the move itself. Full domains impose no requirement to encounter an unrelated move *inside* the moving part of the block.

### 3.2 A second construction that separates all paths

One might hope that requiring different routes from $i$ to $j$ to act differently kills (4). The following replacement works with the rest of the proof unchanged.

Have one move $W_\sigma$ for every nonempty path of positive length, meaning a strictly increasing finite list of at least two ordinals. Its start and target are the points for its first and last vertices. Write $\tau*\sigma$ for concatenation with the shared vertex written only once.

Begin $B_j$ with $p_j,e_j$. Then for each $i<j$ in increasing order insert a subblock $C_{(i,j)}$. Recursively, for any path $\sigma$ starting at $i$, the subblock $C_\sigma$ consists, in order, of

1. an opening point $o_\sigma$,
2. the subblocks $C_{(a)\smallfrown\sigma}$ for $a<i$ in increasing order,
3. a closing level containing the point $h_\sigma$ and the move $W_\sigma$.

This is well-founded recursion on the first vertex, even for infinite ordinals. For a path $\sigma$ from $i$ to $j$, use the same full domain through $B_i$, fixing all earlier tokens. Set
$$
 W_\sigma[p_i]=p_j,\qquad W_\sigma[e_i]=o_\sigma.
$$
Send the opening, closing point and move of every path $\tau$ ending at $i$ to their counterparts for $\tau*\sigma$. The whole part of $B_i$ after $e_i$ fits strictly between the opening and closing of $C_\sigma$. Thus every output lies below the operator. The check of (1) is now associativity of concatenation. In particular
$$
 W_\sigma[W_\tau]=W_{\tau*\sigma}.
$$
Choose the one-edge paths as the distinguished edges. Every path made from them can be evaluated either by copying graphs or by successively moving the same point. For fixed endpoints $i<j$ the answers on $e_i$ are all distinct opening points. On $m$ ordered vertices this gives $2^{m-2}$ distinct answers between the extremes.

There is even a test point generated by the table operations alone when an earlier vertex $a<i$ is available. Use the level of $W_{(a,i)}$. The outputs are the distinct closing points $h_{(a,i)*\sigma}$. Thus the distinction need not depend on naming an extra marker.

### 3.3 Why every local score survives

In the infinite structure use all rows $I(U)^r$. For every row with a nondefault score, also select one group of lower witnesses attaining it. Use lexicographically least witnesses according to a fixed well-order on the tokens. Call this group the support of the row. The support is extra proof data and is not part of the proposed finite principle.

At any stage first build $B_i$ from the previous blocks and intervening levels, then build $G_i$. At $G_i$ include a tagged copy of **every** partial map on tokens strictly before that level satisfying the move axioms, (1), (2), and the following additional condition. For every receiver and every row whose entries and receiver are in the domain, carry the chosen support to the chosen support at the image, including all of its entries in the domain. Require default status to agree as well. All these checks concern lower receivers and their lower images. At a limit use the union of the earlier stages. All individual tokens and bounded segments can be coded in $V_\kappa$, using a fixed well-order of $V_\kappa$ for witness choices. Strong inaccessibility bounds the size and rank of each bounded part of this construction strictly below $\kappa$.

Compute the local scores and supports of each newly added move by well-founded recursion on row height. Its own graph is already given. All its arguments and possible applications have been constructed. In a block, moves output only tokens strictly below themselves, so one may process the levels in order.

**The essential check is for the prescribed wide moves**, which could not simply be discarded if they failed the score requirement. Let $X$ be one of these moves starting at $p_i$, and let $Y$ be any move in its domain. If $Y$ is earlier than $p_i$, everything concerning it is fixed. Otherwise $Y$ ends at $p_i$ and starts at some $p_a$ with $a<i$. In the latter case, in both constructions,
$$
 D_{X[Y]}=D_Y,\qquad X\upharpoonright D_Y=\mathrm{id},\qquad
 I(X[Y])=I(Y). \tag{5}
$$
In fact the domain is the full segment through $B_a$. The intervening levels $G_l$ do not affect these identities.

Induct on the maximum starting point in a row of $I(Y)^r$. The lower scores agree by induction. Every term in the test transports by (1), endpoint transport and domain closure, and undefinedness is reflected. The available lower rows are **literally the same** on both sides. Hence the same groups succeed and give the same nominations. The score is identical and the least witnessing group is identical. This proves the required preservation of scores, default status and supports for the block moves.

The same reasoning permits terms comparing move tokens, their levels, and definedness, in addition to the point comparisons of the original question. The reason is the equality of available inputs in (5).

## 4. From the blocks to the full copying equations

Here are the details of the finite-order indiscernibility argument. They avoid any assumption that a whole class of embeddings has been supplied. Use an $(n-1)$-ineffable $\kappa$ and the structure just built through all stages below $\kappa$.

Name the point and move sorts, level map and order, evaluation graph, endpoints, scores, support data and the function selecting the direct edge on pairs of vertex points. Include a well-order and Skolem functions. Starting at $m=2$ and ending at $n$, do the following in succession.

* For two increasing lists $a,c$ of $m-1$ vertex points, attempt the term substitution $a\mapsto c$ on the Skolem hull of $a$ together with every token strictly below $a_0$, using the current language. The hull on the other side uses the same low parameters.
* If this gives an isomorphism satisfying the move and support conditions, store its graph as a move at the first $G_i$ strictly above its domain and range. If it fails, or is unbounded, use a default token instead. Denote this total function by $F_m(a,c)$.
* Name $F_m$ in the next expansion and Skolemize again.

These are external choices of functions on an already constructed set. All admissible graphs already have tokens at the $G$ levels. No Skolem language has to compute its own shift.

### Why only finite-order ineffability is needed

Put $k=n-1$. All expansions together are countable. Fix injective ordinal codes below $\kappa$ for a formula of the final language with a finite tuple of token parameters, including its number of free vertex variables. There is a club $C$ of indices $\gamma$ such that

* the part strictly below $p_\gamma$ is closed under the Skolem functions, and
* every code involving only parameters strictly below $p_\gamma$ is below $\gamma$.

Indeed take simultaneous closure points of the bounds furnished by regularity on the images of bounded segments. We can use limit indices throughout.

For $s\in[\kappa]^k$, let $F(s)\subseteq\min s$ contain exactly the codes below $\min s$ whose formulas, with their coded parameters, hold on the corresponding **initial sublist** of the vertex points indexed by $s$. Use arities at most $k$. By $k$-ineffability there is a stationary $H$ on which
$$
 F(s)\cap\min(s\cup t)=F(t)\cap\min(s\cup t)\qquad(s,t\in[H]^k).
$$
Use indices in $H\cap C$. Any two increasing lists of equal length at most $k$ have the same type over all parameters lying below both first points. Pad the lists on the right to length $k$ and use the bound on the code. This proves exactly the low-parameter indiscernibility required for the finitely many expansions. No homogeneity at unbounded tuple lengths was used.

### The actual maps

Choose successive lists $P_1<\cdots<P_n$ of these points of lengths $1,\ldots,n$. Set
$$
 d^m_i=F_m(P_{m-1},P_m\setminus\{P_{m,i}\}).
$$
All substitutions succeed. Indiscernibility gives well-defined hull isomorphisms, and the lower parameters are fixed. The source hull is below the first target point by Skolem closure there. This gives the required domain bound. Source and target hulls have cardinality below $\kappa$, hence are bounded. The language ensures closure under endpoints, levels, evaluation, scores and supports, as well as their preservation. Thus these are moves at $G$ levels. For one row the source domains coincide.

For neighboring omissions $i,i+1$, write a common input below slot $i$ of the source as a term. Its image under the substitution giving the smaller target in slot $i$ lies below that target. Name this value as a parameter in the assertion giving the value of the term. The common target prefix, the value and all original low parameters lie below both varying suffixes. The suffixes therefore give the same truth value, proving agreement of the two maps at that input.

At row $m+1$, all parameters of $P_{m-1}$ are fixed and $P_m$ is the generator list. The function $F_m$ is named, so this hull contains each $d^m_j$. For $i\le j$, either side of (3) is $F_m$ on the same source and the same target list, obtained by omitting slots $i,j+1$ in $P_{m+1}$. This proves equality of graph tokens. The named edge function likewise guarantees that all chronological copies of the original edge are the chosen direct edges. After finite restriction every direct edge is wide, and $W_{jk}$ takes $W_{ij}$ as input. This supplies the required triangle.

For the short MP take the last two lists of sizes $n+1,n+2$, using the last two vertices of each as anchors. The edge joining the anchors receives all the edges from the earlier vertices to the first anchor. Omitting any nonanchor in the larger list gives exactly the required common receiver and one-slot deletion of its incoming list.

## 5. Finite extraction, including transport of auxiliary rows

**Local finiteness.** The following proof uses just the table axioms and well-ordered levels. Given finitely many moves, let $W$ be their closure under all defined applications to one another. If for each $x\in W$ only finitely many members have height below $q_x$, then the trees starting from the seeds and following $x\mapsto x[y]$ with $y\in W$ are finitely branching. They have strictly descending heights and cover $W$ by following the left side of a generating term. Hence $W$ is finite.

Otherwise choose the least target $q$ of a member of $W$ below which infinitely many members have height. Call moves with target $<q$ low, the others high. From the low seeds follow these same trees keeping only low outputs. This gives a finite set $S$ by minimality of $q$.

Every low move is obtained from $s\in S$ by successively applying high moves that fix $q_s$ and everything below it. Induct on the generating term $x[y]$. A high $x$ with low output has to fix $q_y$ strictly below $p_x$, so simply append $x$ to the representation for $y$. For low $x$, represent $x$ by high copies of $s$. Since $h(y)<q_x=q_s$, these high moves all fix $y$. Reflect definedness back through them using (1) to get $s[y]$. The same sequence takes $s[y]$ to $x[y]$. Its final target is below $q$, so working backwards each high move fixes that target and all below it. Thus $s[y]$ is low and in $S$, proving the claim.

A final token of **height** below $q$ can discard high left factors since they had to fix their inputs. It is a seed or of the form $x[y]$ with low $x$. The representation of $x$ reduces this to $s[y]$ itself, because the high moves again fix any output below $q$. There are finitely many such choices by minimality and finiteness of $S$, a contradiction. Once moves are closed, add their endpoints, levels and any finite set of points. Closing points under moves is finite too. In a sequence of strict increases no move can be used twice, since it sends the point past its whole domain.

**Supports.** Close the named data to get $K$. In the path construction we can include any extra test markers as seeds as well. For each core receiver $U$ start with all rows from $I(U)\cap K$. Include coordinate reselections and the chosen support of every nondefault row, recursively. Bundle a row with all its reselections before descending into supports. Heights fall strictly from bundle to child, and branching is finite. Thus this uses finitely many rows. Close all their tokens, scores and the original core by local finiteness. Denote the resulting finite table by $D$. A wide block domain restricts to all tokens of $D$ at or below its highest retained level.

There is an optional improvement here. Inside this **already finite** $D$, close the set of pairs $(U,a)$ under the following operations until stable.

1. Reselect coordinates.
2. Include the chosen support, at the same receiver.
3. Include the image along every move in $D$ that acts on the receiver and all entries of the row.

To see why no missing support tokens are required, call a pair safe if its entire recursive support tree, including reselections, is in $D$. Initial pairs are safe. Every copy of a pair transports its whole support tree by definition of the infinite moves and the check in §3.3. Therefore forward images stay safe by application closure. This is a forward closure statement only. The argument does not assume that inverse images of support tokens belong to $D$.

Finally compute the scores in the finite table. Induct on row height for each receiver. All chosen witnesses are present. A lower score than the infinite one is impossible, since any successful group would also succeed in the infinite structure by the inductive hypothesis and full closure of $D$ under application. This also deals with negative tests. All scores are therefore exact and (2) holds. This completes the upper proof, even with forward closure of the tested rows.

## 6. Why requiring all rows fails

The previous note asked whether one could strengthen the principle by requiring all of $I(U)^r$ to be tested at every receiver. The answer is **no**, even with just three marked incoming moves, arity two and one witness row. There is a sharper obstruction describing mandatory omissions.

Take the final receiver $V$ of MP. Use lowercase letters for starting points of moves. In the following test the current ordered pair has starts $(a,b)$ and the candidate earlier pair has starts $(s,t)$. Let $v$ be its earlier score. Accept precisely if
$$
 (a<b\ \land\ a<s)
 \quad\lor\quad
 (b<a\ \land\ s<b\ \land\ t=b\ \land\ v=b).
 \tag{6}
$$
The nominee is $s$. Only lower rows may be used. This is an allowed test. For incoming moves $L,M$ the comparison $p_L<p_M$ is exactly $V[L][M[p_L]]=q_V$, since $V[L]$ takes $p_L$ to $q_V$ injectively. The equality $v=b$ likewise says that the copy of the move starting at $b$ hits $q_V$ at $v$.

Let $F$ be the finite set of starts appearing in tested rows at $V$, and $A$ the projection of the rows to their starts. Reselecting coordinates ensures all pairs $(s,s)$ for $s\in F$ are tested. Repeated starts make no difference because (6) depends only on the starts and earlier scores. Write $f$ for the projected score.

* If $(a,b)\in A$ with $a<b$, then $f(a,b)=\operatorname{succ}_F(a)$. Every $s$ strictly between $a$ and $b$ is available through $(s,s)$, and the default is $b$.
* If $(a,b)\in A$ with $b<a$, then $f(a,b)=\operatorname{pred}_F(b)$ if the predecessor exists and $(\operatorname{pred}_F(b),b)\in A$. Otherwise $f(a,b)=a$. Indeed $s<b$ with $f(s,b)=b$ is precisely the immediate predecessor, when that row exists.

Let the marked starts be $x_0<\cdots<x_{n-1}$ with $n\ge3$ and write $y=x_{n-1}$. Compare $(y,x_i)$ for $i<n-1$. Each pair of adjacent choices comes from the same source row by two neighboring deletions. The two results are either both nonregressive or both regressive with the same value. This follows from (2), order reflection and agreement of the copiers below the smaller source coordinate. Thus across the entire list either all are nonregressive or all have one common regressive score.

They cannot all have the same regressive score. The second could only have a regressive value at least $x_0$, whereas the first would need a value strictly below $x_0$. Hence every one of these scores is the default $y$.

**Mandatory omissions.** For each $1\le i\le n-2$ the point $z_i=\operatorname{pred}_F(x_i)$ exists and
$$
      x_{i-1}<z_i<x_i,\qquad (z_i,x_i)\notin A.
$$
Equality $z_i=x_{i-1}$ would put the forbidden pair on the required marked grid. In particular the table has at least $n-2$ extra distinct starting points, each in its own gap, with every representative of that pair missing. Even requiring all pairs with second coordinate a marked start and first coordinate taken from the tested field would make the principle false. All the moves with those extra starts are available as inputs to $V$. The obstruction is to testing their joint rows.

## 7. A copy can even gain fresh starting points in a gap

The weak upper bound still works with the following extra demand, for any specified finite number $N$. For every distinguished outer edge $X$ between vertices of the final block, we can exhibit a wide $Y\in D_X$ with two incoming moves $L_0,L_1$. The edge $X$ moves both their starts. The copy $X[Y]$ has at least $N$ incoming moves with distinct starting points **strictly between** the images of those starts and **outside** the image of the original starting points in $I(Y)$. All tuples on the indicated old and new inputs can be required to occur in the tested rows at their respective receivers.

Here $p_X< p_Y<q_Y$. This extra configuration sits inside the moving part of the outer edge. For a move $Y$ ending right at $p_X$, the observation in §8 applies. We use the actual point tests in MP. The richer language mentioned at the end of §3.3 is not needed or asserted for this extension.

### 7.1 One recursion describes the scores on path diagrams

Take the ordinary path diagram of §3.2 on any ordinal list of vertices, without any gap-level moves. Each path from vertex $a$ to vertex $b$ fixes earlier vertices, sends $a$ to $b$, and is undefined at later vertices. On a path ending before $a$ it acts trivially, on one ending at $a$ it concatenates, and on one ending later it is undefined. Consequently the endpoints of every defined move expression are determined by the endpoints of its arguments. Point terms beginning at vertices always stay on vertices, and their evaluation uses only the ordering and equalities of those endpoints.

At a receiver with endpoints $c<d$, the available starts are exactly the ordinals below $c$. There is a direct edge from each such start to $c$. Project an incoming tuple to its starts $a=(a_1,\ldots,a_r)$. For a test on this tuple and lower ones, $c,d$ play the role of just two distinct markers above $\max a$. Their actual values never enter. Every group of lower tuples of starts can be realized by direct edges. The score of a row therefore depends only on $a$ and agrees with a **single recursion** on $\kappa^r$, up to whichever vertex bound is present. This follows by induction on $\max a$ because the recursion never consults a tuple of equal or larger maximum.

In this projected recursion denote the score by $g(a)$. For a nondefault score let $s(a)$ be the lexicographically least group of lower tuples of starts attaining it. Otherwise let $s(a)$ be a default flag. Use the direct edges with those starts for supports. Thus all components of a nondefault support, and the nondefault score itself, are below $\max a$.

### 7.2 Choosing cutoffs that can move

There is an unbounded increasing sequence $\langle\alpha_i:i<\kappa\rangle$ of infinite limit ordinals below $\kappa$ with the following property. If $i<j$, replace **every occurrence of the maximum** $\alpha_i$ of a tuple by $\alpha_j$, leaving smaller coordinates fixed. Then

* default stays default,
* a nondefault score stays at the same ordinal,
* the entire chosen group of nondefault witnesses stays at the same ordinals.

To prove this use just 1-ineffability of $\kappa$, available from the assumption in §1. For each $\alpha$ code the following information by a subset of $\alpha$. For every nonempty pattern of positions occupied by the maximum $\alpha$ and every assignment of smaller ordinals to the remaining positions, record either a positive default flag or the score together with the full chosen witness group. Use a fixed injective coding of finite data into $\kappa$ and retain codes below $\alpha$. On a club of closure points every relevant record fits below $\alpha$, since the maximum is represented by its positions, not by the ordinal $\alpha$ itself. On an ineffability-homogeneous stationary set intersected with this club, the entire smaller record still occurs at the larger ordinal. Each argument has a unique record. This proves the three assertions, even though new competing witnesses have been made available.

### 7.3 Inserting an internal diagram into each moving block

Inside the construction of §3.2, between $p_i$ and $e_i$, insert a diagram $H_i$ on the local vertices
$$
                       [0,\alpha_i)\ ,\quad \alpha_i,\ \alpha_i+1,\ \alpha_i+2 .
$$
These are indices internal to $H_i$. Use the path construction for them as in §7.1. An internal move also fixes every token preceding the diagram. It is wide through its local starting block.

For each outer path from $i$ to $j$, map $H_i$ into $H_j$ using the increasing injection
$$
 \xi\mapsto\xi\quad(\xi<\alpha_i),\qquad
 \alpha_i+b\mapsto\alpha_j+b\quad(b=0,1,2).
$$
Apply the injection to every vertex of every local path, including its opening and closing points and its move token. The order of subblocks is respected, since the predecessor order is respected at each branching. This part of the image lies strictly between $p_j$ and $e_j$, hence below the opening of the outer path. The injections compose for $i<j<k$.

**Checking the maps.** Internal evaluations transport because the injections preserve and reflect endpoint order, commute with concatenation, and preserve and reflect membership in the domain through each local starting block. Earlier fixed inputs remain before both diagrams. When one outer move copies another, the new part of (1) on internal tokens follows from composition of the injections. All the previous domain and height checks remain valid.

**Checking the scores.** Only internal paths can be incoming moves at an internal receiver. Earlier blocks have heights too small to target a local vertex. All outer moves in the current block have heights past the diagram. Thus §7.1 applies exactly. A tuple at an internal receiver has maximum start at most $\alpha_i$, since its starts must be below the receiver's start, which itself needs a strictly higher target. Below $\alpha_i$ nothing in the projected calculation changes, and at $\alpha_i$ use §7.2. This checks both scores and support transport under outer moves. Under internal moves they follow from (5) and the canonical direct representatives. For the other receivers the checks in §3.3 are unchanged. Now add the gap-level moves with these support choices and repeat §§4–5.

**The extra inputs.** Take an outer edge $X$ from $i$ to $j$. In $H_i$ use the edge $Y$ from $\alpha_i+1$ to $\alpha_i+2$ and the incoming edges from $0$ and $\alpha_i$. In $H_j$ their transported starts are the local $0$ and $\alpha_j$. All the vertices in $[\alpha_i,\alpha_j)$ are new starts between them. The edge from each of those vertices to $\alpha_j+1$ belongs to $I(X[Y])$. None of these starts is the image of an old incoming start. Choose $N$ of them and include the indicated old and new tokens in the finite extraction as extra seeds before choosing the scored rows. This works simultaneously for finitely many outer edges.

There is a limitation worth making explicit. These new witnesses are allowed to compete, but the choice of cutoffs was made so that they never beat the old selected support at a transported tuple. This proves an existence result for this additional configuration. It does not say that arbitrarily prescribed new competitors can be inserted.

## 8. What remains

Requiring selected rows to travel forward, making every path distinguishable and adding arbitrarily many new tested starts as in §7 all fit under the finite-order upper bound. Requiring all rows fails by §6.

On the original incoming triangle $q_Y=p_X$, the axioms themselves force $X$ to fix all of $D_Y$, since its elements are below $q_Y$. In the original supercompact construction the domain of $Y$ was an initial segment with cutoff below $p_X$, and the cutoff was fixed too. On the different configuration $p_X<p_Y<q_Y$, §7 shows why testing for new inputs is still insufficient.

I would stop using the number of available inputs or distinct histories as the main measure of strength here. The construction preserves a selected witness for every nondefault score. A more discriminating question is how much of the upper proof survives when one has to replace that witness. A configuration worth testing has $p_Y<p_X<q_Y$, $p_X\in D_Y$ and $Y\in D_X$. Both maps move $p_X$, and $X$ fixes the start of $Y$ while moving its target. This differs from both the original incoming triangle and the nested example of §7. It remains to find a natural score requirement there that can force a change of witness. Simply demanding a lost witness for every rule would fail for rules with no nondefault scores. With forward row closure, any witnessing group lying entirely in the copier's domain must also survive. Any new proposal has to respect those constraints and needs its own existence proof.

### Finite checks

The accompanying [check-mp-width.py](check-mp-width.py) checks the block moves and (1) on seven vertices in both constructions, including 120 path evaluations in each. The flat finite check also includes a marker after each initial point, transported to the corresponding marker. The path version has 120 move tokens, 254 levels and 1,654 defined squares. The nested version of §7 with finite sample cutoffs 1, 2 and 3 has 98 moves and 232 levels. It passes 100,386 defined squares and the tests for new starting points. This checks only the structure of the nested maps, not the infinitary choice of cutoffs that preserves scores. The script also exhausts 83,233 projected coordinate-closed domains with a marked triple on fields of up to six starts. Of these, 16,612 pass the necessary two-row slide test, and all have the predicted omissions. Passing this one test is not sufficient for MP. The program does not check the infinitary proof.

### References

* Harvey M. Friedman, [*Finite functions and the necessary use of large cardinals*](https://annals.math.princeton.edu/articles/13028), Annals of Mathematics 148 (1998), 803–893. [Full text](https://arxiv.org/pdf/math/9811187). See pp. 816–817 for the hierarchy used in §4, pp. 839–841 for the lower reduction's entry point, and p. 892 for Theorem 5.91.
* The earlier note [supercompact-moving-points.md](supercompact-moving-points.md) contains the original statements, the reduction from the recursion in Friedman's Lemma 5.3, and an alternative upper proof via supercompactness. The new argument here concerns the strength actually needed for those finite statements.
