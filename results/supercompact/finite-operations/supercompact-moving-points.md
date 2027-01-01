> **Provenance.** Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/supercompact-moving-points.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Moving points under copied maps

Research note · 26 December 2026 · Proof draft for review

Here is one finite principle, **MP**, with two bounds. Working in ZFC, the arguments below give

$$
\text{a supercompact exists}\ \Longrightarrow\ \mathrm{MP}^+\ \Longrightarrow\ \mathrm{MP}.
$$
$$
\mathrm{MP}\ \Longrightarrow\ \operatorname{Con}\!\left(\mathsf{ZFC}+\{\exists\text{ a }k\text{-subtle cardinal}:k=1,2,\ldots\}\right).
$$

The consistency implication uses Harvey Friedman's published work. The direct reduction here is to his Lemma 5.3. I have no reversal near supercompactness. The lower proof uses the copying equations and a greedy recursion borrowed from Friedman. It leaves out the specific requirement that a move be available on a whole lower part of the table. That requirement is where the upper proof uses supercompactness.

## The idea in one example

A move can act on a point or on another move. If it acts on both, the two results fit together by
$$
x[y][x[t]]=x[y[t]].
$$
Brackets associate to the left. The left side tests a **copied move at a moved point**. Off the diagonal we can also ask what $x[y]$ does at $z[t]$.

Imagine three points $a<b<c$ and one move $b_*$ from $u$ to $v$. Three copiers take the same pair $(u,v)$ to $(b,c),(a,c),(a,b)$ respectively. The three copies of $b_*$ therefore move $b$ to $c$, $a$ to $c$, and $a$ to $b$. We require that the first copy can actually be applied to the third as a whole. This gives a second way to obtain a move from $a$ to $c$. There is no requirement that these two moves from $a$ to $c$ coincide.

The test at $a$ now distinguishes the first and third copies of $b_*$. The first fixes $a$ and the third moves it. For example, take $a$ to be the image of $u$ under the middle copier. The short principle in §1 uses one list of incoming moves. The stronger version in §2 makes triangles like this fit together. Both must survive an arbitrary finite rule for scoring tuples of incoming moves.

## 1. The finite statement

### The table

There are finitely many levels in a linear order, with one **point** at each level and any finite number of **moves** there. Identify points with their levels. Write $h(t)$ for the level of a token, meaning a point or move. The only operation is partial application $x[t]$, with a move on the left. Write $D_x$ for its domain.

* A move $x$ has a first moved point $p_x$ and sends it to $q_x>p_x$. It fixes every token strictly below $p_x$. Every input is strictly below $q_x$ and every output is strictly below $h(x)$.
* It is injective, preserves the two kinds of tokens, and preserves and reflects level order, including ties. With an input $t$ it takes its level as an input, and $x[h(t)]=h(x[t])$.
* If $y$ is a move in $D_x$, then $p_y,q_y$ belong to $D_x$ and $x[y]$ has endpoints $x[p_y],x[q_y]$. For $y,t\in D_x$ with $y$ a move, $y[t]$ is defined iff $x[y][x[t]]$ is. When defined, $y[t]\in D_x$ and
$$
x[y[t]]=x[y][x[t]]. \tag{1}
$$

A move is **wide** if its domain consists of every token up through some level. Membership of a move in a domain thus has real content when the acting move is wide.

### What gets scored

A move $U$ can inspect its **incoming moves**
$$
 I(U)=\{L\in D_U:L\text{ is a move and }q_L=p_U\}.
$$
Thus $L$ moves a point to the very point that $U$ moves next, and $U$ can copy $L$ itself. Every copy $U[L]$ starts at $p_L$ and sends it to $q_U$, by (1). Here is a useful test on a point expression $z$.
$$
             \mathcal H_U(L,z)\quad\Longleftrightarrow\quad U[L][z]=q_U .
$$
An undefined application means a miss. Since the move is injective, this is a hit exactly at $p_L$. In particular we can have one move supply the graph and a different one supply the point.
$$
 \boxed{\quad U[L][M[p_L]]=q_U\quad\Longleftrightarrow\quad p_L<p_M
      \qquad(L,M\in I(U)).\quad} \tag{2}
$$
Indeed $M$ fixes $p_L$ exactly in this case. At or above the start of $M$, the point either moves to at least $p_U$ or falls outside its domain. This is a comparison of two histories, with a simple explanation for why it works.

The input gives positive integers $r,t$, and a finite test $R$. For each $U$ the table comes with a finite set $A_U\subseteq I(U)^r$ of rows, possibly empty. With a row include all rows obtained by reselecting its coordinates in any order with repetitions. Put $H(a)=\max_j p_{a_j}$.

**Rule.** Score each row $a$ by a point, from lower rows upwards. Look at $t$ earlier rows $b_1,\ldots,b_t\in A_U$, each with $H(b_j)<H(a)$. If
$$
 R(U,a,b_1,\ldots,b_t,f_U(b_1),\ldots,f_U(b_t))
$$
holds, they nominate the start of the first move of $b_1$. Give $a$ the least nominated point, or $H(a)$ if there is none. A test is a Boolean combination of equalities of point expressions. Start an expression with the first moved point of any move entry of the displayed rows, the first moved point of $U$, or an earlier score among those displayed. Apply any finite sequence of move expressions formed from $U$ and the row entries by partial application. The empty sequence is allowed and $q_U=U[p_U]$ is available this way. No order symbol, named tokens or extra relation is given to the test.

For example, a lower row can nominate its first starting point if a move in the current row, copied by $U$, hits the target at the lower row's score. All witnesses are tried before taking the minimum.

**Copying a score.** If a move $x$ acts on $U$ and all entries of $a\in A_U$, and $x[a]\in A_{x[U]}$ coordinatewise, require
$$
 f_U(a)\in D_x,\qquad f_{x[U]}(x[a])=x[f_U(a)]. \tag{3}
$$

### MP in one diagram of equations

Given $n\ge 2$, find wide moves $U,V$ with wide incoming moves
$$
 L_0,\ldots,L_{n-2}\in I(U),\qquad M_0,\ldots,M_{n-1}\in I(V),
$$
each list in strictly increasing order of starting points. Find $n$ copiers $d_0,\ldots,d_{n-1}$ with common domain such that
$$
 \boxed{\qquad d_i[U]=V,\qquad d_i[L_j]=M_{j+\mathbf1_{j\ge i}}.\qquad} \tag{4}
$$
In words, copy the very same list in $n$ ways, once with each slot missing. For $i<n-1$, require $d_i,d_{i+1}$ to agree on all common inputs strictly below $p_{L_i}$.

Let $K$ be the closure of the named data under defined application, levels and endpoints. For every $W\in K$ that is a move require $(I(W)\cap K)^r\subseteq A_W$. In particular this tests **all** tuples on both lists. Extra rows are allowed for computing scores and obey the same rules. A partial image of an extra row need not be added.

**MP.** For every $n,r,t,R$ as above there is a finite table with these data satisfying (1)–(4) and the stated requirements.

This is $\Pi^0_2$. A proposed table has a finite verification by computing the closure, the scores and the displayed equations. No logical language for models, proof predicate or satisfaction test is involved. There are two layers of application even before applying any test. The copiers copy the incoming moves, and the receiving move can itself copy each of them.

## 2. A stronger version with repeated copying

I prove more than MP. The following version, $\mathrm{MP}^+$, generates (4) by equations between copies of the copiers themselves. It also gives a long chain in which each wide move contains every earlier member of the chain in its domain. The score definition stays the same.

Ask for a point $p$ and rows of moves $d^m_0,\ldots,d^m_{m-1}$ for $2\le m\le n$, with $n\ge4$. The following auxiliary lists are computed in the table, indexed from zero. Start with $P_1=(p)$. For $P_{m-1}=(u_0,\ldots,u_{m-2})$ put
$$
 P_m=(d^m_1[u_0],\ d^m_0[u_0],\ d^m_0[u_1],\ldots,d^m_0[u_{m-2}]).
$$
For $m=2$ this has two entries. Use these requirements.

1. In row $m$ all moves have the same domain, containing $P_{m-1}$, and the same first moved point $u_0$. Require $d^m_1[u_0]<d^m_0[u_0]$. For $0\le i<m-1$, neighbors $d^m_i,d^m_{i+1}$ agree on all their inputs strictly below $u_i$.
2. Each row acts on the entire preceding row. For $2\le m<n$ impose the **coface equations on moves**
$$
 \boxed{\quad d^{m+1}_i[d^m_j]=d^{m+1}_{j+1}[d^m_i]
          \qquad(0\le i\le j<m).\quad} \tag{5}
$$
3. Take one more move $b$ with endpoints $P_{2,0},P_{2,1}$. Starting with $B_2=\{b\}$, put $B_m=\{d^m_i[y]:i<m,\ y\in B_{m-1}\}$ for $3\le m\le n$. All these entries must exist and be wide, including $b$. Require just one extra application
$$
                         d^3_0[b]\,[d^3_2[b]]\ \text{is defined}. \tag{6}
$$

Take $K$ to be generated by $p,b$ and these copiers, and impose the same requirement on the tested rows over $K$ as in MP.

### Why the equations give deletion maps

Write $\delta^m_i$ for the increasing injection from $m-1$ slots to $m$ slots omitting slot $i$. Thus $\delta^m_i(k)=k+\mathbf1_{k\ge i}$. Write $P_{m,k}$ for entry $k$ of $P_m$.

**Deletion lemma.** Every $P_m$ is increasing, and
$$
                  d^m_i[P_{m-1,k}]=P_{m,\delta^m_i(k)}. \tag{7}
$$
In particular every preceding block lies strictly below the next block, since it lies in the domain of $d^m_1$.

**Proof.** Increase is immediate from the definition of $P_m$. The formula starts at $m=2$. At step $m$ the new copiers fix $P_{m-2}$ pointwise by separation at the preceding step. Therefore (1) and (5) give, on every point of $P_{m-2}$,
$$
 d^m_i\circ d^{m-1}_j=d^m_{j+1}\circ d^{m-1}_i\qquad(i\le j).
$$
For $i=0$, (7) holds by construction. For $i>0$ and $k>0$ write the input as $d^{m-1}_0[P_{m-2,k-1}]$ and move the outer $d^m_i$ past the zero using the equation. The answer has index $1+\delta^{m-1}_{i-1}(k-1)$. For $k=0$, the case $i=1$ is by definition, and for $i>1$ use $d^{m-1}_1[P_{m-2,0}]$ and move past the one. This proves (7).

**What the extra move buys.** Every increasing injection of two slots into $m$ slots is a composite of the deletions, so every ordered pair of distinct points of $P_m$ is connected upwards by a wide copy of $b$. Likewise every increasing triple gets the image of (6) by applying successive copiers and (1). In particular the last edge can copy the first edge. The copy jumps from the bottom point to the top one.

In fact the edge assigned to a given pair by this procedure is independent of the chosen composite. To see this, two deletion histories for an injection differ only by the order in which the missing slots are removed, reading backwards. Adjacent transpositions are exactly the coface identities. When acting on an earlier edge $y\in B_{m-1}$, the two sides of (5) can be evaluated at $y$ itself. Indeed $h(y)<P_{m,0}$ because $y\in D_{d^m_1}$, so the outer row fixes it. Equation (1) gives equality of the two composites on $y$.

Consequently the consecutive edges in the last block form a chain of wide moves. Each takes the preceding edge as input. The levels of the edges strictly increase, so each takes **all** earlier edges as inputs, along with every token no higher than the preceding edge. This includes all applications generated from the earlier edges alone, since an output lies below its operator.

**A finite observation.** On $a<b<c$ in the last block let $L$ be the edge $a\to b$ and $U$ the edge $b\to c$. Then $U[L]$ and the selected edge $a\to c$ are two candidates for the same job. For every $t\in D_L$ one has
$$
                    U[L][t]=U[L[t]].
$$
Indeed $t$ lies below $b$ and $U$ fixes it. The value on the right is $L[t]$ for $h(t)<a$, and has level at least $c$ for $h(t)\ge a$. Agreement of the two candidate edges away from the prescribed data is not an axiom. Whether scores can exploit the difference is a substantive remaining question.

### Extracting MP

Use a last block of size $n+2$. In each of the last two blocks use the last two points as anchors. The edge joining them is $U$ in the earlier block and $V$ in the last. Use the edges from all earlier points of the respective blocks to the first anchor as $L_j$ and $M_j$. The triangle calculation proves these belong to $I(U)$ and $I(V)$. The first $n$ copiers in the last row keep the two anchor slots aligned, so by the uniqueness of the edge for each pair they give (4). Agreement below $p_{L_i}$ is precisely the agreement already imposed. The core generated by these data lies in the larger core. This proves MP$^+\Rightarrow$ MP.

## 3. The lower bound for MP

Call a score regressive on a tuple if it lies strictly below every starting point in it. Call the score regressively regular on a list if for each order type of starting points either there are no regressive values or every tuple of that type has the same regressive value.

**Lemma.** In MP, $f_V$ is regressively regular on the $M$ list whenever $n>r$.

Fix a tuple order type with $s\le r$ distinct positions. Its realizations are indexed by $s$-element subsets of the $n$ slots. These subsets are connected by sliding one occupied slot into an adjacent empty slot. For example, slide the occupancies left in order until they fill the first $s$ slots.

Consider a slide across slots $i,i+1$. By (4) the two tuples are the images of the **same** tuple $a$ of the $L$ list under $d_i,d_{i+1}$. This tuple uses $L_i$, so $\min_j p_{a_j}\le p_{L_i}$. By endpoint transport, (3) and order reflection, the two output scores are regressive iff $f_U(a)<\min_j p_{a_j}$. In that case the two copiers agree on $f_U(a)$ by the agreement clause. This proves the lemma.

### The precise input to Friedman's argument

Project $A_V$ to the tuples of starting points, obtaining $A'$, and number the starting points that occur in increasing order. The set $A'$ is closed under reselecting coordinates. For a finite set of tuples $D$, write $\operatorname{fld}(D)$ for the set of coordinates occurring in it.

Fix Friedman's $B\in\mathrm{BEF}(r+1,r)$. His recursion on a closed $D$ gives a tuple $a'$ the least $z\in\operatorname{fld}(D)$ below $\max(a')$ satisfying a prescribed Boolean combination of order comparisons with the help of a fixed number $k$ of lower tuples and their scores. The default is $\max(a')$. In his notation the bound on witnesses is $\max(a',z)$, equal here to $\max(a')$ for nondefault candidates.

Use $t=1+2k$ earlier rows for our test. They have the following jobs.

1. The first nominates $z$. Every occurring starting point below the current maximum is available in this way by taking a constant row.
2. The next $k$ are the witnesses for $B$.
3. The last $k$ supply moves starting at the respective scores of those witnesses. Test this by $\mathcal H_V(L,z)$ with $L$ the first move of the corresponding extra row and $z$ the earlier score. Such moves always exist in lower rows. Every earlier score is a starting point in the field and at most its own row maximum, and coordinate closure supplies its constant row.

Now each quantity to be compared, including every earlier score, is represented by a move. Replace every order comparison by (2), using the local receiving move. This is a legitimate test with no access to the ambient level order. It is uniform in the table.

By induction on row height, $f_V$ factors through the projection and agrees there with $\mathrm{Df}(B;A')$. Every projected witness tuple has a lift, all the needed representatives are present, and every actual witness projects to a legal one. Minima and defaults therefore agree in both recursions.

The whole power of the $M$ list projects to $A'$. Taking $n\ge\max(2,r+1,p)$ and keeping $p$ of the resulting starting points now proves **Lemma 5.3** of [Friedman, *Finite functions and the necessary use of large cardinals*](https://arxiv.org/pdf/math/9811187), pp. 839–840.

For specificity, the cited lower bound uses the part of Friedman's proof **after** that lemma. His Lemma 5.4 is elementary, 5.5 takes 5.3 as its recursion principle, and the ensuing construction in Part 5 yields 5.84 and 5.90, hence the consistency conclusion of Theorem 5.91. The reduction does not assume any converse from 5.3 to Proposition A. I rely on that published argument for the remaining steps. The base theory claimed here is ZFC.

**What this uses.** There must be actual incoming moves in the receiving domain, and the same copied moves must recur in different lists. The lower proof uses both facts. But (2) recovers plain order, and its proof reduces to fixedness and injectivity. In fact the lower bound survives with the input restricted to Boolean combinations of just $U[L][M[p_L]]=q_U$ and $U[L][f_U(b_j)]=q_U$. We do not yet get a stronger bound from longer histories. The proof also never needs every low token to be in the domain. These are important limits on what the lower bound establishes.

## 4. Building the table from a supercompact

We prove MP$^+$. Fix its input and a supercompact $\kappa$. We first build a set of tokens through arbitrarily high ordinal levels, using only the given finite test. All claims about the resulting class can be phrased using set initial segments.

### 4.1 A hierarchy of actual partial maps

At level $\alpha$ put a tagged point and, as separate tagged tokens, **all** partial maps between tokens of strictly lower levels satisfying the table axioms of §1 and preserving all previously computed scores as in (3). Require every defined map value to be strictly below the level of the map. Store the level with each map. Give points no application values.

After adding a move $U$ at this level, compute $f_U$ on **all** of $I(U)^r$, using the rule of §1 by increasing maximum starting point. This is ordinary well-founded recursion. There is no dependence on scores of other receiving moves in this calculation. Even terms using $U$ itself are already evaluable, since its graph is given. A test can never reach a token above the level of its highest argument. When a later map $x$ is checked for (3), all the receiving moves and their images involved in that check are strictly lower than $x$, and their entire score functions are already determined. Thus the hierarchy $X_{<\eta}$ and its scores are unchanged by extending $\eta$.

There are fewer than $\kappa$ tokens up to each level below $\kappa$ and these tokens belong to $V_\kappa$, by inaccessibility. In particular $|X_{<\kappa}|=\kappa$. Any transitive inner model containing a sufficiently high $V_\theta$ agrees with the construction through a prescribed set of levels. For example, take $\theta$ above the ranks of all the stages, their power sets of possible graphs and the score data in question.

**The source of wide moves.** Given any ordinal $s\ge\kappa$, take a supercompactness embedding $j:V\to M$ with critical point $\kappa$. Take the closure width so high that $j(\kappa)>s$, the models agree on the hierarchy through $s$, and the graph of
$$
                   j\upharpoonright X_{\le s}
$$
belongs to $M$. This is possible by taking the width above the cardinality of a sufficiently large $V_\theta$. Closure places its elements in $M$ by rank induction and admits the sequence of pairs of the restriction. Use the usual ultrapower embeddings so these restrictions are sets in $V$.

In $M$ the restriction is a wide token, for example at height $j(s)+1$. Its endpoints are $\kappa,j(\kappa)$. The input segment is closed under endpoints, levels, evaluation and scores. Agreement through $s$ checks the source calculations. Elementarity checks precisely their images in $M$, including undefinedness. No assertion about the target being closed through $j(s)$ is needed.

### 4.2 Obtaining a uniform supply below $\kappa$

Form the following **set parameter** in $V$.
$$
 T=\{(\beta,v):\beta\le v<\kappa,\
 \text{there is a wide move }\beta\to\kappa
 \text{ with domain }X_{\le v}\}.
$$
In this definition the height of a witness is unrestricted. For each pair in $T$ take its least possible witness height $l(\beta,v)$. Put
$$
 s_*=\sup(\{\kappa\}\cup\{l(\beta,v)+1:(\beta,v)\in T\}).
$$
Next, for $\alpha<\kappa$ and **only** $(\beta,v)\in T$ with $v<\alpha$, look in $X_{<\kappa}$ for a wide move $\beta\to\alpha$ with domain precisely $X_{\le v}$. Where one exists let $l_\alpha(\beta,v)$ be the least height. Define
$$
 s(\alpha)=\sup\big(\{\alpha\}\cup
      \{l_\alpha(\beta,v)+1:\ l_\alpha(\beta,v)\text{ defined}\}\big)<\kappa.
$$
The bound uses regularity. Choose one supercompactness embedding $j:V\to M$ so high that $j(\kappa)>s_*$, we have agreement through $s_*$, and the restriction of §4.1 for $s_*$ is in $M$. Let $U=\{A\subseteq\kappa:\kappa\in j(A)\}$ be its derived normal measure. Then
$$
                         j(s)(\kappa)=s_*.
$$
Indeed $j(T)\cap\kappa^2=T$, and every pair on this list has its correct minimum visible by $s_*$. The purpose of the parameter $T$ is to exclude any purported witnesses for other pairs at heights too high for the agreement argument.

The restriction of §4.1 shows $(\kappa,s_*)\in j(T)$. Thus
$$
                   A_0=\{\beta<\kappa:(\beta,s(\beta))\in T\}\in U.
$$
For each $\beta\in A_0$ the set of $\alpha<\kappa$ with $l_\alpha(\beta,s(\beta))$ defined belongs to $U$ as well. The test at $\kappa$ in $M$ is met by the minimum-height witness just discussed. Diagonal intersection, followed by intersecting with $A_0$, now gives $C_0\in U$ such that for every $\beta<\alpha$ in $C_0$ we can choose a move
$$
 w(\beta,\alpha):\beta\to\alpha,
 \qquad D_{w(\beta,\alpha)}=X_{\le s(\beta)},\qquad
 h(w(\beta,\alpha))<s(\alpha). \tag{8}
$$
For three such points the last move therefore takes the first one as input. Fix one choice for each pair and extend the choice function arbitrarily to a total function on tokens for use below.

### 4.3 Copying the copiers

Work in a structure on $X_{<\kappa}$ naming points, heights and order, evaluation, endpoints, the relation giving all the local scores and the function $w$. Add a well-order and Skolem functions. We need successive Skolem expansions, because later maps must act correctly on the graphs of earlier maps.

At stage $m=2,\ldots,n$ use the current Skolemized language. For two increasing lists $a,c$ of $m-1$ points try to map the Skolem hull of
$$
                     X_{<a_0}\cup\{a_0,\ldots,a_{m-2}\}
$$
to the hull generated by the **same** low parameters and $c$, by replacing $a$ with $c$ in terms. When this gives an isomorphism whose graph meets the move requirements, encode the graph at the least available height above all its inputs and outputs in $X_{<\kappa}$. Otherwise use a fixed default token. Thus we have an actual total function $F_m(a,c)$, chosen before selecting any indiscernibles. Name it in the next expansion and Skolemize again. All languages remain countable. There is no requirement for a hull to compute its own map.

Thin $C_0$ to $C\in U$ with these two properties for all the expansions.

* For every finite tuple of parameters below the first point, increasing lists of the same length from $C$ above those parameters have the same type over them.
* For $\gamma\in C$, the part $X_{<\gamma}$ is closed under the Skolem functions.

For the first assertion, a normal measure homogenizes every two-coloring of increasing finite lists on a measure-one set. Induct on length, deciding the last coordinate on a measure-one tail for each prefix, then diagonally intersecting the tails and homogenizing their decisions. In the diagonal intersection, group the fewer than $\kappa$ prefixes with a given largest coordinate. For each $\xi<\kappa$ intersect the homogeneous sets for every formula and every tuple of parameters of heights at most $\xi$. There are fewer than $\kappa$ of them. Diagonal intersection over $\xi$ gives the stated form with low parameters. For the second assertion take the club of closure points of the bounds on the heights of values on smaller segments. Normal measures contain clubs.

Choose successive disjoint blocks $P_1<\cdots<P_n$ from $C$ of lengths $1,\ldots,n$. Define
$$
 d^m_i=F_m(P_{m-1},P_m\setminus\{P_{m,i}\}),\qquad
 b=w(P_{2,0},P_{2,1}),
$$
where deletions retain the order.

Here every attempted map succeeds. Indiscernibility gives well-definedness and the hull isomorphism, including preservation and reflection of evaluation, its domain, endpoints and scores. The whole part below the first source point is fixed. The input hull is below the first target point by Skolem closure there. Both hulls have size less than $\kappa$, so a height for the graph is available below $\kappa$. For a fixed row all these domains are the same.

For neighboring omissions $i,i+1$, an input below the $i$th source point has images below the respective $i$th target points. The two target lists have a common prefix of length $i$. Write the input as a term and name its value under the omission giving the **smaller** $i$th target point. This value, the common prefix, and the original low parameters are all below both varying suffixes. Indiscernibility applied to the equation for this term gives the same value on the other suffix. This proves the agreement clause even for move inputs.

To check (5), the hull of row $m+1$ contains $P_{m-1}$ as low parameters and $P_m$ as generators. It contains every $d^m_j$ by the named $F_m$. The new map fixes $P_{m-1}$ and applies the relevant deletion to $P_m$. Either side of (5) is therefore the *same token* given by $F_m$ on $P_{m-1}$ and $P_{m+1}$ with slots $i,j+1$ omitted. This is stronger than mere agreement at the selected points. Likewise every chronological image of $b$ is the chosen $w$ on the image pair. Equation (8) gives width and (6).

### 4.4 Why closing under arbitrary copying stays finite

**Lemma.** In any such table on well-ordered levels, finitely many moves generate only finitely many moves under all defined applications to one another.

Let $W$ be the closure of the finite seeds. Every product $x[y]$ is lower than its left factor and uses a right factor of height $<q_x$. If each $x\in W$ had only finitely many members of $W$ below $q_x$, start from each seed and repeatedly follow edges $x\mapsto x[y]$ with $y\in W$. These finitely branching trees have strictly descending heights and so are finite. They cover $W$ by following the left spine of each term.

Suppose otherwise. Let $q$ be the least target $q_x$ for which $W$ has infinitely many members of height $<q_x$. Call a move low if its **target** is $<q$, and high otherwise. Form $S$ by starting with the low seeds and following $x\mapsto x[y]$ for any $y\in W$ as long as the result stays low. This is finite by the very same tree argument, using minimality of $q$.

We claim every low move $u$ is an element $s\in S$ followed by a sequence of applications of high moves to it, all fixing $q_s$ and everything below that point. Induct on a generating term for $u$.

* A seed is immediate. If $u=x[y]$ and $x$ is high, then $x[q_y]=q_u<q$. A high move can only have such an output by fixing the input strictly below its first moved point. Thus $y$ is low with the same target, and we append $x$ to its representation.
* If $x$ is low, write $x$ as the claimed sequence applied to $s$. Since $h(y)<q_x=q_s$, every step fixes $y$. Reflection of definedness in (1), working back through the sequence, shows that $s[y]$ exists. Domain closure and (1) show that the same sequence takes $s[y]$ to $u$. The final target is below $q$, so working backwards again each high step fixes that target and everything below it. In particular $s[y]$ is low, hence belongs to $S$. This gives the claim.

Now a member of $W$ of **height** below $q$ can be traced back through any high left factors, which must have fixed their arguments. We reach a seed or an expression $x[y]$ with $x$ low. In the latter case the same representation of $x$ reduces this to $s[y]$ with $s\in S$ because the high moves also fix the final height and token. There are only finitely many possible $s$ and for each only finitely many $y$ below $q_s$. This contradicts the choice of $q$.

Adding finitely many points and closing also under endpoints, heights and applications to points still gives a finite set. First close the moves. Start the points with all necessary endpoints and levels. Along a path of strict changes of points, each move can be used only once, since it sends the point past its own domain. This proves the assertion.

### 4.5 Keeping the actual scores

Close the named data of §4.3 by the lemma to obtain the finite core $K$. We need more than a finite induced table on $K$, because a low score there might have been witnessed using other rows.

For each receiving move $U$ in $K$, start with $(I(U)\cap K)^r$. For each row include its finitely many coordinate reselections. For each of these rows with nondefault score, choose one group of lower witnesses attaining the actual score in the hierarchy. Repeat for the witness rows. This process is finite. Bundle the coordinate reselections with the parent before descending to witness rows. From a bundle to any child the maximum starting point strictly decreases and branching is finite. Let $A_U$ be the resulting set of rows for this receiver. Give all other receivers empty sets of rows.

Take all tokens of these rows, their actual scores and $K$, then close once more by §4.4. Restrict the hierarchy to those tokens. Keep the $A_U$ unchanged. Every defined application of retained tokens is retained, so terms on them, even under a negative test, have exactly the same values and definedness. Wide moves remain wide, taking the largest retained point of their old domain as cutoff. The table axioms follow by restriction.

Induct on maximum starting point in each $A_U$. A smaller score than the original is impossible, because the lower scores are correct and any finite witness would work in the full hierarchy. Every original nondefault score still has its chosen witnesses, and the default is always available. This proves exactness and hence (3). In particular we have not assumed that arbitrary subsets of the rows would compute the right scores, or that a witness for an auxiliary row lies in every copier's domain.

This completes the upper proof.

## 5. How much is specific to supercompactness?

**Control theorem.** Keep the whole statement of MP except the word “wide” for $U,V,L_j,M_j$. One measurable suffices for this version. The same lower bound still applies.

Use the hierarchy of §4.1 below a measurable $\kappa$ and its normal measure. The hull construction in §4.3 works for arbitrary increasing lists of the same length with the last source below the first target. We now need only three stages.

1. In the first language define the one-point shift function $w(a,b)$ by the hull construction with source $a$ and target $b$.
2. Name $w$ in the next language, Skolemize, and define the one-point shift $v(b,c)$ by that larger hull construction.
3. Name both functions before defining the list copiers. Thin to common indiscernibles closed as in §4.3.

In each of two successive blocks, of sizes $n+1,n+2$, use the last two points $b,c$ as anchors. Use $v(b,c)$ as the receiving move and $w(a,b)$ as incoming moves for all earlier points $a$ of that block. These really are inputs. The second hull contains all $a<b$, contains $b$ as a generator and is closed under $w$. In the third stage take the list shifts from the first block to the second omitting each nonanchor in turn. Since $w,v$ are named these shifts obey (4), and agreement follows as in §4.3. Apply §§4.4–4.5. This proves the control theorem.

Two separate functions work because an incoming edge in MP need not serve as the receiver on the next triple. MP$^+$ requires a coherent choice for both roles. Whether the same measurable proof can be made to work after removing width only from MP$^+$ is a separate question.

**What I would test next.** Keep width and look for a lower argument using the fact that a receiver must see every auxiliary move up through the previous graph. In the short version these moves can participate in the score recursion if their rows are present. A specific stronger version is to require a tested row for every tuple of incoming moves in the whole finite table. The extraction in §4.5 does not justify that strengthening. Adding witnesses would then create new rows to score, with no evident decrease. A different direction is to use the two routes $U[L]$ and the selected long edge of §2. A lower bound insensitive to their distinct actions will probably say little about the extra cost of width.

### Checks

The accompanying `check-supercompact-moving-points.py` verifies the finite slot calculations through 14 slots, including 5,460 coordinate instances of the coface equation and 98,305 adjacent slides. It also compares the order recursion and the hit-test recursion on 3,410 rows in 180 seeded random examples with repeated starting points allowed. Those examples simulate only the relevant point observations. They do not construct full witnesses to MP or check the arguments about infinite hierarchies.

### Sources and scope

* Harvey M. Friedman, [*Finite functions and the necessary use of large cardinals*](https://annals.math.princeton.edu/articles/13028), Annals of Mathematics 148 (1998), 803–893. [Full text](https://arxiv.org/pdf/math/9811187). The closest input is the bounded existential recursion in Lemma 5.3. The downstream use is described in §3 above.
* Itay Neeman, [*Ultrafilters and large cardinals*](https://www.math.ucla.edu/~ineeman/uflc.pdf), for the embedding and measure background. The particular table, finite closure proof and choice of widths in this note are proposed arguments.
* The injections omitting one slot and their composition identities are standard coface maps. Equation (5) asks for the equality of images of entire moves. The proof derives the ordinary composition identities at the points where they are needed.

This continues the moving-point experiment of §6 of the earlier note on copy trees. It uses more than the binary answers $G_u(B_i)(G_v(\alpha))>G_v(\alpha)$. It retains the partial applications, uses a growing family of copiers, and adds the finite score test. It does not settle the fixed-pair question there. No priority claim, mechanical proof verification, or exact consistency-strength claim is intended.
