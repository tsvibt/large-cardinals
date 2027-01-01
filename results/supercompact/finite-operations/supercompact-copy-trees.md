> **Provenance.** Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/supercompact-copy-trees.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# What different copies of one graph can do at one ordinal

26 December 2026 · [Supercompactness question](../../program/questions-by-cardinal/README.md#supercompact) · Research arguments for review

**Result.** One can separate two maps which agree on every ordinal by having them copy a single elementary embedding and then letting the copies act on one another. There is an exact finite description of every possible answer to the question “Does the resulting graph move this point?” for arbitrarily long strings of copies.

* Each individual point gives a **finite rooted tree**. Following a letter with no outgoing edge leaves you where you are. Every such tree occurs.
* The upper bound on the possible behaviors is a theorem about elementary maps. The converse, for a family of maps, already works with a hierarchy of normal measures. With the extra requirement that the maps be **copies of one fixed graph by embeddings with the same target and the same action on all ordinals**, I give a relative consistency proof from one supercompact via Hamkins's fast function forcing. In that extension the same two copies work for every finite binary tree.
* One point can therefore distinguish all binary histories of any prescribed finite length given appropriate continuations. I calculate the exact height needed. Yet every finite problem solved here also has an ordinary combinatorial proof. I do not have an arithmetic independence result.

There is also a way to observe more. Let a second word of maps move the test point. Even pairs with identical answers at the original point now give arbitrarily many different tables as the word length grows (§6).

This changes the experiment from the earlier word algebra. The letters now act on the **graphs** of other maps. We read off whether an ordinal in a gap moves. Endpoints, and even the full ordinal action of the embeddings doing the initial copying, miss this information.

## 1. The finite experiment

Fix $m$ letters. At each vertex of a finite rooted tree there is at most one outgoing edge for each letter. The active letters are those with an edge. Read a word from the root. An active letter takes its edge, and an inactive one stays put. The final answer is the set of active letters at the current vertex.

For example, use two letters $A,B$. The root has both edges. Its $A$-child has only a $B$-edge and its $B$-child has only an $A$-edge. Both of those edges lead to leaves.

| History | Which next letters are active? |
|---|---|
| Empty | $A,B$ |
| $A$ | $B$ |
| $B$ | $A$ |
| $AA$ | $B$ |
| $AB$ or $BA$ | None |
| $BB$ | $A$ |

In the realization, a letter by itself moves the test point. Each of $A(A)$ and $B(B)$ fixes it, while $A(B)$ and $B(A)$ move it. Here parentheses mean **taking the image of an actual graph**, with the restriction convention in §2. Even $A(A(B))$ moves it. Application to a graph that fixes the point and application by a map that fixes the point are different tests.

The answer function determines the tree uniquely, up to preserving the root and edge labels. Its value at the empty word gives the outgoing edges. For each such edge $i$, its child's answer function is the old function evaluated on words starting with $i$. This also shows that two different trees are separated by some continuation.

## 2. The graph interpretation

Work first in a universe $W$ of ZFC. All objects in this section, including sets of maps and sequences of test sets, are in $W$. Let $\delta$ be an infinite limit ordinal. Use finitely many elementary maps
$$
G_i:V_{\delta+\omega}\longrightarrow N_i\subseteq V_{\delta+\omega},
\qquad G_i(\delta)=\delta,
$$
with transitive targets. Write $B_i=G_i\upharpoonright V_\delta$. For a word $w=i_1\ldots i_r$, put
$$
G_w(X)=G_{i_1}(\cdots G_{i_r}(X)\cdots),\qquad
D_\alpha(w)=\{i:G_w(B_i)(\alpha)>\alpha\},\quad \alpha<\delta.
$$
Use the identity for the empty word. Outer copies appear first. All the graphs being copied have rank below $\delta+\omega$. Each new graph still has every ordinal below $\delta$ in its domain, since this is a bounded property involving the fixed ordinal $\delta$. Its action there is strictly increasing. Targets need not contain every subset of $\delta$ for this reasoning.

In particular $G_i(B_j)$ is ordinary evaluation on a set, not application to a proper class. The finite tests concern nested copies, with a letter acting at each step. They do not assert that all resulting graphs are elementary on the same full domain or can be used freely as new outer factors.

### The descent theorem

For every $\alpha$, the function $D_\alpha$ is represented by a finite tree as in §1.

**Proof.** Let $X_{w,j}\subseteq\delta$ be the set of ordinals moved by $G_w(B_j)$. Formation of this set commutes with applying $G_i$, so
$$
X_{iw,j}=G_i(X_{w,j}).
$$
If $i$ fixes $\alpha$ then $D_\alpha(iw)=D_\alpha(w)$ for every $w$.

Otherwise $\alpha<G_i(\alpha)$. Form one sequence listing all the $X_{w,j}$ in an order indexed by natural numbers. Let $P\subseteq\omega$ be the pattern of membership of $\alpha$ in the image sequence. Every $G_i$ fixes $P$ since it fixes $\omega$ and all natural numbers. Inside the target, some point below $G_i(\alpha)$ realizes pattern $P$, witnessed by $\alpha$ itself. By elementarity there is **one** $\beta_i<\alpha$ realizing the pattern on the original sequence. Thus
$$
D_\alpha(iw)=D_{\beta_i}(w)\qquad\text{for every word }w.
$$
Induct on $\alpha$. Attach the finite trees for these smaller points to the active edges and omit all other edges. There are only finitely many letters. This proves the assertion, including the uniformity over all future tests. $\square$

**A wider limitation.** The same proof works for countably many initial relations of finite arity, all transported under the same word and read on a fixed finite tuple of ordinals. Use a sequence of subsets of $\delta^d$, incorporating the requested coordinate selections, and the lexicographic well-order on the finite tuples. A letter either fixes the tuple or takes it strictly upwards. Reflect the entire membership pattern below its image. This gives a finite tree with observations on its vertices. The relation labels can be infinite if infinitely many tests are allowed. For finitely many tests, even the vertex observations are finite. This argument does not handle two independently varying copy histories compared against each other, or a new test point selected from an earlier answer.

### Two different notions of finiteness

The tree is finite at a fixed point even though we ask every finite word. Its height can be unbounded as the point varies. No single point can have infinite height.

## 3. How much history can one point remember?

Let $T_m(h)$ count all trees up to height $h$, where height counts edges. At the root each letter is absent or points to a smaller tree. Thus
$$
T_m(0)=1,\qquad T_m(h+1)=(1+T_m(h))^m.
$$

Call two histories distinguishable at the root if appending the same continuation to both can yield different answers. The continuation may depend on the pair and may be empty.

**Exact memory theorem.** For $m\ge2$ the minimum height of a tree distinguishing every pair of different words of lengths at most $k$ is
$$
\boxed{\,k+\min\{t:T_m(t)\ge m^k\}\,.}
$$

Indeed, at any prefix of length less than $k$ all letters must be active. Otherwise a prefix and its one-letter extension agree forever. The first $k$ levels are full and the $m^k$ subtrees at depth $k$ must all be different. This gives the lower bound.

For equality take the least $t$ in the formula. The case $k=0$ is immediate. Give the $m^k$ endpoints distinct trees of height at most $t$, arranging for at least one tree of exact height $t$ in each sibling group. This is possible since
$$
T_m(t)-T_m(t-1)\ge (1-1/m)T_m(t)\ge m^{k-1}.
$$
The first inequality follows from $(1+x)^m\ge mx$ for $x\ge1$. Every parent then has height $t+1$, and different parents have different lists of children. The same argument goes upwards. Heights separate different depths above the endpoints, and all endpoint heights are at most $t$. This proves the formula.

| Maximum length $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum binary height | 2 | 3 | 5 | 6 | 8 | 9 | 10 | 11 | 12 | 14 |

**Arbitrary answers at one depth.** Independently prescribe a subset of the $m$ letters after each word of length exactly $k$. Use the full tree through depth $k$, followed by precisely the prescribed edges to leaves. Thus all $2^{m^{k+1}}$ patterns occur in the realization below by varying just the ordinal being tested.

**Cycles and reset.** On trees of height at most $h$, the transformation $P$ given by any word satisfies $P^{h+1}=P^h$. Each repetition either stays or strictly lowers the remaining height. The shortest word sending every such tree to a leaf has length $mh$. It needs at least $h$ occurrences of each letter, tested on monochromatic paths. Repeating a list of all letters $h$ times attains this bound.

The companion calculation enumerates the transformation monoid, with identity, by closing under generators. Its states are all the trees through the indicated height, including a single leaf.

| Letters | Height | States | Different word actions | Shortest reset |
|---:|---:|---:|---:|---:|
| 2 | 1 | 4 | 4 | 2 |
| 2 | 2 | 25 | 16 | 4 |
| 2 | 3 | 676 | 68 | 6 |
| 3 | 1 | 8 | 8 | 3 |
| 3 | 2 | 729 | 161 | 6 |

The finite dynamics are close to standard partially ordered automata. The set-theoretic claim to check is why this exact collection of trees occurs when *all the observations are decisions about the graphs of the maps performing the copies*.

## 4. Making the edges from normal measures

This section shows that every finite tree occurs for a family of elementary maps. The same construction will be made uniform in §5 so that one graph suffices as the source of all the letters.

### 4.1 A supply of disjoint classes of cardinals

Let $H_0$ be the strongly inaccessible cardinals. Define
$$
H_{n+1}=\{\mu:\text{some normal measure on }\mu
                  \text{ contains } H_n\cap\mu\},
\quad E_n=H_n\setminus H_{n+1},
\quad H_\omega=\bigcap_{n<\omega}H_n.
$$
Here a normal measure is a nonprincipal $\mu$-complete normal ultrafilter on $\mu$. These definitions give decreasing $H_n$. All finite stages are definable uniformly, by recursion on subsets of any ordinal bound.

**Exact height lemma.** If $\mu\in H_{r+1}$ then some normal measure on $\mu$ concentrates on $E_r$.

Choose among the normal measures concentrating on $H_r$ one minimizing $j_U(\mu)$. If $U$ concentrates on $H_{r+1}$, its ultrapower target believes $\mu\in H_{r+1}$, using the normal seed $[\mathrm{id}]_U=\mu$. It contains a normal measure $W$ on $\mu$ concentrating on $H_r$. The target agrees on the lower $H_r\cap\mu$ since it contains $V_\mu$. It is closed under $\mu$-sequences in the universe, so $W$ is a genuine normal measure and all functions $\mu\to\mu$ used to calculate $j_W(\mu)$ are available. Internally $j_U(\mu)$ is inaccessible. The well-order computing $j_W(\mu)$ there has size at most $2^\mu$ there, so $j_W(\mu)<j_U(\mu)$ in the target and in the universe. This contradicts minimality. Thus $U$ concentrates on $E_r$.

A supercompact $\kappa$ belongs to $H_\omega$. For any finite stage take a supercompactness embedding with closure large enough to contain the measures on $\kappa$ and to compute the finite stages correctly through $\kappa$. For example closure through $|V_{\kappa+5}|$ suffices. If $\kappa\in H_n$, the target sees this too, so the derived normal measure on $\kappa$ concentrates on $H_n$. This proves the induction.

In particular, below any $\delta\in H_\omega$ every $E_r$ is unbounded, by the exact height lemma. Only this finite hierarchy of normal measures is needed for the unbundled construction.

### 4.2 Many prescribed local actions in one elementary map

Fix inaccessible $\delta$. For any chosen subset $S$ of the measurable cardinals below $\delta$, choose a normal measure $U_\nu$ on each $\nu\in S$. There is a single elementary map
$$
G:V_{\delta+\omega}\longrightarrow N\subseteq V_{\delta+\omega}
$$
into a transitive set which fixes $\delta$ and has the following rule at **every inaccessible** $\mu<\delta$. For $X\subseteq\delta$,
$$
\begin{array}{ll}
\mu\notin S:&G(\mu)=\mu,\qquad
               \mu\in G(X)\ \Longleftrightarrow\ \mu\in X,\\[2mm]
\mu\in S:&G(\mu)>\mu,\qquad
               \mu\in G(X)\ \Longleftrightarrow\ X\cap\mu\in U_\mu.
\end{array}\tag{1}
$$

**Construction and proof.** Use the ultrapower with finite supports in the increasing sequence of measures. Representatives are functions into $V_{\delta+\omega}$ on products of finitely many of the $\nu$'s. On a common support $\nu_1<\cdots<\nu_d$ use the nested quantifiers “for $U_{\nu_1}$-almost every first coordinate, for $U_{\nu_2}$-almost every second coordinate, …”. The smallest coordinate is outermost. Dummy variables change nothing. Łoś's induction works on common finite supports, using choice of witnesses on that product for the existential step.

The quotient is well founded. In a putative countably infinite membership descent take the union of all the finite supports involved. Choose coordinates in increasing ordinal order. At each stage maintain that the remaining sections of all countably many required membership conditions have full iterated measure. The conditions using the current coordinate permit a measure-one set of choices each. Countable completeness lets us satisfy all of them. At a limit, each condition mentions just finitely many coordinates, so the invariant persists. The resulting assignments would yield a membership descent in the original set. Collapse the quotient and take $G$ to be the constant-function map.

Here are the details that identify its ordinals. At any inaccessible $\mu\le\delta$, the ordinals represented by functions bounded below $\mu$ form an initial segment of order type exactly $\mu$.

1. For each fixed bound $\beta<\mu$, functions taking values in $\beta$ need use only coordinates $\nu\le|\beta|$. Remove the larger coordinates from right to left by completeness at each fixed earlier tuple. There are fewer than $\mu$ remaining representatives altogether for this bound, by strong inaccessibility.
2. Every proper initial segment below a bounded representative is therefore of size less than $\mu$. The constants from $\mu$ form an increasing sequence of length $\mu$ in the bounded part. This proves the asserted order type.
3. If $\mu$ is absent, any function representing an ordinal below the constant $\mu$ can first discard coordinates greater than $\mu$. Its remaining finite product has size less than $\mu$, so its range is bounded in $\mu$. Thus $G(\mu)=\mu$. This also applies to $\delta$.
4. If $\mu$ is present, the $\mu$-coordinate projection is below the constant $\mu$ and above every bounded representative. A function below that projection can discard larger coordinates. For each fixed earlier tuple it is regressive almost everywhere at $\mu$. Normality reduces it to a constant depending only on that earlier tuple. The earlier product is small, so this is bounded too. The projection therefore collapses to exactly $\mu$.

Membership of the projection in the constant $X$ gives (1). Finally the target is contained in $V_{\delta+\omega}$. Indeed $G$ fixes $\delta$ and its finite successors, and countable completeness on each finite support bounds the rank of each representative below some $\delta+n$ almost everywhere. Transfer of the rank bound and transitivity give the claim.

### 4.3 One fixed family realizes all trees

Code finite rooted trees with distinct natural-number labels on sibling edges by natural numbers so that every child's code is smaller than its parent's. For instance, use code zero for a leaf and
$$
t=\sum_{(i,r)\text{ at the root}}2^{\langle i,r\rangle}
$$
with Cantor pairing, where $r$ is the child code. Invalid codes act as leaves. Let $d_i(t)$ be the child code for $i$ when present and $t$ otherwise. A genuine move always goes down.

Take $\delta\in H_\omega$. For letter $i$ use §4.2 at exactly those $\mu\in E_t\cap\delta$ for which $r=d_i(t)<t$. Pick the measure to concentrate on $E_r$, possible by §4.1. Skip all other coordinates. This defines $G_i$ and its graph $B_i$ as in §2.

For every $\mu\in E_t\cap\delta$, the answers $D_\mu$ are exactly the tree with code $t$. For the empty word this follows from (1). For $iw$ an inactive letter leaves membership unchanged. An active letter samples $X_{w,j}$ on a measure concentrating on $E_{d_i(t)}$, where the answer for the shorter word is constant by induction. This proves the recursion for all words.

Every tree on any fixed finite alphabet is among the codes. All the normal measures can be chosen at once. In particular a supercompact in the original universe suffices for this version, and the assumption $\delta\in H_\omega$ suffices as well. The maps so far need not be copies of a common graph.

## 5. One graph, many copies, identical ordinal action of the copiers

The next theorem is **relative to forcing**. The distinction is important. If the universe is HOD, elementary embeddings into the same transitive class which agree on every ordinal agree everywhere. See Hamkins, Observation 2.1. I use a forcing extension in which he supplies the needed freedom. The finite tree calculations do not require forcing.

**Theorem for review.** Starting from a supercompact cardinal, in a fast function forcing extension $W$ there are one set-sized elementary map $G$, a common target $M$, and supercompactness embeddings $J_i:W\to M$ with critical point $\kappa$ agreeing on all ordinals, such that for every finite alphabet the maps $G_i=J_i(G)$ realize every finite tree in §2. All the witnessing test ordinals can be taken in
$$
\kappa<\mu<J_i(\kappa)=\delta.
$$
The restrictions $J_i\upharpoonright\eta$ for any prescribed ordinal width $\eta$ can be taken to belong to the common target by increasing the closure bound. The **inner** maps $G_i$ can disagree on ordinals in this gap. It is the **outer** $J_i$ that agree on ordinals.

### 5.1 The input from Hamkins

Use [Hamkins, *The Lottery Preparation*, Theorems 1.8, 1.13 and 2.2](https://arxiv.org/pdf/math/9808012). After fast function forcing, the supercompact survives. The generic fast function $f$ has the supercompact Menas property. Choose a supercompactness embedding $J$ with $J(f)(\kappa)$ above the closure width, chosen larger than $|V_{\kappa+5}|$ in $W$. It can also exceed the size of the transitive closure of the graph used below, by choosing the width after making that graph.

The generalized Laver function $\ell$ from Theorem 2.2 lets us choose $J_i$ with the same target and same restriction to the pre-forcing universe as $J$, but
$$
J_i(\ell)(\kappa)=i.
$$
In particular all ordinals have the same images. Only finitely many variants are needed at a time. The construction in that theorem changes the generic lift, so restrictions to sets are available. The common target retains the chosen sequence closure and all the $J_i$ have the same critical height. In particular their graphs restricted to sets of size at most the closure width lie in $M$, whenever the input set and its members are in $M$. For ordinal domains up to that width this holds automatically.

### 5.2 Making the graph before making the copies

In $W$ use §4.2 at $\kappa$ to construct a single $G$. Define the following extra parameter at a candidate coordinate.
$$
a(\mu)=\sup(H_\omega\cap\mu).
$$
At $\mu\in E_t$ below $\kappa$ use the letter $i=\ell(a(\mu))$ if $a(\mu)<\mu$, the value is defined and is a natural number. Otherwise skip the coordinate. Use exactly the action of that letter on $t$ as in §4.3. If it is active, choose any normal measure concentrating on the exact child class. This is a single set of instructions in $W$, with no dependence on a subsequently selected finite tree or copy word. Only the decoder $\ell$ and choices of witnessing measures are needed.

Now take the embeddings from §5.1. In $M$, $\delta=J_i(\kappa)$ is supercompact by elementarity, and $\kappa\in H_\omega^M$ by the chosen closure and §4.1. Let $\xi$ be the first member of $H_\omega^M$ strictly above $\kappa$, so $\xi\le\delta$. For each finite $t$, there are points
$$
\mu\in E_t^M\cap(\kappa,\xi).
$$
Indeed §4.1 at $\xi$ gives a measure concentrating on that exact class. Throughout this open interval $a^M(\mu)=\kappa$. Consequently the definition of $J_i(G)$ there always uses **letter $i$**, simultaneously at every code. Whenever a move at $\mu$ requests class $E_r^M$, its measure concentrates on that class still inside the interval, since the tail above $\kappa$ has measure one. The induction in §4.3 works unchanged inside $M$.

For any given finite alphabet these set maps belong to $M$ and can be used on each other's smaller graph restrictions there. All the answers to the word tests are absolute to $W$, because they are finite applications of set functions and comparisons of ordinals in a transitive model. This completes the construction.

### 5.3 What was used, exactly?

In the extension put $B=G\upharpoonright V_\kappa$. Then $B_i=J_i(B)$. Every $G_i$ agrees with $G$ on $V_\kappa$ since $G$ maps $V_\kappa$ into itself and $J_i$ fixes its members. The distinction among copies occurs at positions that are absent from $J_i''\delta$ in the indicated gap. No comparison of the maps $J_i$ on ordinals alone, even on arbitrarily many ordinals, detects it.

The theorem isolates two different uses of closure. The outer embeddings can put the whole original graph and the required restrictions in a common target. The inner copies have enough common domain to act on whole earlier graphs. The realization of arbitrary branching in §4 by itself does not require supercompactness. The common-target assertion uses the additional freedom from the forcing construction. That assertion has not been deduced in every universe with a supercompact.

The converse to the descent theorem is an **existence** claim. The earlier graph is deliberately built to expose this much information. A generic elementary map is not claimed to have the same capacity.

## 6. Let the graph supply the next test point

A direct way out of the fixed-point calculation is to let two words vary independently. Retain the same family of maps. Define
$$
C_{\alpha,i}(u,v)=
\mathbf 1\{G_u(B_i)(G_v(\alpha))>G_v(\alpha)\}.
$$
The first word changes the graph. The second word changes the point. The table through any given word length is finite. Unlike arbitrary predicates, both coordinates are supplied by the maps themselves.

**Cancellation.** For every letter $a$,
$$
C_{\alpha,i}(au,av)=C_{\alpha,i}(u,v).
$$
This is elementarity of evaluation at an image point. Equivalently, for any ordinal $\beta<\delta$, the answer after $a$ at $G_a(\beta)$ is the original answer at $\beta$. If $a$ moves $\beta$, it also moves $G_a(\beta)$, by strict monotonicity. Thus the tree at the new point has an actual $a$-edge leading back to the entire tree at the old point.

**Exact calculation for one map.** Take one map $G$ and write $B=G\upharpoonright V_\delta$. Let $h(\alpha)$ be the number of edges in its one-letter tree. It is finite. If $G$ moves $\alpha$, then
$$
h(G(\alpha))=h(\alpha)+1.
$$
Consequently, for $p,q\ge 0$,
$$
\boxed{\qquad
G^p(B)(G^q(\alpha))>G^q(\alpha)
\quad\Longleftrightarrow\quad p<q+h(\alpha).
\qquad}
$$
If $G$ fixes $\alpha$, every entry is false. The hypothesis that $\alpha$ moves is essential to the displayed formula. Here $G^p(B)$ is the $p$-fold image **of the graph**, whereas $G^q(\alpha)$ is the ordinary $q$-fold iterate on ordinals.

In particular, starting at height one, the square $0\le p,q<n$ is the triangular matrix $\mathbf 1\{p\le q\}$. Every row is different. A machine which reads the first counter in unary, then a separator and then the second counter in unary needs at least $n$ different states after the first block on this square. Over all lengths no single finite-state machine in this input convention suffices. This conclusion concerns the sequential input convention, not parallel reading. It is elementary and already follows for any one nontrivial map of the indicated kind.

### Two letters already separate systems with identical fixed-point answers

Here is an exact example in the class of §2, allowing the pair to vary. Use a nontrivial $F$ of that section with critical point $\mu<\delta$. One can use a single normal measure on $\mu$ in §4.2 and an inaccessible $\delta>\mu$. For positive integers $r,s$ set
$$
G_A=F^r,\qquad G_B=F^s
$$
by ordinary composition on the common domain. These are elementary into transitive sets in the single-normal-measure example. Take the class ultrapower on the universe for $F$ here, with its usual transitive class target, and restrict after taking the iterates. Each successive target is obtained by transporting the definition of the preceding inner model and its set parameters. The restriction of the outer embedding to any such definable inner model is elementary into its transported model by relativization of each formula. Each power fixes $\delta$ and its finite successors.

All these pairs have the **same** tree at $\mu$. Both letters move $\mu$. Every nonempty word applied to either graph raises its first moved point strictly above $\mu$, so both children are leaves. In fact ordinary positive powers of $F$ move the same individual ordinals as $F$.

Write $w(u)=r\,\#_A(u)+s\,\#_B(u)$. Then
$$
\boxed{C_{\mu,i}(u,v)=1\quad\Longleftrightarrow\quad w(u)\le w(v)}
$$
for either final letter $i$. The copied graph first moves $F^{w(u)}(\mu)$, and $F^{w(v)}(\mu)$ is strictly below that point if $w(v)<w(u)$. Otherwise cancel the common $F^{w(u)}$ from the evaluation. Any positive power of $F$ moves $F^{w(v)-w(u)}(\mu)$ by strict increase along the critical sequence. This proves the formula. For example, the test with $u=AA,v=B$ is false for weights $(1,1)$ and true for $(1,2)$.

For words through length $n\ge1$ the number of distinct **entire comparison tables** from this construction is exactly
$$
4\sum_{d=1}^n\varphi(d)-1,
$$
where $\varphi(1)=1$. The only positive thresholds for $s/r$ are the reduced fractions $p/q$ with $1\le p,q\le n$, all detected by $A^p$ against $B^q$. Both comparison directions are present, so equality has its own table. There are $2\sum_{d=1}^n\varphi(d)-1$ thresholds by symmetry about 1. Each threshold and each open interval gives a different table, including both exterior intervals since rational ratios suffice.

This calculation is a control. It separates the observations at fixed and moving points, but still uses only a single underlying map.

### A specific next problem

For two letters cancel the longest common prefix of the two histories. Study what is possible for
$$
C_{\alpha,i}(Au,Bv),\qquad i\in\{A,B\}.
$$
The real test is to **fix one source graph and one pair of parallel copiers** as in §5, and vary only $\alpha$ with its one-point tree held constant. Can the number of different tables grow without bound? A first test that escapes the positive-power examples is to distinguish the histories $AB$ and $BA$ as suppliers of points. Positive powers always give the same point for both. Next one could allow the graphs generated by the copies to select further test points.

The descent in §2 applied to a fixed finite tuple handles any fixed finite list of second words. It supplies no bound uniform in the length of that list. The new difficulty is to control all the points together by an intrinsic rule on the finite table. I do not yet have such a rule that yields an arithmetic lower bound.

## 7. What is established and what needs review

For tests at a fixed point the exact finite object here is the tree, including the convention for an inactive letter. Its statistics, the distinguishing-height theorem and the one-map comparison can all be proved by elementary means. The representation theorem concerns **which infinite systems of embeddings give these finite observations**. It is not a reversal of a finite existence statement to supercompactness. In fact §4 deliberately gives a weaker source once the common origin of the maps is dropped. For the larger project I would stop trying to get strength from fixed points and investigate the jointly varying histories in §6.

The finite checker enumerates the small tables in §3, verifies the stabilization and reset identities there, checks the two-letter example and constructs optimal distinguishing trees for two letters through length 12, three through 7, and four through 5. It checks the comparison counts in §6 through length 8. It does not verify the ultrapower or forcing arguments. Those are proof drafts, with the finite-support calculation in §4.2 and uniformity across the target in §5 the most useful places for independent review.

### Sources and comparisons

* Joel David Hamkins, [*The Lottery Preparation*](https://arxiv.org/abs/math/9808012), Theorems 1.8, 1.13 and 2.2 and Observation 2.1. These are the forcing and flexibility results used here. See also [*A class of strong diamond principles*](https://arxiv.org/abs/math/0211419), Theorems 38–39.
* Gabriel Goldberg, [*The uniqueness of elementary embeddings*](https://math.berkeley.edu/~goldberg/Papers/UniquenessOfElementaryEmbeddings.pdf), for context on agreement on ordinals and the importance of the common target. Miha E. Habič, [*Joint diamonds and Laver diamonds*](https://arxiv.org/abs/1708.02145), for the related distinction between predicting several objects and changing the embedding.
* Kenneth Kunen, [*Some applications of iterated ultrapowers in set theory*](https://www.math.cmu.edu/users/math/laiken/papers/IteratedUP.pdf), for background on iterations. The finite-support proof here gives the needed calculation directly. For the Mitchell-order perspective see Hayut and Poveda, [*The Gluing Property*](https://arxiv.org/abs/2212.03333).
* [*Languages of R-trivial monoids*](https://www.sciencedirect.com/science/article/pii/0022000080900033) and [Masopust and Krötzsch on partially ordered automata](https://iccl.inf.tu-dresden.de/w/images/e/e3/Masopust-Kroetzsch-poAutomata-piecewise-testability-2021.pdf). The underlying finite automata are familiar. No claim of priority for the memory formula or representation theorem is intended.
