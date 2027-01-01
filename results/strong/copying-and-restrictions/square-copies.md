> **Provenance.** Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/square-copies.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 private link replaced by a link to the public copy of the same note. Not peer reviewed.

# Copying the system of square restrictions

Strong cardinals · 26 December 2026 · Research draft for scrutiny

**Copy a map and cut its graph back to a square. Store this operation for every cutoff in one row of the same table. The row is itself an input to the copy.**

I call the resulting sentence $Q$. My proposed bounds, over ZFC, are

$$
\boxed{
\operatorname{Str}(\omega+1)\quad\Longrightarrow\quad Q
\quad\Longrightarrow\quad
\operatorname{Con}\big(\mathsf{ZFC}+\operatorname{Str}(\omega)\big).
}
$$

Here $\operatorname{Str}(\alpha)$ means that for some $\kappa$ a well-founded extender embedding $j:V\to M$ has critical point $\kappa$, $j(\kappa)>\kappa+\alpha$, and $V_{\kappa+\alpha}\subseteq M$. Thus one strong cardinal suffices. The lower bound concerns a model obtained from the finite assertion. These arrows do not establish equiconsistency, nor do they reach full strongness.

There is also a separation. Let $Q_{\rm loc}$ require each restriction operator to have a name, without requiring the whole list to have a name. Then

$$
\mathsf{ZFC}+\operatorname{Str}(\omega)\vdash Q_{\rm loc},\qquad
\mathsf{ZFC}+Q\vdash\operatorname{Con}(\mathsf{ZFC}+Q_{\rm loc}).
$$

Thus, subject to consistency, the collection of the restrictions into a single map matters even when each individual restriction is itself available for copying. Section 9 gives the comparison and its limitations.

This is a draft proof, with no independent formal verification. The sensitive parts are the passage from externally chosen finite data to a **single set** of extender components in the interpreted universe, and countable completeness there, including when its natural numbers are nonstandard. Sections 6–8 spell these out.

The background algebra comes from the parallel [replay and restrictions](../../supercompact/finite-operations/replay-and-restrictions.md) investigation. I use its bounded constant and application rows and the interpretation by pointed graphs. The present rule replaces its anticipation and replay requirements with one row of square restrictions. This is a richer algebra than the earlier splitting game. The statement has no test program, score, search recursion, or satisfaction clauses.

## 1. The rule

### One table of partial maps

Use an initial segment of the natural numbers, with a table of lookups $f[x]$. Zero is a blank answer, and may also be a key. Write $G(f)$ for the graph of nonblank answers of row $f$. For the table itself require

$$
0[x]=0,\qquad 1[0]=1,\qquad 1[x]=0\ (x>0),\qquad
f[x]>0\ \Rightarrow\ x<f,\ f[x]\le f.
$$

Use two columns of row names $K_b,S_b$ for bounded constants and pointwise application. These are the background operations.

$$
\begin{aligned}
K_b[u][v][x]&=
\begin{cases}u &u,v<b,\ x<v,\\0&\text{otherwise},\end{cases}\\
S_b[f][g][x]&=
\begin{cases}f[x][g[x]] & f,g,x<b,\\0&\text{otherwise}.\end{cases}
\end{aligned}
$$

Evaluation associates to the left. In particular $f[0]$ is an actual lookup. The rules below are checked to a prescribed finite depth, specified at the end of this section.

### A copy and a row

Choose $2<k<a<r$ and a strictly increasing copy $s$ from the prefix $[0,r)$ into the table. It fixes every label below $k$ and $s(k)=r$. The prefix is closed under the two columns. Copying preserves the algebra on this prefix.

$$
s(f[x])=s(f)[s(x)],\qquad s(K_b)=K_{s(b)},\qquad s(S_b)=S_{s(b)}.
\tag{1}
$$

**One row $d<r$ stores all the restrictions.** It has $d[t]<a$ everywhere, with $d[t]=0$ for $t\ge a$. Write $B_t=[0,t)^2$. For every $t<a$ and $f<r$ require

$$
\boxed{\quad
\begin{aligned}
 G(f)\subseteq B_t &\ \Rightarrow\ G(d[t][f])=G(s(f))\cap B_t,\\
 G(f)\not\subseteq B_t &\ \Rightarrow\ d[t][f]=0 .
\end{aligned}\quad}
\tag{2}
$$

Thus $d[t]$ takes a map living on the square to its copy cut back to that square. This tests the keys and values of $f$, regardless of how large the name $f$ is in the prefix. The copy also acts on $d$. At the skipped position $a$ include the identity

$$
                         s(d)[a][d]=d.                         \tag{3}
$$

It follows already in the limiting table, as Section 2 shows. Its inclusion in the finite test makes the interaction visible immediately.

### Exactly what is checked finitely

$Q$ says that for every $n\ge 1$ there are a finite table, three columns $K,S,s$, the indicated labels and nested sets $M_0\subseteq\cdots\subseteq M_n$ of marked labels. The inclusions may be equalities. Initially mark $0,1,2,k,a,r,d$. Check the base row conventions and regression on the whole table. Check the seed inequalities, $s(k)=r$ and (3), marking its intermediate results by the first round. The columns have values in the table, and $s$ only needs the domain $[0,r)$.

At each $i<n$ do the following on inputs in $M_i$, retaining outputs, intermediate results and witnesses in $M_{i+1}$.

* Include the successor of each marked label. It must exist, and must belong to the prefix if the label does. Include all lookups and column values on the appropriate inputs. Distinct marked labels must have distinct graphs, with a differing key retained. For each nonempty marked row retain its leftmost nonblank key.
* Check both background column identities, closure of the prefix under the columns, order and fixation for $s$, (1), and the bounds and padding of $d$ on marked inputs of the indicated sorts.
* For marked $t<a$ and $f<r$, apply (2) using the actual finite graphs. If the first graph goes outside the square, retain both coordinates of one offending edge.

Nested lookups are evaluated fully on the marked arguments. Newly retained labels need no further tests until the next round. The free boundary may contain duplicate names. The only order extremum retained is the left endpoint of a nonempty row, and it is never an operand of the copy rule as such. There is no optimization over programs or plays. The predicate checking a certificate is primitive recursive, so $Q$ is $\Pi^0_2$.

## 2. What the system does to itself

In a full table let $c_z$ denote the constant one row of length $z$. For $k<u<a$, copying $c_k$ gives $c_r$, so

$$
                       d[u][c_k]=c_u.
\tag{4}
$$

Yet $d[u]$ fixes every name $f<k$. Such a row lies on the $k$-square by regression, and $s(f)=f$. Copy the assertion about $d[u]$ using bounded transfer from Section 5. Then $s(d[u])$ fixes every name below $r$. Whenever $d[u]<t<a$, the map $d[u]$ itself lies on the $t$-square and

$$
                  d[t][d[u]]=\operatorname{id}_{<t}.
\tag{5}
$$

The identity has the blank answer at zero. Since $a$ is a limit in the construction and the lower proof, such $t$ exist. An operator that lengthens a constant map is itself sent to an identity map. This is a second application of the restriction system.

For $t<k$ we have $d[t][f]=f$ whenever $f<k$ lies on the $t$-square. Copy this bounded assertion. Now $s(d)[z]$ fixes all names $f<r$ of graphs on the $z$-square whenever $z<r$. Set $z=a$ and $f=d$. The whole system lies on this square by its bounds and padding. This proves (3) at a position skipped by $s$. At transported positions we also have

$$
s(d)[s(t)][s(f)]=s(d[t][f])\qquad(t<a,\ f<r).
$$

Ordinary lookup on transported points does not determine the clipped outputs on skipped points. For a mask $f<r$ on $k$ coding $X\subseteq k$, the bit $d[t][f][x]$ for $k\le x<t$ says whether $x$ is in the transported set. Varying the input mask at fixed $x$ gives one extender component. Varying $t$ gives all initial restrictions, and copying $d$ transports the system as a unit.

## 3. Finite extraction and recovery

In the upper direction start with a genuine well-ordered table with unique names, with no final position in either the table or the prefix. For a prescribed $n$ perform the finite marking instructions. At each round there are finitely many obligations. Retain also both values of a difference witness and the nonzero value at each left endpoint. Restrict the order to the union of the marks. Keep a lookup only when both operands and its value survive, otherwise use zero. Complete unused column entries arbitrarily in their sorts.

Deletion commutes with clipping. On the two sides of the first line of (2) one keeps precisely the edges with both coordinates retained below $t$. Tested nonmemberships in a square have retained counterexamples. Successors of tested labels survive, and no assertion about newly added boundary rows is needed. This proves finite extraction including the full-graph checks.

Conversely take a nonprincipal ultraproduct of witnesses of depths tending to infinity. Keep the union of the sets marked by a standard finite stage. All finite tuples from it appear together at some such stage. The rules give closure and all the indicated equations there. A nonempty row has its left endpoint, and different names are distinguished. Failure to lie on a square is absolute to the resulting structure because one offending edge survives. Thus (2) holds for the resulting graphs. This constructs a full extensional table in an ambient set. Its order may be externally ill-founded.

## 4. Upper construction

Take $j:V\to M$ witnessing $\operatorname{Str}(\omega+1)$ at $\kappa$. Put

$$
\gamma=\kappa+\omega,\qquad \lambda=|V_\gamma|,\qquad k=\kappa,\quad a=\lambda,\quad r=j(\kappa).
$$

Here $\lambda=\beth_\omega(\kappa)$, writing the beth iteration from $\kappa$, and is a strong limit. Since $V_{\gamma+1}\subseteq M$, every relation of any fixed finite arity on $V_\gamma$ belongs to $M$, using ordinary tuple coding at the limit $\gamma$. In particular a well-order of $V_\gamma$ of type $\lambda$ belongs to $M$, and its collapse there gives the enumeration. Thus $M$ has every relation of fixed finite arity on $\lambda$ and computes its cardinality correctly. In $M$ the inaccessible $j(\kappa)$ is above $\gamma$, so $\lambda<r$. The embedding can be taken extender-coded so its restrictions to sets are sets.

### Naming maps

On an uncountable strong limit cardinal $\mu$ name exactly once every partial graph with keys and positive values bounded below $\mu$. Give first priority to graphs of smaller least strict coordinate bound, well-ordering each tie class in initial cardinal length. Reserve labels 0 and 1. At label $\eta\ge2$ take the earliest unused eligible graph, requiring keys $<\eta$ and values $\le\eta$. The singleton edge $0\mapsto\eta$ is always fresh. After its common coordinate bound a bounded priority segment has all its graphs eligible, and its order type bounds the remaining time.

At **every** uncountable strong limit cardinal $\chi\le\mu$, for $b<\chi$, all graphs in the $b$-square receive names uniformly bounded below $\chi$. The priority segment has size less than $\chi$ by the strong limit bound, hence order type less than the initial ordinal $\chi$. This works even at singular $\chi$. Construct $K_b,S_b$ by naming the innermost rows first and then the arrays of their names. The uniform bound permits each step.

### Making the source literally a prefix of the target

First build such a table $C$ on $\kappa$. Its image $j(C)$ is a table on $r$ in $M$. It extends $C$ as an initial segment because every old row is bounded by its name and the old column values are below $\kappa$. Regard $j(C)$ as a partial construction in $V$. It may omit many bounded graphs that exist in $V$.

Choose a strong limit $\mu>r$ in $V$. Extend the table $j(C)$ to a table $A$ on $\mu$ by the priority procedure above, skipping already used graphs. All earlier rows have coordinates below $r$, so at each new position $\eta\ge r$ the edge $0\mapsto\eta$ is still fresh. For each fixed bound below $\mu$ the earlier segment of length $r$ and the time to exhaust the relevant priority segment still sum to an ordinal below $\mu$. The existing column equations remain valid on the longer table by regression and blank padding. Thus the old column names can be kept.

Now take $T=j(A)$ and $s=j\upharpoonright r$. Since $A\upharpoonright\kappa=C$, elementarity gives

$$
                   T\upharpoonright r=j(C)=A\upharpoonright r.
$$

This is why **one table suffices**. The copy $s$ on this very prefix preserves lookup and both columns by elementarity from $A$ to $T$. Both the segment and the full table of $T$ have unique names, and the prefix is closed under the columns.

### Naming all restrictions at once

Work with the shared prefix $j(C)$. For each fixed $t<\lambda$, every row of the prefix on the $t$-square has name uniformly bounded below $\lambda$, by the naming bound at $\lambda$ in $M$. For each such $f$ the clipped graph $G_T(s(f))\cap B_t$ is in $M$ and has its own unique prefix name, with the same uniform bound. Form in $V$ the graph sending those $f$ to the resulting names, with blank answers omitted. It is bounded below $\lambda$, belongs to $M$, and therefore has a prefix name $h_t<\lambda$.

The graph $t\mapsto h_t$ for $t<\lambda$, omitting blanks, is a relation on $\lambda$. It too belongs to $M$, even though its definition used $s$ externally. It has a name $d<r$ in $j(C)$ by fullness there. This is exactly (2). Section 2 gives (3). Apply Section 3.

In particular the upper proof uses no anticipation function and no assumption that $M$ contains $j\upharpoonright\lambda$. The rank of the graph of the **clipped** system is the point of using strongness here.

## 5. What the background application algebra gives

For the lower direction work in the full table obtained from the finite witnesses. Write $I=T_{<k}$ and $J=T_{<r}$. The language of these cuts is order, zero, one and lookup. It has no truth predicate and no copy symbol. Regression makes it closed under lookup.

### Bounded calculations

In $J$ or $T$ one can tabulate an application expression on $[0,b)$ with blank padding. Here are details to make the transfer to possibly ill-founded tables precise.

* A constant $z$ is tabulated by $C_b(z)=K_c[z][b]$ for $c>b,z$.
* Take $b>1$. The variable is tabulated by first making $F=S_c[K_b][C_b(1)]$ for a sufficiently large $c$, then $S_h[F][0]$ for a sufficiently large $h$. On $x<b$ the lookup is $K_b[x][1][0]=x$. For $x\ge b$ the partially applied row $K_b[x]$ is empty by extensionality applied twice. This gives the padding.
* For pointwise application use $S_c[P][Q]$ with $c$ larger than both tabulating names and $b$. Outside the interval the first tabulation is blank.

For several variables use a common box with fixed bound $b>1$. During abstraction in one variable, the constant for another variable $z$ is the expression $K_c[z][b]$. All intermediate expressions have uniform bounds in the remaining variables by regression. Choose each next cutoff above previously obtained bounds, using only fixed column labels. These same inequalities hold in the image box. Boolean order $x<y$ is computed by $K_c[1][y][x]$, negation of a bit $z$ by $1[z]$, and gating $v$ by bit $z$ by $K_c[v][z][0]$. This allows variable and shorter cutoffs. Existential quantification over a bounded interval amounts to tabulating the Boolean body and testing its name for being nonzero. Extensionality is used here.

For example, after tabulating a Boolean condition on $y<w$, its row name $p$ is zero exactly when there is no witness. The bit $1[1[p]]$ therefore computes the existential quantifier. When $w$ varies in a fixed larger box, first gate the condition by $y<w$ and tabulate on the whole box. This also works for a bound that is itself a lookup expression by regression.

It follows by induction on ordinary formulas that $s$ transfers bounded formulas from $J$ to $T$. Parameters in $J$ can lie outside the intervals being tested. All auxiliary cutoffs and column labels in the source calculation lie in $J$ by closure and the absence of a last label there. Every nonempty bounded definable subset has a least element by tabulating its mask and using the left endpoint. Relativizing formulas to $k,s(k)$ yields

$$
                              I\prec J .
\tag{6}
$$

This remains true with any fixed finite list of extra predicates read on the smaller cut from row parameters in $J$ and on the larger cut from their images. This statement is a scheme in the proof, not in the finite principle.

### Bounds in the cuts

The point $k$ has no immediate predecessor. Otherwise the predecessor would be fixed and immediately precede $s(k)$, contrary to the gap. There is a nonzero limit below $k$. Otherwise $k$ would be the first nonzero limit in $J$, while the bounded transfer of this property to $s(k)$ would contradict the presence of $k$ in $T$ with the same predecessors. Both cuts have definable least elements of nonempty definable classes and no last point.

In $I$ a definable function on a bounded domain has bounded image. If it were cofinal, it would remain cofinal in $J$ by (6), yet all arguments are still old and so are all their uniquely specified values. This also works for finite boxes. It transfers to $J$.

A mask on $b$ has entries only 0 and 1, blank for keys $\ge b$. Whether a row is a mask is bounded because nonblank inputs are below its name. For $b<k$ every $J$ mask $f$ on $b$ satisfies $s(f)=f$. Indeed the copy is again a mask on $b$ by bounded transfer, and agrees at every key below $b$ by fixation. Apply extensionality in $T$. Since $s(k)=r$ and $f<r$, this forces $f<k$.

Now tabulate any definable bounded subset of $I$ in $J$, relativizing quantifiers to $k$. The preceding observation puts its mask in $I$. Further, in $I$ the names of masks on each $b<k$ have a **common bound**. Otherwise they remain cofinal in $J$ by (6), contradicting the fact just proved that they are all below $k$. The mask-existence and uniform-bound statements transfer to $J$ for each defining formula. This argument did not use $d$. It isolates what was already available from the background copy.

A definable pairing injection on each cut can now be obtained by taking the mask of the set of the two names for $\{x\}$ and $\{x,y\}$. All three masks exist, and distinct ordered pairs give distinct results. The image of a bounded box is bounded. This suffices for coding relations on small sets.

### Interpretation of a set universe

Here are the details of the interpretation. Use either cut. Call a definable set of labels small if bounded in the cut. Definable images of small sets are small. A uniformly definable small family of small sets has small union, by taking the least strict bound of each member and bounding the resulting function. Masks give a small definable space of codes for the definable subsets of each small set. Using the pairing injection, the same holds for its finite relations. Every code denotes a definable subset. Thus quantification over subsets of one fixed small set, in this interpretation, is quantification over labels.

Represent an object by a small directed graph with a distinguished root. Require every nonempty coded subset of vertices to have a vertex with no child inside the subset. This is a first-order condition on the code. Identify two rooted objects if a relation pairs their roots and matches children in both directions at every related pair. This bisimulation relation can itself be coded on the bounded product. Identity, reversal and composition give equivalence. A member is an object equivalent to the graph rooted at some child of the root. Membership respects equivalence. If two roots have the same members, use the definable relation of equivalence between their vertices and add the pair of roots. This proves extensionality.

A uniformly definable small family of objects can be assembled under a new root, using tagged disjoint copies and bounded union. The internal well-foundedness condition persists, since a nonempty definable subset meeting a component has a minimal vertex in that component. Ordinary formulas on objects translate to formulas on codes. This gives the following checks.

* Empty set, pairing and union use assembly with zero objects, two objects or the grandchildren of a root. Separation uses the definable selection of its children. For Foundation choose a minimal vertex among those equivalent to a member.
* For Power Set use the common bound on masks of the child set to assemble all selections of children. Every internal subset has such a selection, given by equivalence to one of its children.
* For Replacement choose the least representative of each unique output by definable minimization, then use bounded image and assembly. For Choice take the least child index representing each distinct member and the least child of that representative when nonempty.
* The graph of predecessors through a point $x$, rooted at $x$, represents an ordinal $\bar x$ with members exactly $\bar y$ for $y<x$. The first nonzero limit gives Infinity. These exhaust the ordinals. An ordinal above all of them would have a small set of children from which those representing the $\bar x$ give a definable surjection onto the cut. This contradicts bounded image.

Call the interpreted universes $W_I,W=W_J$. They satisfy ZFC. The construction is uniform in syntax, including induction on formula codes for the schemes in the ambient metatheory. We do not assume external well-foundedness. A useful consequence of assembly and Separation is that a definable, representative-independent property in the cut selects a set from any **set of objects** already in the interpretation. This applies even if the defining property quantifies over the whole cut. From (6) we obtain an elementary map $i:W_I\to W$ taking an old graph code to the same code. Its ordinal image is precisely the segment below $\theta=\bar k$. Set $\delta=\bar a$ in $W$.

## 6. Collecting the restrictions inside the interpreted universe

The following two observations are essential.

**The old width is a strong limit cardinal in $W$.** For $b<a$ with $\bar b$ infinite, take a subset of $\bar b$ in $W$ **containing zero**. It has a unique 0–1 mask $g$ on $b$ in $J$ by Section 5. Its graph is in the $b$-square. Since $g[0]=1$, ordinary copying gives $s(g)[0]=1$. Thus the clipped graph on $b$ is nonempty, even when most of the original mask moves out of the square. By (2) and regression,

$$
                  d[b][g]\ne0,\qquad g<d[b]<a.
\tag{7}
$$

The association of a subset to this label is definable on codes in $J$. Its graph is a set of $W$ by the selection observation in Section 5, on $\mathcal P(\bar b)\times\overline{d[b]}$. Inside $W$, the family of subsets containing zero is equinumerous with $\mathcal P(\bar b)$. For instance, shift the natural numbers up one and leave the remaining ordinals fixed, then adjoin zero. Hence $\mathcal P(\bar b)$ injects into an ordinal strictly below $\delta$. If $\delta$ were not a cardinal, take $\bar b=|\delta|$ for a contradiction. The same inequalities now give strong limit. Also $\theta$ is a limit of infinite cardinals in $W$. Every old ordinal is below another old cardinal by the elementary map $i$, and $\omega^W<\theta$.

**One set of decisions.** For $X\subseteq\theta$ in $W$ let $g_X$ be its $J$ name as the characteristic mask on $k$ with values 0 and 1. Think of $\widehat X$ as the predicate on the ordinals of $W$ read from $s(g_X)$. For any fixed finite family of such parameters, bounded transfer gives the elementary extension in the predicate language

$$
(W_I,\ X_1\text{ on its ordinals},\ldots)
     \ \prec_i\ (W,\ \widehat X_1,\ldots).
\tag{8}
$$

On the left an ordinal with image $\xi<\theta$ satisfies the predicate just when $\xi\in X_1$. These need not be set parameters of $W_I$. The right-hand predicate may use a name above $J$. For $k\le t<a$ and $x<t$, (2) nevertheless gives

$$
              \bar x\in\widehat X\quad\Longleftrightarrow\quad
                      d[t][g_X][x]=1.                     \tag{9}
$$

Indeed $g_X$ is on the $t$-square and the only positive answer of its image is 1. Since $\delta$ is a limit, every $x<a$ is covered by such a $t$. In (9) the **single parameter $d$ lies in $J$**. We may thus select, inside $W$, a relation

$$
              L\ \subseteq\ \mathcal P(\theta)\times\delta,\qquad
              L(X,\bar x)\ \Longleftrightarrow\ \bar x\in\widehat X.
\tag{10}
$$

To see this explicitly, on codes for the indicated product ask in $J$ for the unique mask of $X$ on $k$ and for some $t$ with $k\le t<a$, $x<t$ and the indicated answer. Independence of $t$ follows from (9). Section 5 gives the selected set. Thus we have collected the answers for **all subsets at once and all seeds below $\delta$ at once**. Merely having a predicate for each fixed $X$ would leave a serious gap.


## 7. The extender inside $W$

Use a fixed parameter-free ordinal coding of finite tuples. For example order finite tuples by the maximum of their length and entries, then by length, then lexicographically. Take the ordinal position of a tuple. Initial segments of this order are sets. In either universe the codes of all finite tuples below any uncountable initial ordinal are below that ordinal, by cardinal counting. This holds at $\delta$ and at $\theta$ in $W$. Coding and decoding agree under $i$. In particular even a $W$-finite tuple of ordinals below $\theta$ is in the range of $i$, since its code is below $\theta$ and its decoding is unique. All natural numbers of $W$ are in that range.

For $X\subseteq\theta^m$ put $X^\circ=\{\operatorname{code}(v):v\in X\}$. For each $W$-finite tuple $u$ of length $m$ from $\delta$ define in $W$

$$
                 X\in E_u
   \quad\Longleftrightarrow\quad L(X^\circ,\operatorname{code}(u)).
\tag{11}
$$

This is a set-indexed family in $W$ by (10). Tuples with repetitions simplify the verification. One can restrict to increasing tuples using their coordinate maps. In the next arguments the elementary extension (8) is used externally to verify statements **in** $W$ about that set. Only a fixed finite number of ordinary formulas are used, independently of $m$.

### Coherence and completeness

Boolean identities for relations on $\theta^m$ are true as predicate identities on tuples of ordinals of $W_I$. Extend the predicates on the codes by (8). The same identities hold on tuples of ordinals of $W$. Evaluating at $u$ proves the ultrafilter laws. If $v$ is obtained from $u$ by a coordinate map, the identical argument applied to inverse image gives coherence. The coordinate map is a finite list of naturals, available as a parameter under $i$. Strict ordering, repetition of coordinates and equality to any specified old ordinal are preserved by the same test.

Here is the stronger, simultaneous countable completeness check. Take in $W$ any sequence $(u_n,X_n)_{n<\omega}$ with $X_n\in E_{u_n}$. Enumerate the union of the entries of the $u_n$ without repeats by an initial segment of $\omega$, padding an assignment to domain $\omega$ as necessary. Let $p_n$ give the list of indices producing $u_n$. The empty case is harmless. Use two predicates on ordinal codes below $\theta$:

* $P$ codes the relation between $n$ and the natural-number code of the finite index list $p_n$.
* $Y$ codes all pairs of $n$ and tuple codes belonging to $X_n^\circ$.

Use a fixed coding of finite lists of naturals by naturals for $P$. Transfer both predicates by (8). The natural numbers and these index lists are all old. Thus the extended $P$ gives the very same pattern in $W$. For each $n$ the extended section of $Y$ agrees with the separately extended $X_n^\circ$ on all tuple codes of the right length. To prove this, use (8) for the equality of the two sections with the single parameter $n$. This is a fixed formula for every $n$, and the chosen extensions of $Y,P$ do not change.

In $W$ with the two extended predicates the following first-order statement is true:

> There is a function from the natural numbers to the ordinals whose tuple at the index list for each $n$ passes section $n$ of the second predicate.

The enumeration of actual seeds witnesses it by (11). Transfer the statement back by (8). Its witness in $W_I$ maps to a function in $W$ with values below $\theta$, since every natural argument is old. The predicates there assert precisely that the corresponding tuples lie in the original $X_n$. This is a single assignment of old ordinals to the union of seeds satisfying all constraints. It proves simultaneous countable completeness for the entire family in $W$. In particular the witness is in $W$ even if the enumeration or its natural-number domain is nonstandard externally.

The resulting extender ultrapower is well-founded internally. A descending membership sequence of representatives would give countably many measure-one conditions on the concatenated supports saying that the later value belongs to the preceding one. One simultaneous assignment realizes all of them, contradicting Foundation in $W$. The ordinary finite-support Łoś proof uses coherence to bring finitely many representatives to the union of their supports, and Choice for witness functions. Predecessors of a representative can be taken from a set by bounding their values in the union of its range together with a default value. Thus the ultrapower is set-like and can be collapsed. See [Karagila, *Large Cardinals*, Section 4.2.2, especially Exercise 4.17](https://karagila.org/files/LC-2025.pdf) for the usual criterion.

### Why the seeds are the actual ordinals

Work with the internal extender embedding $j_E:W\to N$ in the usual sense of its definition by a set in $W$. Let $\iota(\beta)$ be the singleton seed represented by the identity at $\beta<\delta$. These are increasing ordinals below $j_E(\theta)$. For $\xi<\theta$ we have $\iota(\xi)=j_E(\xi)$ by the test for equality to a specified old ordinal.

Suppose $[u,f]_E<\iota(\beta)$. Modify $f$ on an irrelevant set to be ordinal-valued below $\theta$ everywhere. Encode its graph by a predicate on tuple codes and extend by (8). On all ordinal tuples in $W$ the extended graph is functional and total, because the old graph is so on the ordinals of $W_I$. Let $z$ be its unique output on $u$. In $W_I$ the predicate defining the test $f(v)<y$ is equivalent to the existence of an output of this graph below $y$. Extend the test predicate and the graph jointly and evaluate at $(u,\beta)$. By the assumed comparison and (11) we obtain $z<\beta$. Apply the equality test $f(v)=y$ at $(u,z)$ in just the same way. This gives $[u,f]_E=\iota(z)$.

The seed image is therefore an initial segment. This assertion only concerns the set-sized ordinal ultrapower below $j_E(\theta)$ and its seed map, which are internal to $W$. The internal increasing enumeration of an initial segment is the identity, hence in $W$

$$
\iota(\beta)=\beta\ \ (\beta<\delta),\qquad
\operatorname{crit}(j_E)=\theta,\qquad j_E(\theta)\ge\delta.
\tag{12}
$$

The seed calculation is essential. A mere increasing sequence of indiscernible points in a target would not justify the power-set argument below.

## 8. How much rank is present?

On $\theta^2$ in $W$ form the set $Y$ whose interpretation on labels is $f[x]=1$. Its existence follows by the selection observation in Section 5. The extension of its coded predicate on $J$ is exactly the same lookup test there. To see this, work at the level of the expanded cuts underlying (8). In $I$ the mask for $Y^\circ$ at the code of an ordinal pair gives 1 exactly when the lookup on its two labels gives 1. Here ordinal coding is interpreted as in Section 7. This is an ordinary formula of the cut with the extra mask predicate, so it transfers to $J$. It requires no definability of lookup in the pure membership language of $W_I$. From (11)–(12),

$$
(\bar f,\bar x)\in j_E(Y)
\quad\Longleftrightarrow\quad f[x]_T=1
\qquad(f,x<a).
\tag{13}
$$

For every infinite ordinal $\mu<\delta$ and every $Z\subseteq\mu$ in $W$, take whichever of $Z$ and $\mu\setminus Z$ contains zero. By (7) its mask has a name $c<a$. By (13) the chosen set is the section of $j_E(Y)$ at $\bar c$, restricted to $\mu$. The section and its complement in $\mu$ belong to $N$ by Separation there. Thus $N$ contains every subset in $W$ of every ordinal below $\delta$.

In $W$ every object of hereditary size below $\delta$ is coded by a well-founded extensional relation on an ordinal of size below $\delta$, together with a root. Finite tuples can be coded below some ordinal $<\delta$ by the ordinal coding above. The relation and root are thus available to $N$, which computes the same collapse by transitivity. Hence $H_\delta^W\subseteq N$.

The critical point is measurable in $W$ by (12) and the derived measure. In particular $|V_\theta|=\theta$ there. Strong limit of $\delta$ gives $|V_{\theta+n}|<\delta$ for each internal natural number $n$, by induction in $W$. Consequently $V_{\theta+\omega}\subseteq H_\delta^W\subseteq N$, and $j_E(\theta)\ge\delta>\theta+\omega$. No regularity assumption on $\delta$ is needed. This proves in $W$ the set-coded assertion $\operatorname{Str}(\omega)$. Ambient ZFC now has a set model of the indicated theory and proves its consistency.

## 9. Controls, limitations and checks

### Naming each operator separately

Define $Q_{\rm loc}$ by replacing the label $d$ with an external column $h_t<a$ for $t<a$. Use $h_t$ in place of $d[t]$ in (2) and mark it on each marked cutoff. Keep both ordinary combinators, the copy, gap and all the restriction checks. The column values themselves are labels and are copied like any other label. Omit (3), which requires the column itself to be a label. This remains a single finite assertion. A witness to $Q$ supplies one to $Q_{\rm loc}$ by reading the named row as the column at tested cutoffs, filling unused entries with zero and keeping the same marks.

**Local upper bound.** Assume only $\operatorname{Str}(\omega)$. In Section 4 we now have $V_{\kappa+\omega}\subseteq M$. The two universes agree on each $V_{\kappa+n}$ and its cardinality, by coding well-orders at a finite number of further ranks. Their sizes have the same supremum $\lambda$ in both universes, and $j(\kappa)>\lambda$ by inaccessibility in $M$. For every $t<\lambda$ a sufficiently high finite level admits an injection of $t$ into it in $M$. Every binary relation on $t$ in $V$ can be transported there, yielding a relation in a further finite level, so is in $M$. The construction of the shared prefix works unchanged. Each individual restriction operator has its graph bounded below some $b<\lambda$, by the uniform naming bound for its fixed square. Hence that graph is in $M$ and has its required name. The whole graph $t\mapsto h_t$ is no longer required to belong to $M$. The external column suffices.

**Local lower bound.** The construction through (8) still works, using $h_b$ in (7) for each individual $b$. For any fixed infinite $\mu<\delta$, choose a cardinal $\nu<\delta$ above $\theta,\mu$ and above the label bound in (7) for $\mu$. Such a cardinal exists by strong limit. Take $t$ representing $\nu$. In place of (10) use the single operator $h_t$ at $t$ to obtain the relation on $\mathcal P(\theta)\times\nu$. All of Section 7 works with this support. The section argument of (13) now gives every subset of $\mu$ in the ultrapower, since both the seed naming the mask for the set or its complement and the queried positions are below $\nu$. It also gives the subsets of all smaller ordinals. Thus in $W$, for every infinite $\mu<\delta$ there is an extender as above whose ultrapower contains every set of hereditary size at most $\mu$. Applying this to $|V_{\theta+n}|$ gives, with one and the same critical point, strongness up to $\theta+n$ for each internal finite $n$. The argument does not give one extender that works simultaneously for all these ranks.

**Strict comparison.** The fixed proof of $Q_{\rm loc}$ from $\mathsf{ZFC}+\operatorname{Str}(\omega)$ gives a primitive recursive proof translation. The lower bound for $Q$ therefore implies $\operatorname{Con}(\mathsf{ZFC}+Q_{\rm loc})$ over ZFC. By second incompleteness, if $\mathsf{ZFC}+Q_{\rm loc}$ is consistent it does not prove $Q$. In particular this also rules out a proof of $Q$ in $\mathsf{ZFC}+\operatorname{Str}(\omega)$ under consistency of the latter theory. This comparison uses collection in the table. It is independent of how quickly the marks grow.

### Which part supplied the strength?

**The copy alone.** Delete the system entirely, keeping the same background algebra and the copy. One measurable suffices. Use a normal ultrapower at $\kappa$, choose any $\kappa<a<j(\kappa)$ and use the shared prefix construction in Section 4. No agreement on power sets above $\kappa$ is needed. Conversely Section 5 gives a consistency lower bound of at least ZFC for this stripped version. Thus some of the strength is already present in the algebra with a copy.

**The role of self-action.** The same row $d$ is both the input to $s$ in (3) and the parameter that collects the extender in (10). Passing from individual operators to this one copyable row has a proposed strict lower bound. The identity (3) itself is redundant in the limit and could be deleted from the finite statement without changing provability over ZFC, by recovery and re-extraction. For re-extraction from a possibly ill-founded order use the left endpoints and successors supplied by recovery. The argument does not show that the single equation alone has substantial strength. Also the lower proof of the extender bound uses (2) only on masks. Its action on more general maps makes the second application (5) visible but could be weakened if a smaller principle were wanted.

**Expressive power.** The two combinator columns are substantial. They allow bounded abstraction. The finite object is an algebra of maps with no list of axioms of set theory or satisfaction predicates among its entries. It is less elementary in appearance than a one-operation multiplication table. The bound concerns fixed degrees of strongness. It would not by itself calibrate the assertion at an unbounded strong cardinal.

### Related literature and checking

Wilson's [*The large cardinal strength of weak Vopěnka's principle*](https://arxiv.org/pdf/1907.00284), Sections 2–3, reconstructs extenders from homomorphisms on algebras of relations using projection and well-foundedness conditions. Here the coordinate maps and the simultaneous well-foundedness argument arise in the lower proof from bounded application and the ability to transfer predicates. The paper does not state the finite assertion here. I make no priority claim.

Run `python3 check-square-copies.py` with assertions enabled. The example passes **one** round with extra marked labels. It checks 20,000 column identities, 81 lookup-copy equations and 33 in-square graph comparisons. A constant of length 8 becomes one of length 16. At cutoff 80 the operator that made this change is itself sent to the identity. The program rejects a corrupted copy of the system at the skipped cutoff, and separately rejects a change at one skipped key that is invisible on transported inputs. The program is a check of the finite definitions and examples. It does not check the infinite constructions or verify the consistency proof.
