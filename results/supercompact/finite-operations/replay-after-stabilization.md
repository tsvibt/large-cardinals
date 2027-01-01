> **Provenance.** Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/replay-after-stabilization.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Replay after stabilization

Large cardinals project · 26 December 2026 · Research proof draft

**Question.** Can a canonical finite algebra have an elementary construction, with a large cardinal needed only to prove the existence of long replays of its stabilized outputs?

I get a candidate with the following proposed bounds over ZFC. Write $S_j$ for existence of a $j$-subtle cardinal, and $T_{\rm sub}=\mathsf{ZFC}+\{S_j:j=1,2,\ldots\}$ for the theory with one axiom per index.

$$
\exists\text{ supercompact}\ \Longrightarrow\ 
\exists\text{ measurable}\ \Longrightarrow\ 
(\forall j\ge1\ S_j)\ \Longrightarrow\ 
\mathsf R\ \Longrightarrow\ \operatorname{Con}(T_{\rm sub}).
$$

The last step uses Harvey Friedman's published reversal for finite functions, with the entry point identified in §6. This is in the range of his results. There is no evidence here for strength near supercompactness. The new arguments are drafts, without independent verification.

The most informative control is internal to the same algebra. **ZFC proves simultaneous replay of all the first $b$ powers, for every prescribed $b$.** The potentially independent assertion asks only for replay of the final idempotent. Each operator reaches its idempotent within the size of the alphabet. That size is selected after the parameters are given. For the first nontrivial word length the sharp alphabet size for one step is 12. Two steps already require at least 16 (§7).

## 1. The algebra

Let $X=[N]=\{0,\ldots,N-1\}$ and take words $x\in X^n$ of length $n\ge1$. Put $h(x)=\max_i x_i$. Let $P$ be the set of all partial maps
$$
 f:X^n\rightharpoonup X,\qquad f(x)\le h(x)\text{ wherever defined}.
$$
Zero is a genuine answer. Blanks are separate. Equivalently send each word to the constant word on its answer, making these partial transformations of the word space. Order partial maps by graph inclusion, denoted by $\subseteq$.

Use the full finite transformation monoid $P^P$ under ordinary composition. Increasing partial bijections of $X$ also act on graphs, by changing every letter in the keys and values. Write $uf$ for this action when $u$ covers all letters of $f$.

Inside the monoid distinguish the following operators $F:P\to P$. They preserve domains and satisfy three conditions, with $x$ in the indicated domains. Write $f_{<a}$ for restriction to words of height strictly below $a$.

1. **Relabeling.** If $uf$ is defined, so is $uF(f)$ and $F(uf)=uF(f)$.
2. **Delay.** If $f_{<h(x)}=g_{<h(x)}$ and $x$ belongs to both domains, then $F(f)(x)=F(g)(x)$.
3. **Order.** If $f\subseteq g$ and $x\in\operatorname{dom}f$, then $F(g)(x)\le F(f)(x)$.

These operators form a distributive lattice under pointwise minimum and maximum. Use the following intrinsic size parameter. The **width** of $F$ is the least $w$ such that for every $f,x$ with $x\in\operatorname{dom}f$, some $g\subseteq f$ on at most $w$ keys has $x$ in its domain and
$$
                           F(g)(x)=F(f)(x).
$$
This is a bound on how small a restriction can retain an individual answer. The family of width at most $n$ is closed under pointwise minimum. It need not be closed under composition. All powers are taken in the ambient transformation monoid.

Every object just specified can be enumerated by elementary arithmetic. For example $|P|\le(N+1)^{N^n}$, and the monoid has $|P|^{|P|}$ elements. Each condition can be tested by bounded loops on these finite sets. There is no partial multiplication table to complete.

**Stabilization.** The delay law and domain preservation imply
$$
                         F^N=F^{N+1}=(F^N)^2 .
$$
On a fixed domain the outputs on height zero are determined after one application. Inductively those at height $j$ are determined after $j+1$ applications, independently of all starting values. Write $F^\infty=F^N$.

## 2. The finite replay assertion

An allowed domain $D\subseteq X^n$ contains every constant word and is closed under coordinate reselection, meaning that with $x$ it contains every word made from the letters of $x$. Equivalently, choose an ordered simplicial complex on $X$ and use the words supported on a face. Write $m_D(x)=h(x)$ on $D$, undefined elsewhere, and
$$
                         L_F=F^\infty(m_D).
$$

Choose $a_0<\cdots<a_n$ in $X$ with $\{a_0,\ldots,a_n\}^n\subseteq D$. For each $0\le i<n$ take a strictly increasing map $s_i:[0,a_n)\to X$ satisfying
$$
 s_i(x)=x\quad(x<a_i),\qquad
 s_i(a_j)=a_{j+1}\quad(i\le j<n).
$$
Extend each $s_i$ coordinatewise to words. Require the single family of graph inclusions
$$
 \boxed{\qquad s_i\big((L_F)_{<a_n}\big)\subseteq L_F
       \qquad(i<n,\ \text{all distinguished }F\text{ of width at most }n).\qquad}   \tag{R}
$$

That is, for every $x\in D$ with $h(x)<a_n$, the word $s_i x$ belongs to $D$ and $L_F(s_i x)=s_i(L_F(x))$. Only forward inclusion is required. All old entries on the prefix are replayed. There is no obligation to reflect missing entries outside the image. An erased subgraph of this replay is automatically the image of the corresponding erased source graph, by injectivity.

**$\mathsf R$.** For every $n\ge1$ some $N\ge n+1$, domain $D$ and shifts as above satisfy (R). The very same $D$ and shifts serve the whole indicated part of the algebra. There is no input operator, coloring or externally chosen score. This is an arithmetic $\Pi^0_2$ statement. Equivalently, define the maximum length of such a chain in the algebra on $[N]$ for word length and width bound $n$. The assertion asks that some $N$ give at least $n+1$ points, with the analogous shift convention for the longer chain. For this last equivalence truncate a longer chain after its first $n+1$ points and restrict its first $n$ maps.

**Bounded powers.** In $\mathsf R_{\rm fin}$, for every $n,b\ge1$ find $N,D$ and shifts satisfying (R) simultaneously with $F^t(m_D)$ in place of $L_F$ for every $0\le t\le b$. Both the word length and the number of powers are universally quantified before $N$. The generating transformations, domains and replay condition are identical.

### Why this is an internal replay question

Relabeling a whole input graph commutes automatically with every power. The difficult comparison is with the output on the **larger domain already present**, where there can be additional entries in the gaps. On the original prefix, delay ensures that recomputation on the prefix alone gives exactly the restriction of the original computation. The question is whether its transported output survives recomputation in the presence of those extra inputs.

The one-step order law would explain some of this behavior if it survived taking powers. It can fail after just two applications. See §7.

## 3. A finite list of operators suffices uniformly in the alphabet

Fix $n$ throughout the proof. Set $q=n(n+1)$. Look at the distinguished operators on the alphabet $[q]$ of width at most $n$. This is a finite list. Here is how to interpret a member $F$ of that list over any well-order $Y$, on arbitrary domains, including infinite ones.

At a word $x$ of height $a$, consider each partial submap $g\subseteq f_{<a}$ of at most $n-1$ entries. Adjoin $x\mapsto a$ to $g$. At most $q$ letters occur. Relabel them increasingly into $[q]$, apply $F$ at the relabeled $x$ and undo the relabeling. Call the result $v_F(g,x)$. The relabeling law applied to the identity on the letters in use guarantees that the answer is among these letters. The law also makes it independent of the relabeling. Put
$$
                   \widetilde F(f)(x)=\min_g v_F(g,x) .
                   \tag{1}
$$
There is always the empty $g$. The minimum exists and is attained, since the answers are ordinals or elements of a well-order. Keep exactly the original domain.

**Verification.** Relabeling, delay and the order law follow directly. For any minimizing $g$, restriction of $f$ to $\operatorname{dom}g\cup\{x\}$ keeps the answer, by (1) and the order law. So the width is at most $n$. On $[q]$ each candidate is at least $F(f)(x)$ by the order law and delay. A width witness for the latter, after deleting its rows at heights at least $a$ except for $x$, gives equality. Changing the value at $x$ to $a$ has no effect by delay. Thus the extension is exact.

Conversely any qualifying operator on a finite alphabet of size $N\ge q$ restricts to one on $[q]$, and the same argument recovers it by (1). So simultaneous replay really can be studied using this one list. Formula (1) is a derived description of operators already fixed by their finite tables. It is not an extra recursion in the finite statement.

## 4. A common finite extraction argument

Use a well-order $Y$ and the full domain $Y^n$. Use one of two calculations.

* For stabilization, for each operator on the finite list compute a map $l_F$ by recursion on height. At $x$ apply (1) using the already computed lower answers. This is the unique fixed point on that domain.
* For the first $b$ powers use the initial map $x\mapsto h(x)$, then (1) in parallel for each step through $b$.

For every answer calculated using (1), select a minimizing submap $g$. For definiteness minimize the number of keys first and then their increasing lexicographic list. The answers on those keys are already determined by the preceding calculation. Record the tuples of keys by finitely many functions, padding unused slots with the all-zero tuple and recording the length. Each genuine key has strictly smaller height than the current word. Use the language of the order, the output functions and these witness functions. It is finite for each choice of parameters. We may use individual coordinates as functions.

Suppose we have $2n+1$ points $a_0<\cdots<a_{2n}$ with the following property. Any two increasing sublists of equal length have the same type for all tests between terms in this language, allowing finite lists of additional parameters below the smaller of their first points. In particular equality and order of terms agree. Call this the indiscernibility assumption in the next three paragraphs.

**Make the initial faces.** Start with the single face $\{a_0,\ldots,a_n\}$. For each word on any retained face include a separate face for the letters of each of its selected witness keys, for every calculation on the finite list. Repeat this instruction on added faces. A child face has strictly smaller maximum than its parent. Each node has only finitely many children. Thus the tree is finite by König's lemma. Include all subfaces. All vertices are values of terms on $a_0,\ldots,a_n$. The construction adds separate faces, never a requirement that two unrelated faces be joined.

**Make the shifts.** Let $H_m$ be all term values on the first $m$ points, with no additional parameters. For $i<n$ the substitution skipping point $i$ gives a well-defined strictly increasing map
$$
 \sigma_i:H_{2n}\longrightarrow H_{2n+1},\qquad
 a_j\mapsto a_{j+\mathbf1_{j\ge i}}\quad (j<2n).
$$
This uses equality and order indiscernibility. It commutes with the named functions and takes $H_m$ into $H_{m+1}$ for $m\le2n$. If $z<a_i$ is a term value in its domain, use $z$ and the unchanged earlier points as low parameters on the suffix of the list. The equation giving that term value remains true, so $\sigma_i(z)=z$.

**Close the finite family of faces** under images by these shifts whenever the entire face lies below $a_n$. Include subfaces throughout. Here is the domain check. A vertex in $[a_j,a_{j+1})$, $j<n$, is fixed by shifts with $i>j$. Under any other shift it goes to at least $a_{j+1}$. Vertices below $a_0$ are fixed. A vertex thus has at most $n$ strict moves, with at most $n-1$ before an application that starts below $a_n$. After $l$ strict moves it belongs to $H_{n+1+l}$, since a stationary step leaves the very same value available. These statements follow together by induction on image formation. Every required application is within $H_{2n}$. Finitely many vertices and faces result, since there are finitely many choices for each strict step.

Each word on the resulting faces still has witnesses on the retained faces for every calculation. For an image word take the image of the original witness keys. Their letters are lower than the word maximum, so they move under the same shift. The selected keys are transported because their coordinate functions and lengths are named. Taking subfaces cannot remove the separately retained witnesses.

Let $X$ be the ordered set of retained vertices and $D$ the words supported on retained faces. In particular every singleton is present. Recompute over $D$. For stable outputs use induction on height, and for the first $b$ powers use induction on time. Each candidate in the restricted calculation occurs in the ambient one, by the induction hypothesis and invariance under relabeling. A minimizing candidate was retained. Thus the answer is exactly the ambient answer. This argument also proves that all required output values really occur among the retained letters, since every minimizing answer is in its input word or in its retained lower graph. Restrict $\sigma_i$ to the retained vertices below $a_n$. It takes values in $X$ by closure of singleton faces, and commutes with the output functions. This proves (R).

If necessary append new vertices above the retained order with just their singleton faces until $N\ge q$. They cannot affect old answers or create new replay obligations on the source prefix. Renumber in increasing order. By §3 this works simultaneously for all eligible operators on the actual finite alphabet $[N]$. The same argument allows every larger $N$. The construction even gives $s_i s_j=s_{j+1}s_i$ for $0\le i\le j<n-1$ whenever both composites are defined. For this claim the input is below $a_{n-1}$, since $s_j$ sends $a_{n-1}$ to $a_n$. It has undergone at most $n-2$ strict moves from an initial vertex and belongs to $H_{2n-1}$. On the first $2n-1$ generators both substitutions omit the same two slots, $i$ and $j+1$. The equality follows for all their term values. The finite statement does not require these extra identities.

## 5. Two ways to supply the points

### 5.1 Stabilized outputs from large cardinals

Take $m=2n+1$ and let $\kappa$ be $m$-ineffable. On $Y=\kappa$ form the finite list of stabilized calculations and selected witnesses of §4. We spell out the small amount of indiscernibility used here.

Code all term tests, with their finite tuples of ordinal parameters and the number of free point variables, by ordinals below $\kappa$. A club of ordinals $\gamma$ is closed under the coding in the sense that all codes with parameters below $\gamma$ are below $\gamma$. Use regularity and uncountability. On an increasing $m$-tuple $s$ record as a subset of $\min s$ the codes below $\min s$ true of the corresponding initial subtuple of $s$. By $m$-ineffability there is a stationary set on which these subsets agree below the smaller minimum for every two tuples. Intersect it with the club. Padding lists to the right gives precisely the required agreement with low parameters. Apply §4.

An $(m+1)$-subtle cardinal supplies an $m$-ineffable below it, by the hierarchy results quoted in Friedman's Theorems 2.1–2.3. In particular the upper bound is uniform in $n$. Alternatively, from a measurable $\kappa$ use a normal measure. For each bit of the code, homogenize its truth value on increasing $m$-tuples on a measure-one set, and diagonally intersect these sets over the bits. Homogeneity for a single bit follows by induction on arity, homogenizing the last coordinate by the ultrafilter and using normal diagonal intersection to make the preceding choices simultaneous. The diagonal intersection gives agreement for bits below the minimum. This proves the desired implication from a supercompact with considerable room to spare.

### 5.2 Any prescribed finite number of powers in ZFC

Take $\lambda=\omega^\omega$ and $Y=\lambda\cdot\omega$. On the full word domain, every fixed finite iterate is first-order definable in the pure order of $Y$, uniformly by a syntactic recursion on the iterate. The initial maximum is definable. For (1), the finitely many possible order types of up to $n-1$ witness keys, their current values and the present word give a finite disjunction of order tests, using the already defined iterate for the current values. Taking the least possible answer and the canonical witnessing list is first-order definable. Thus all the functions in §4 for times through $b$ are definable without parameters in this pure order. This is a construction for all $n,b$ in ZFC. In particular, a witness key here is specified by a first-order formula of the pure order. We have no need to choose a well-order of subsets or additional Skolem functions outside that language.

Use $a_j=\lambda\cdot(j+1)$ for $0\le j\le 2n$. These points have the required property even for arbitrary first-order formulas in the order language. To see this, any two nonzero ordinal multiples of $\omega^d$ are equivalent for $d$ rounds of the finite order game. Here a multiple means $\omega^d\cdot\xi$ for $\xi>0$. An induction proves the claim. The zero-round assertion is immediate. At the first move for $d+1$ the right tail after the chosen point is a nonzero multiple of $\omega^d$. Write the length on the left as $\omega^d\eta+\rho$ with $\rho<\omega^d$. In the other order match this length by $\rho$ if $\eta=0$ and $\omega^d+\rho$ otherwise. This is available in the first $\omega^{d+1}$ block. The left intervals agree for $d$ rounds by induction and concatenation with the identical remainder. The right intervals agree by induction as well. Combining interval strategies proves the step. In particular, any two nonzero multiples of $\lambda$ agree on every first-order sentence.

Between selected points the open intervals are such multiples. The final tails are too. When finitely many common low parameters are named, the parts up to the last low parameter are identical, and the gaps from there to the first selected points are again nonzero multiples of $\lambda$. Combining the strategies on all intervals proves agreement with parameters. Apply §4 to obtain $\mathsf R_{\rm fin}$.

The argument depends on prescribing the number of steps before selecting the finite set. Setting $b=N$ afterwards would reverse the quantifier order. In the stabilized proof the required ambient function is defined by transfinite recursion on the word height, and the pure order argument no longer supplies indiscernibles for it.

## 6. Lower bound via Friedman's finite functions

The reduction uses no extra operation in (R). It does explain why its lattice of operators is expressive. It contains operators which can implement the recursive minima in Lemma 5.3 of Harvey Friedman, [*Finite functions and the necessary use of large cardinals*](https://arxiv.org/pdf/math/9811187), Annals of Mathematics 148 (1998), pp. 839–840.

### 6.1 What has to be recovered

Take positive $r,p$ and a bounded existential rule of that lemma. On a finite coordinate-reselection-closed domain $A\subseteq\mathbb N^r$, it defines the unique $u:A\to\operatorname{fld}(A)$ satisfying
$$
 u(z)=\min\big(\{h(z)\}\cup
 \{j\in\operatorname{fld}(A):\exists y^1,\ldots,y^t\in A,\ 
    h(y^i)<h(z)\text{ for all }i,\ 
    B(z,j,\bar y,u(\bar y))\}\big).                                   \tag{2}
$$
Here $\operatorname{fld}(A)$ is the set of letters of the keys. The test $B$ depends only on the order and equality pattern of its arguments, and $u(\bar y)$ lists all $t$ answers. Witnesses can repeat. The conclusion needed is some such $A$ and $p$ letters $E$ with $E^r\subseteq A$, such that on each order type in $E^r$ either no answer is below the smallest input coordinate, or all are below that coordinate and identical. This is regressive regularity.

### 6.2 Realizing the recursion as an idempotent power

Choose $n\ge\max(r,p,t+2,2)$ and use a witness to $\mathsf R$. Pad an $r$-word $z$ to an $n$-word $Pz$ by repeating its last letter. Padding is injective, preserves height and commutes with every relabeling. Take
$$
                        A=\{z:Pz\in D\}.
$$
This is closed as required, has field $X$ because all diagonal words belong to $D$, and contains all $r$-words on the anchors.

Define a single operator $F$ on the **whole** finite algebra of partial maps. On an input $f$ keep its domain. On keys outside the image of $P$ use the maximum letter. At $Pz$ use the least of $h(z)$ and all $j<h(z)$ satisfying the following.

* The constant word $j^n$ is present in $\operatorname{dom}f$.
* Some padded words $Py^1,\ldots,Py^t$ of smaller height are present there, and the order test $B(z,j,\bar y,(f(Py^i))_{i=1}^t)$ holds.

This operator commutes with increasing partial relabelings. The diagonal key makes $j$ an actual letter used by the input, so a relabeling cannot create a candidate in a gap. All tested keys are strictly lower than the current one. Extending the input graph preserves all previous candidates, since it leaves the values on retained keys unchanged. Thus the order law holds. A nondefault answer is retained by the current key, the diagonal key and the $t$ witness keys. A default needs only the current key. This proves width at most $t+2\le n$.

By induction on height, $L_F(Pz)=u(z)$ in (2). The diagonal guard makes exactly the intended letters available. In particular this realizes the lemma even though the finite assertion names no rule $B$ and does not use an externally supplied recursion.

### 6.3 How replays force regularity

Write $s_n$ for the identity on the same prefix. On the $n$ source anchors, $s_i$ omits slot $i$ from the $n+1$ target anchors, for $0\le i\le n$. Fix an order type of $r$-tuples using $d\le r\le n$ distinct slots. Any two choices of $d$ slots out of $n+1$ are connected by sliding one occupied slot into an adjacent empty slot. For instance, successively slide the slots to the leftmost possible positions.

For a slide across $i,i+1$, the two tuples are the images of the same tuple $z$ on the source anchors under $s_i$ and $s_{i+1}$. The tuple $z$ uses $a_i$. By (R) and padding, the two answers are $s_i(u(z))$ and $s_{i+1}(u(z))$. They are regressive exactly when $u(z)<\min z$, by strict increase. If so, $u(z)<a_i$, so both shifts fix it. Consequently regressive status and the regressive value persist across the slide. This proves regressive regularity on all $n+1$ anchors and hence on any $p$ of them.

This recovers Friedman's Lemma 5.3 for every parameter choice. For the subsequent consistency argument I rely on Part 5 of that paper **after** Lemma 5.3. Lemma 5.4 is elementary, Lemma 5.5 uses 5.3 for its recursive construction, and the subsequent argument produces Lemmas 5.84 and 5.90, giving the consistency conclusion of Theorem 5.91. I do not infer Proposition A from 5.3 or invoke the converse of any of Friedman's theorems. The reduction and its use of that published argument should be independently checked.

This yields the proposed implication $\mathsf{ZFC}\vdash\mathsf R\to\operatorname{Con}(T_{\rm sub})$. If $T_{\rm sub}$ is consistent, Gödel's second incompleteness theorem rules out even a $T_{\rm sub}$ proof of $\mathsf R$. The single universal assertion $\forall j\ S_j$ in the upper bound is stronger than the list of separate axioms for standard indices in the lower bound.

## 7. Small examples and controls

The following examples have binary keys. They use the maximum of the current key when no other answer is specified. All maps preserve their input domains.

### One replay that fails on the second step

Define $F$ on diagonal keys $(v,v)$ by returning the least of $v$ and all $j<v$ with $(j,j)$ present. On $(u,v)$ with $u<v$ return the least of $v$ and all $j$ with
$$
                  u<j<v,\qquad (j,j)\text{ present},\qquad f(j,j)<j.
$$
This has width two. Take the full domain on $0,1,2$, starting at the maximum-letter map. The shift $0\mapsto0,\ 1\mapsto2$ on the first two letters preserves the entire first output on its source square. All diagonals now read zero, and every off-diagonal reads its maximum. At the second step the entry at $(0,2)$ drops to one, since the intermediate diagonal has changed. But the entry at $(0,1)$ remains one, whose transported value is two. Thus the old replay fails after one more application. This illustrates the failure for one shift.

### Composition can lose the order law

Keep the diagonal rule. On $(u,v)$ with $u<v$ give the answer $u$ if $(u,u)$ is present and $f(u,u)=u$, otherwise $v$. This again has width two. Start at the maximum-letter map on $\{(1,1),(1,2)\}$ and extend it by $(0,0)\mapsto0$. At $(1,2)$ the second iterate increases from one on the smaller graph to two on the larger one. The earlier new key lowers the answer at $(1,1)$, removing a reason for the low answer at the next step.

### Full domains make the statement false

For a rising pair $(u,v)$ take the least of $v$ and the letters $j$ strictly between them whose diagonal key is present. Ignore the input values entirely. On the full square this returns $u+1$. A shift fixing the strict prefix of a positive $a_i$ and moving $a_i$ cannot replay $(a_i-1,a_i)$. The old output would move, whereas its new value is still $a_i$. This rules out the full square already at $n=2$. For higher arities use the padded version. The possibility of erasing keys is essential.

### Why bound the width?

If one requires simultaneous replay for **all** widths on a given alphabet, a single counting obstruction works. For each $c\ge1$ let an operator on a diagonal key $v^n$ return the smallest earlier diagonal letter if at least $c$ earlier diagonals are present, and $v$ otherwise. Other keys use their maximum. These qualify apart from the uniform width bound. Given a proposed shift with positive first moved point $a_i$, use $c=a_i+1$. The output at $a_i^n$ is $a_i$, whereas the output at $a_{i+1}^n$ is zero. This contradicts replay. The bound prevents an operator from singling out an arbitrary finite rank on the current alphabet.

### One-key restrictions

Width one forces $F(f)(x)$ to depend only on $x$. Delay removes the value of the one retained entry, and relabeling makes the answer a coordinate chosen by the order type of $x$. On the full domain every increasing shift therefore works, with $N=n+1$ sufficient if width is fixed at one for all arities. The earliest interesting case is width two.

### A sharp first-step threshold

For binary words, width at most two and three anchors as in (R), the least alphabet size for simultaneous replay of the first power on the maximum-letter input is **12**. Simultaneous replay through two powers, or just of the stabilized outputs, needs **at least 16**.

Write $a<b<c$ for the anchors. Regard a pair of distinct letters as an undirected edge when both orientations belong to $D$. For any $u<v$ forming an edge, replay of all first powers preserves each of the following facts under a required shift.

1. Some $j<u$ forms an edge with $u$.
2. Some $u<j<v$ forms an edge with $u$.
3. Some two letters strictly between $u$ and $v$ form an edge.

Indeed an operator at $(u,v)$ can output $u$ when the indicated edge is witnessed by one lower key, and $v$ otherwise, returning the key maximum on other types. These are width-two operators independent of the starting values, so they are idempotent. The statement about edges uses the increasing orientation as witness.

* The shift taking $(a,b)$ to $(b,c)$ and fact 1 give a neighbor $d<a$ of $a$, since $a$ neighbors $b$.
* The shift taking $(a,b)$ to $(a,c)$ and fact 2 give a neighbor $a<e<b$ of $a$. Transporting $(a,e)$ by the first shift gives an edge strictly inside $(a,c)$. Fact 3 then puts an edge strictly inside $(a,b)$. Thus $b-a\ge3$.
* The edge $(a,e)$ is inside $(d,b)$. The first shift fixes $d$ and takes $a$ to $b$, so fact 3 applied to $(d,a)$ gives an edge inside $(d,a)$. Hence $a\ge3$.
* By strict increase $c-b\ge b-a$. The shift sending $b$ to $c$ must also send the last letter of $[0,c)$ into $[N]$, so $N\ge c+(c-b)$. This proves $N\ge12$.

Here is a witness at 12. Take anchors $3,6,9$. On the prefix $[0,9)$ the two shifts add three starting at 3 and 6 respectively, fixing the earlier letters. Use all edges within each consecutive block of three letters, all edges from 0, the three edges between the anchors and all diagonal keys.

For an exact finite check of universality, at each key $x$ group the strictly lower keys $y$ by the joint order type of $(x,y)$. Record the types present and, for each, the minimum of each of the four coordinates over that type. At the maximum-letter input, a two-key restriction produces a coordinate of $(x,y)$ determined solely by this order type, by relabeling. The one-key restriction likewise gives a coordinate of $x$. By width and the order law the full answer is the minimum of these answers. Hence it suffices to transport those lists of minima and the sets of types. The companion code checks all 82 required comparisons on the 60-key domain. This is a finite verification for **every** width-two operator on this input.

For the next lower bound use one more operator. On $(u,v)$ with $u<v$ output $u$ if fact 3 holds and $v$ otherwise. On $(v,u)$ with $u<v$ output $u$ if there is a key $(u,t)$ with $u<t<v$ and $f(u,t)<t$, and $v$ otherwise. Return the diagonal letter on diagonals. Each decision uses at most one lower key besides the current key. It stabilizes in two steps, and its falling-key output detects the property
$$
      \exists t\in(u,v)\quad (u,t)\text{ is an edge and there is an edge inside }(u,t).
$$
At $(c,a)$ the property holds using $t=b$, by the earlier lower bound. Replay at $(b,a)$ now forces $b-a\ge4$. At $(b,d)$ it holds using $t=a$, so replay at $(a,d)$ forces $a\ge4$. The same spacing calculation gives $N\ge16$. This is a lower bound only. It makes no claim that 16 suffices.

The companion [check-replay-stabilization.py](check-replay-stabilization.py) also checks domain preservation, delay, relabeling, the order law, width and stabilization for all 55,296 binary partial input maps on three letters for the three explicit operators in these examples. The small calculations do not check the set-theoretic arguments.

## 8. Assessment

This differs from the marked-fragment approach in three checkable respects.

* Every table and every composition is fully determined at each $n,N$. Arbitrary iteration on every input is already available.
* Every replay equation is tested on **all** words of the chosen domain below the cut, including all their actual stabilized answers. There is no growing list of marked terms, and no requirement of extendibility of a boundary.
* The same algebra and the same type of replay admit a ZFC proof for every prescribed number of iterations. The problem is synchronization with stabilization on the eventually selected alphabet.

There is still a serious limitation. The width and order conditions allow operators that calculate recursive minima, as the lower proof explicitly shows. In that sense this is a transformation-algebra version of Friedman's phenomenon. It does not isolate a distinctive strength of supercompactness. It also has a richer family of generators than a singly generated Laver table. In fact (1) gives a converse description. For fixed $n$ an operator can be computed by taking the least of a bounded list of types of local offers, each selecting a letter from its observed graph. In particular the move to transformations is a reformulation of that computational mechanism. The independent feature of the formulation is the comparison between finite powers and the idempotent in the very same monoid.

A useful next test is to fix width two or a small constant for every word length, while retaining simultaneous replay. The lower reduction here uses unbounded width. Encoding many witnesses by a single larger word runs into the precise obstruction that the original witnesses may lie on separate faces. Simply concatenating them need not give an allowed key.

### Sources

* Harvey M. Friedman, [Finite functions and the necessary use of large cardinals](https://annals.math.princeton.edu/articles/13028), *Annals of Mathematics* 148 (1998), 803–893. [Full paper](https://arxiv.org/pdf/math/9811187). The hierarchy facts are in §2, the recursion principle in Lemma 5.3 and the reversal in Part 5 ending in Theorem 5.91.
* For background on the order game see [Ehrenfeucht–Fraïssé games on ordinals](https://doi.org/10.1016/j.apal.2018.03.001), *Annals of Pure and Applied Logic* 169 (2018), 616–636. Section 5.2 above includes the needed elementary equivalence argument.
