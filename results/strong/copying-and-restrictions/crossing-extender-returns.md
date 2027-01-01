> **Provenance.** Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/crossing-extender-returns.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped, 1 private link replaced by a link to the public copy of the note. Naming: the letter F in this note is the two-board principle of moving-extender-observations.md, not Full-Domain Triples. Not peer reviewed.

# Two returns to the same position

Strong cardinals · Research note · 26 December 2026 · Proof draft for review

[Previous two-board problem](moving-extender-observations.md) · [Project questions](../../program/questions-by-cardinal/README.md#strong)

**What I found.** One return can hit exactly the first disagreement of a second return. A search on the first source can then predict where the second return sends that disagreement. The two maps can keep sharing positions through an entire descending sequence of searches. This works simultaneously for any finite partial order of return images.

**What it costs.** One strong cardinal proves the full principle $F_{\times}$ by using incomparable restrictions of a single embedding (§4). Two weaker constructions show how to imitate it. Section 5 gives the mechanism using measurable cardinals. Section 6 replaces all of them by finite iterations of the ineffability operator. In particular a measurable cardinal proves even the consistency of $\mathsf{ZFC}+F_{\times}$. This puts a ceiling on the entire family, including arbitrary finite partial orders. The lower bound from the earlier problem still applies (§7).

## 1. The interaction in three equations

Take a common target $X$ and two sources $Y_0,Y_1$. Let $g_i:Y_i\to X$ fix everything strictly before the first position $d_i$ where the two bits disagree, with $Y_i(d_i)=1$ and $X(d_i)=0$. Write $R_i=g_i(d_i)$. Require $R_i$ to be the first one of $X$ at or after $d_i$, beyond every position of $Y_i$. Arrange $d_0<R_0<d_1<R_1$.

For suitable $x,z$ on the first source require
$$
g_0(x)=d_1,\qquad
g_0(z)=g_1(g_0(x))=R_1,\qquad
z=\min\{v\ge x:Y_0(v)=1\}.
$$
At the actual output of the first map the two boards disagree. We have $X(g_0(x))=0$ and $Y_1(g_0(x))=1$. The second map moves this very position. The last equation follows from the others by bit preservation, strict increase and the first-one requirement.

There is a test that sees the difference without naming either return. On the two-entry row $(x,z)$, look for a marked point strictly between the entries. If there is none, the reply is $z$. The corresponding row $(d_1,R_1)$ in $X$ must return $R_1$. Even an unlisted extra marked point in this interval spoils the answer since every singleton is available.

**Why nested restrictions could never do this.** If $g_0=g_1 h$ then the range of $g_0$ misses the entire interval $[d_1,R_1)$. Every value of $g_1$ is either fixed below $d_1$ or is at least $R_1$. The hit $g_0(x)=d_1$ therefore requires departing from the chain of nested seed sets.

## 2. The finite statement

The following version, $F_{\times}$, includes the two-return case, which is obtained by taking $m=1$. It uses ordinary finite ordered sets, binary strings, and partial increasing maps. Positions have labels in one common order. In particular, applying a second return to the output of the first uses the *same label*.

### Boards, searches and copies

A board consists of positions, one bit per position, and a family of allowed subsets called faces. All singletons are faces and subsets of faces are faces. An $r$-row is a tuple from one face, repetitions allowed. Its height is its largest entry.

For $1\le r,t\le n$ take any set $P$ of patterns, where a pattern is the relative order with ties and the bits of a list of $r+t(r+1)$ positions. Compute replies by increasing height. At a row $a$, each list of $t$ strictly lower rows $b_1,\ldots,b_t$ offers $(b_1)_1$ if the pattern of
$$
(a,b_1,\ldots,b_t,f(b_1),\ldots,f(b_t))
$$
belongs to $P$. The reply $f(a)$ is the least offer or, if there are none, the height of $a$. We use every such search, each with its own replies.

A copy is a strictly increasing map on an initial part, possibly the whole board, preserving bits, faces, and every reply on rows in its domain. Thus $u(f(a))=f(u(a))$. Preservation of faces is forward. There is no requirement that the inverse on the range preserve every face of the target.

### One shared calculation

When $Z$ is a nonempty finite set of common positions on two boards, perform the following calculation. Start with $A=Z$. At each step put $h=\max A$. Take every search on every row from $A$ separately on each board. Keep all the replies strictly below $h$, delete $h$ from $A$, and adjoin those retained replies to what remains. Stop at the empty set. Each set used must be a face on both boards. A calculation that requests a missing position or face fails.

The **record** $S$ is the union of all the sets used. We require it to be a face on both boards. The maximum decreases even if a step adds many new positions. This calculation has no prescribed round limit. Both boards can supply new inputs to the next round.

### The requirements

Give $n\ge2$, $m\ge1$, and a partial order on $0,\ldots,m$ with $0$ isolated and with $i\prec j$ implying $i<j$. Write $i\parallel j$ for incomparability. Find a board $X$, boards $Y_0,\ldots,Y_m$ and the following data.

1. **Returns.** For each $i$ the boards $X,Y_i$ agree strictly below $d_i$, including positions, faces and bits. At $d_i$ the bits are zero and one respectively. A copy $g_i:Y_i\to X$ fixes the common prefix and has $R_i=g_i(d_i)>\max Y_i$. Let $Z_i$ consist of the first $n+1$ ones of $Y_i$ starting at $d_i$. Require $g_i[Z_i]$ to be the first $n+1$ ones of $X$ at or after $d_i$, and $\max g_i[Z_i]<d_{i+1}$ for $i<m$.
2. **Read and return.** Use the shared calculation on $X,Y_i$ starting at $Z_i$. Call its record $S_i$ and require $T_i=S_i\cup g_i[S_i]$ to be a face of $X$.
3. **Pairs.** For $i\prec j$ require a copy $k_{ij}:Y_i\to Y_j$ with $g_i=g_j k_{ij}$. For $i<j$ with $i\parallel j$, require $T_j$ to be the image of a single face under $g_i$.
4. **Generation by copying.** Use the shifts of the earlier problem with $Y_0$ as the receiving board. There are $p_0<\cdots<p_n<d_0$, with $\{p_0,\ldots,p_{n-1}\}$ a face of $X$. Copies $s_i:X_{<p_n}\to Y_0$ have first moved position $p_i$ and $s_i(p_i)=p_{i+1}$ for $0\le i<n$. Require
$$
s_i s_j(a)=s_{j+1}s_i(a)\quad(0\le i\le j<n-1)
$$
whenever both sides are defined. For some $p_0<q<p_1$ require $s_0^n(q)=d_0$. In addition, $\bigcup_{j=1}^m T_j$ must be the image of a single face below $p_1$ under $g_0 s_0^n$. In particular the later disagreements and their answers are generated together from earlier positions. All compositions use the common labels, and an equation specifying an output requires every intermediate step to be defined.

**$F_{\times}$** asserts existence for every input. The sizes of faces are unrestricted. All checks, including the shared calculation, are primitive recursive on finite codes, so this is $\Pi^0_2$.

**The partial order can be recovered from the images alone.** For $i<j$, strict inclusion $\operatorname{rng}(g_i)\subsetneq\operatorname{rng}(g_j)$ holds exactly when $i\prec j$. For incomparable indices the position $d_j$ belongs to the first image and is omitted by the second. In the reverse direction $d_i$ is fixed by $g_j$ and omitted by $g_i$ in both cases.

### A difference between two finite questions

Write $F_{\rm hit}$ for the version in which $g_i[Z_i]$ need only be a list of ones, with the same order and separation requirements. The list $Z_i$ still consists of the first $n+1$ source ones from $d_i$. The condition removed is that no target one can have been skipped after $d_i$ through the last returned mark. We will separate the *upper constructions* for these questions. A proof that one question is strictly stronger than the other is open here.

## 3. Passing from actual orders to finite boards

We use the following extraction in §§4–5. Section 6 explains the adjustments needed for a bounded number of substitutions. Start with well-ordered boards and all finite subsets allowed. Assume the required maps preserve every full search. Agreement on a common initial part gives equality of the searches on that part by induction on row height.

First compute the records in full. These are finite since at each step there are finitely many searches and rows and the maximum strictly decreases. Begin with the finitely many required faces, including records, their images and the required inverse images, the starting face in (4), the distinguished positions and their specified paths. Include $Z_i$ and $g_i[Z_i]$ in particular. For each starting face, each row drawn from it and each search with a nondefault reply, choose one witnessing list of lower rows, adding the individual supports of these rows as new faces. Repeat this for each new face. Bundle all rows on one face before descending. The resulting trees are finitely branching and their nonempty face maxima strictly decrease, so the trees are finite.

Close the faces under subsets, all copies, and identification of common prefixes in both directions. This stage is finite for the following reasons.

* On the $p$-list a shift $s_i$ fixes $p_k$ for $k<i$ and sends $p_k$ to $p_{k+1}$ for $i\le k<n$. For the off-diagonal entries apply the copying law to $s_i s_{k-1}(p_{k-1})$ and induct. Each strict step therefore passes at least one boundary of this finite list.
* A strict $g_i$ step goes from $[d_i,R_i)$ to at least $R_i$. So does a strict $k_{ij}$ step. Indeed the latter fixes positions below $d_i$ by injectivity of $g_j$ and has $k_{ij}(d_i)=R_i$, since $R_i<d_j$. The intervals $[d_i,R_i)$ are disjoint and come after the shift domains. No map moves any retained position backwards in these constructions.

Thus any one position has only finitely many images. All faces after closure are subsets of one finite set.

Every nondefault reply on an image face still has witnesses. Transport the selected list on the parent face along with its row. If it is only a subface that lies in the domain, use the witnesses already chosen for its rows on the parent face. The lower entries belong to the domain because the domain is initial. Copies preserve the patterns, including the lower replies. The same holds for identification in a common prefix. Finally induct on the row maximum in the restricted boards. An offer better than the original full answer would be a legal full offer by induction. Every original nondefault answer has its retained witnesses. This proves exactness.

All recorded calculations now repeat verbatim, since their inputs, answers and positions are retained. The prescribed first marks remain first because no marked positions have been added and all prescribed ones were kept. In particular this handles a round whose input came from a comparison on the other board. We need no assumption that an arbitrary deletion of rows preserves a recursive search.

## 4. The extender construction

### Preparing the large target

Let $\kappa$ be strong. For $0\le i\le m$ choose the successive beth fixed points $\theta_i$ of cofinality $\kappa^+$ above $\kappa^+$, each above the preceding $n+1$ successor cardinals. Use one set-coded strongness embedding $J:V\to N$ with $C=J(\kappa)$ and the rank in $N$ well above the last of these successors. Set
$$
B=\{\alpha<\kappa:\alpha\text{ is a cardinal}\}.
$$
The large target board is $J(B)$ on $C$. Its one-bits are the cardinals of $N$ below $C$.

We will use hulls $H_i$ in $N$ consisting of values $J(f)(a)$ with parameters $a$ finite tuples from $V_{\theta_i}$ together with finitely many additional ordinal seeds below $C$. Allow functions on the corresponding finite powers of $V_\kappa$. Such a hull is elementary by the witness-choice argument for extender hulls. One can choose witnesses pointwise for the functions and finite supports in any given existential instance. Let $M_i$ be its transitive collapse, $j_i:V\to M_i$ the induced embedding and $K_i:M_i\to N$ the uncollapse. Write $c_i=j_i(\kappa)$. Then $K_i j_i=J$ and the image of $K_i$ on ordinals below $c_i$ is exactly $H_i\cap C$.

Here are facts that continue to hold with the extra seeds.

* The collapse fixes $V_{\theta_i}$, and $\kappa$ and the finite input parameters appear there. The defining recursion with parameter $\kappa$ places $\theta_i$ itself in $H_i$. All smaller ordinals are present, so it is fixed too. Its successor cardinals computed by $N$ belong to the hull, by the same definability.
* The number of ordinals of $H_i$ below $C$ is at most $\theta_i$. Count the finite supports and the functions on finite powers of $V_\kappa$ into $\kappa$, modifying irrelevant values if necessary. This uses $|V_{\theta_i}|=\theta_i$ and $2^\kappa\le\theta_i$. Thus $c_i<\theta_i^+$. The collapse computes $c_i$ inaccessible and $\theta_i<c_i$.
* Put $D_i=(\theta_i^+)^{M_i}$. Then $\operatorname{crit}(K_i)=D_i$, $K_i(D_i)=\theta_i^+$, and $\theta_i<D_i<c_i$. Indeed $K_i$ fixes $\theta_i$ and everything below it, moves this successor, and its critical point must be a cardinal in the source.

Use $j_i(B)$ on $c_i$ as the $i$th source. Its first disagreement with the target is exactly $D_i$. At $D_i$ the source says one and the target zero. The next $n$ source cardinals are also below $c_i$, and $K_i$ carries the $n+1$ marks precisely to $\theta_i^+,\ldots,\theta_i^{+(n+1)}$. All earlier parts of the two strings coincide below $D_i$ by the factor equation. All search equations hold by elementarity and absoluteness. Specifically, the full searches are recursions over ordinal intervals using finite tuples, the order and the given bit set. Their answers agree between transitive models with the inputs, by induction on height.

### Choosing the seeds backwards

Construct $H_m,H_{m-1},\ldots,H_0$ in that order. After constructing $H_j$ calculate its full $S_j,T_j$ as in §2, for the moment using $D_j,K_j$ in place of $d_j,g_j$. These are finite sets of ordinals and $\max T_j=\theta_j^{+(n+1)}$. When constructing $H_i$ include as extra seeds precisely
$$
\bigcup\{T_j:i<j\le m,\ i\parallel j\}.
$$

If $i<j$ are incomparable, this puts every required point of $T_j$ in $H_i\cap C$, yielding simultaneous preimages under $K_i$. In particular $D_j$ itself, an ordinal missing from $H_j$, belongs to $H_i$.

For $i\prec j$, every generator of $H_i$ belongs to $H_j$. Low seeds do by rank. An extra record $T_t$ with $t<j$ is below $\theta_j$. For $t>j$, $i\parallel t$ forces $j\parallel t$ by transitivity, so the record is also seeded into $H_j$. The case $t=j$ does not occur. Hence $H_i\subseteq H_j$, and $K_j^{-1}K_i$ on the source gives the desired factor. This explains why transitivity of the requested partial order is exactly the compatibility needed by the backward construction.

### Making one set of shifts generate the data

Finally apply $j_0^n$ to this configuration. This means $n$ successive applications to the sets giving the strings, their domains and the restricted maps. The finite records go to their pointwise images. The finite-input full searches in the new target are again absolute. In the new notation
$$
X=j_0^n(J(B)),\quad Y_i=j_0^n(j_i(B)),\quad
g_i=j_0^n(K_i\restriction c_i),\quad d_i=j_0^n(D_i).
$$
We do not assume $j_0$ fixes the large target height, or any of the later cuts.

Put $p_i=j_0^i(\kappa)$ and $q=D_0$. The shifts are the ordinal actions on $p_n$ of the successive copies of the extender for $j_0$. Here the extender data may be indexed by finite tuples of the chosen seeds, including the extra seeds. Only the resulting ordinal actions are used. If $s_i$ is copy number $i$, it satisfies $s_i(j_0^i(v))=j_0^i(j_0(v))$. In particular it carries $j_0^n(B)=X\restriction p_n$ to $j_0^{n+1}(B)=Y_0$. It fixes all ordinals below $p_i$ and moves $p_i$ to $p_{i+1}$. A copy $s_i$ takes the defining extender and iterated target of $s_j$, $i\le j$, to those of $s_{j+1}$. Applying elementarity to evaluation gives $s_i s_j=s_{j+1}s_i$ on their common domain. This calculation uses the indicated objects inside the successive iterated models, as in §3 of the previous note. Only set-coded derived extenders and set restrictions of the maps are needed.

We have $s_0^n(q)=d_0$. Before this last iteration every $T_j$ for $j\ge1$ consisted of points $K_0(v)$ for $v<c_0=p_1$ because $0$ was isolated. Afterwards those points are $g_0(s_0^n(v))$. This proves the generation requirement on one face. The extraction of §3 now proves $F_{\times}$.

## 5. How much of this can two measures imitate?

Here is a useful way to organize both alternative constructions. We prove
$$
\begin{aligned}
\text{two distinct normal measures on one cardinal}&\Longrightarrow F_{\rm hit},\\
\text{a measurable limit of measurable cardinals}&\Longrightarrow F_{\times}.
\end{aligned}
$$
The first implication allows all the shared search rounds and all the prescribed partial orders. The second supplies the exact first marks as well. Section 6 gives the stronger conclusion even from one measurable. The point here is to see which part of the original construction must change.

### The common construction with normal measures

Take a sufficiently large regular $\chi$. Work in $H_\chi$ with a well-order, the parameters used below and Skolem functions. Use a countable language. All the measures, the ambient colored ordinal $\lambda$, and the full reply functions on it are present. Only finitely many searches are in use for the given $n$.

Here is the elementary observation used at every step. Given a countable Skolem hull $A$ containing a normal measure $U$ on $\rho$, choose $u<\rho$ in **every** member of $U$ belonging to $A$. Countable completeness permits this. Then
$$
A\cap\rho\ <\ u,\qquad
\operatorname{Hull}(A,u)\cap u=A\cap\rho. \tag{1}
$$
The first notation means every member is smaller. This follows from the measure-one tails. For the second, write a term value below $u$ as $f(u)$ with $f\in A$. The set of arguments where $f$ is ordinal-valued and regressive belongs to $U$, since otherwise the complementary set in $A$ would contain $u$. Normality makes $f$ constant on a measure-one set. The constant and the set are in $A$ by elementarity, so the value is old. Term functions restricted to these small domains and the measured truth sets exist in $H_\chi$, also when the expansion uses a well-order predicate. Take $\chi$ large and regular throughout.

In particular subsequent choices by (1) at larger cardinals, or later at the same cardinal with larger chosen points, do not add ordinals below the earlier chosen point. The same statement applies after omitting some generators as long as the measure for each retained choice is in its remaining earlier hull. Its type over that smaller hull is still given by its measure.

We use an infinite sequence of blocks. Choose each generator by (1), over the hull of the parameters and all earlier generators. At each place the measure used is a fixed parameter or a fixed function of earlier entries of the *same block*. Such blocks have the same type on increasing sublists when built by the same prescriptions. Here is a verification. A formula about finitely many entries has its truth decided by taking the prescribed measure quantifier for the last entry, since the truth set with the earlier parameters belongs to the earlier hull. Repeat backwards through the list. The result depends only on the list of roles, including the dependence of inner measures on their block anchor. Extra unused entries have no effect. This also works over any parameters in the hull preceding the first block moved. When a measure needs an anchor, include the anchor in the list. This supplies the substitutions of terms used below without a separate assumption of indiscernibility.

### Choosing the blocks for the exact first marks

Let $\lambda$ be measurable and a limit of measurables. Choose a normal measure on $\lambda$ and, in advance, one normal measure on every measurable below $\lambda$. Color an ordinal below $\lambda$ one precisely when it has the form $\nu+k$ where $\nu$ is measurable and $0\le k\le n$.

In block $a$ choose $p_a$ with the outer measure. Let $R_{a,0},\ldots,R_{a,m}$ be the first $m+1$ measurable cardinals strictly above $p_a$. They are definable from $p_a$. In increasing order of $j$, choose $u_{a,j}$ by the normal measure on $R_{a,j}$. Omit the role $u_{a,0}$ for $a<n$. All remaining roles are unchanged.

The new outer anchor is above everything of ordinal size below $\lambda$ in the preceding hull. The inner point $u_{a,j}$ is above $p_a+n$ and, for $j>0$, above $R_{a,j-1}+n$. Thus
$$
[u_{a,j},R_{a,j})\text{ consists of zeros},\qquad
R_{a,j},\ldots,R_{a,j}+n\text{ are ones}.
$$
In particular all $u_{a,j}+k$ for $0\le k\le n$ are zeros. These long gaps give precisely the clause that the original two-color trick misses.

### Omitting generators according to the order

Let $H$ be the hull of all the chosen blocks with the fixed parameters. Write $u_i=u_{n,i}$ and $R_i=R_{n,i}$. Let $H_i$ be generated by omitting exactly the generators
$$
\{u_j:i\preceq j\}
$$
of block $n$, where $\preceq$ is the reflexive partial order. All anchors remain. In particular $H_0$ omits just $u_0$. By (1),
$$
H\cap u_i=H_i\cap R_i. \tag{2}
$$
Indeed before $u_i$ the two sequences are identical. The full sequence adds no new elements below $u_i$ when $u_i$ is chosen, and no later choice changes this. In the shorter sequence every later retained generator is above $R_i$ and adds no elements below $R_i$. This proves (2). Omitting any earlier subset in this argument retains the normal measures needed in the smaller hull because the anchors and choice functions remain.

Use $H\cap\lambda$ for $X$ and initially $H_i\cap\lambda$ for $Y_i$. Give all finite subsets as faces. Full replies on either hull are exactly the restrictions of the ambient replies. In fact a nondefault ambient minimum at a row in the hull has attaining witnesses in the hull by elementarity. Induction on maximum then gives equality of the recomputed replies. The argument is valid because the hulls contain the entire ambient reply functions as parameters.

Relabel the positions of $Y_i$ in increasing order. Below $R_i$ leave them alone. Put the labels $u_i+k$ on $R_i+k$ for $0\le k\le n$. Place the rest in a fresh interval above $u_i+n$ and below $R_i$ in the common order, preserving their order. There is no need to fit them inside an ordinal gap of prescribed size. Insert a new ordered interval in the common order. The assignments for different $i$ use disjoint intervals. Let $g_i$ undo this relabeling and include the result in $X$. Equation (2) gives the common prefix. Now $d_i=u_i$, $Z_i=\{u_i+k:0\le k\le n\}$, and the return sends these to exactly the required first ones.

If $i\prec j$, the set of generators omitted from $H_i$ contains those omitted from $H_j$. Inclusion of the hulls, with the appropriate position labels, therefore gives $k_{ij}$. For $i<j$ incomparable, $H_i$ contains both $u_j$ and $R_j$. We check the stronger statement
$$
T_j\subseteq \operatorname{Hull}(\text{fixed parameters},p_n,u_j)\cap\lambda. \tag{3}
$$
All labels of $Z_j$ are obtained from $u_j$. On the shared calculation every position is at most $u_j+n$. A position below $u_j$ uses its own label in the ambient computation on either board. A position $u_j+k$ uses the label $R_j+k$ when computing on $Y_j$. Translating a reply back is the inverse finite substitution or identity. The ambient functions are named, and $R_j$ is definable from $p_n$. Induction through the rounds gives (3), including the returned labels. No assertion about defining the whole relabeling inside the hull is required. This proves that $g_i$ covers the entire record when $i<j$ are incomparable.

### Why the common shifts generate the records

On terms of $H$, for $i<n$ skip block $i$. Move each role in blocks $a\ge i$ to the same role in block $a+1$, leaving earlier blocks fixed. An early block lacks role zero, so no role maps to $u_{n,0}$. The image lies in $H_0$. The quantifier calculation above makes the maps elementary on the hull and well defined on terms. Everything in $H$ below $p_i$ belongs to the earlier hull by (1), so it is fixed. The maps obey the required copying equations on generators and therefore on terms.

Restrict to inputs below $p_n$ and use the new target labels in $Y_0$. Intermediate results below $p_n$ retain their labels. Take $q=R_{0,0}$ so $p_0<q<p_1$ and the $n$th shift sends it to the label $u_0$. Every point in (3) for $j>0$ is the value of a term using just fixed parameters and roles also present in block zero. Evaluate that term at block zero. Its value is below $p_1$ by (1) for the next outer anchor. Each successive substitution still has value below the following anchor, so the $n$ steps exist. The last relabeling is undone by $g_0$. This proves simultaneous generation of the entire union in §2. The finite extraction now applies.

### What remains possible with the original two measures

For $F_{\rm hit}$ use two distinct normal measures $U_0,U_1$ on one $\lambda$. Choose disjoint sets of limit ordinals large for their respective measures. Mark each ordinal of the second set and its next $n$ successors. Keep every ordinal of the first set and its next $n$ successors unmarked. Distinct limit ordinals have disjoint such finite intervals.

Build the same blocks. Choose $p_a$ by $U_1$. Instead of using the next measurables above it, include $u_{a,j},R_{a,j}$ as successive generators chosen by $U_0,U_1$ respectively, with the same omissions of the zero role $u_{a,0}$ before block $n$. In this construction $R_{a,j}$ is a generator even when $u_{a,j}$ is absent.

Equation (2) follows by applying (1) at $u_i$ in the full sequence and at $R_i$ in the sequence omitting $u_i$. Both use the same earlier hull, and all later choices preserve the relevant initial parts. Include $R_j$ as an extra block parameter in (3) and in the substitution argument. Everything through simultaneous generation goes through. This proves $F_{\rm hit}$.

**Why this proof cannot simply be carried over.** For $j>0$ the ambient marked set is unbounded in $\lambda$. In the full hull there is a least marked ordinal strictly above $u_j$. It belongs to the hull before $R_j$ is chosen and hence is strictly below $R_j$ by (1). The pair $(u_j,R_j)$ lies in the required $X$-face. The search on that pair with one lower row nominating a marked intermediate position forces a retained mark in the open interval. Deleting the mark would break exactness. Thus the old choice of points fails a test with two entries. The next construction gives the stronger principle with a weaker hypothesis by changing how those points are chosen.

## 6. A substantially lower upper bound

The separate measurable cardinals in §5 can be removed. The key is to take the witness trees **before** transporting faces. The descent of a tree may be long, but it is a calculation inside one hull. It uses no additional blocks. Transport between hulls takes only finitely many strict shifts on any one position.

Here is my lowest upper bound. I give details to distinguish the iteration of an ideal operator used here from the usual hierarchy by arity of tuples. The related [full-domain moving-points note](../../supercompact/finite-operations/mp-width.md) inspired the use of bounded lists of indiscernibles. The additional issue here is to omit a generator inside a particular gap without changing the earlier part of the order.

### 6.1 The hypothesis

On a regular uncountable $\rho$, define $D_0^\rho(A)$ to mean that $A\subseteq\rho$ is stationary. Inductively $D_{k+1}^\rho(A)$ means that for every list $a_\xi\subseteq\xi$ on $\rho$ there is $H\subseteq A$ with $D_k^\rho(H)$ and
$$
a_\xi=a_\zeta\cap\xi\qquad (\xi<\zeta\text{ in }H).
$$
Write $D_k(\rho)$ for $D_k^\rho(\rho)$. These are finite iterations of the ineffability operator starting at the nonstationary ideal. See [Holy, *Ramsey-like operators*, Definition 1.1](https://www.dmg.tuwien.ac.at/holy/operators.pdf). This is a uniform definition in ZFC by finite recursion on families of subsets of $\rho$. We do not identify $D_k$ with $k$-ineffability, which uses a list indexed by $k$-tuples.

For the input $n,m$ set
$$
L=(2n+1)(m+2)+2,\qquad b=2L+2n+5.
$$
**Claim.** Existence of a regular uncountable $\lambda$ with $D_{b+2}(\lambda)$ suffices for this instance of $F_{\times}$. Thus the single assertion that for every positive integer $k$ there is a $D_k$ cardinal suffices for all inputs.

Here are three elementary facts about the hypothesis.

**Thinning.** The properties are upward closed in $A$, decrease with $k$, and are preserved by intersection with a club, by induction. A set with $D_{h+r}$ can be thinned to a $D_h$ set homogeneous for a list $F(s)\subseteq\min s$ on increasing $r$-tuples, with agreement by restriction to the smaller minimum. For $r>1$ use one unary thinning to code, at $\beta$, all the values $F(a,\beta)$ on earlier $(r-1)$-tuples $a$. Use an injective ordinal coding of finite tuples on a club of closure points. On the thinned set the value for each fixed $a$ is independent of $\beta>\max a$. Apply induction to the resulting shorter list.

Consequently, for any countable language on an ambient set containing the ordinals below $\rho$, we can thin at cost $r$ to have increasing tuples of lengths at most $r$ of the same type over **all** finite tuples of ordinal parameters below both first entries. Code the truth sets for formulas with these parameters below the minimum on a club, using initial subtuples and padding on the right. Club restrictions can also enforce closure under countably many term functions in the following sense. For parameters below a chosen $u<\rho$, every term value below $\rho$ is below $u$. This uses regularity, and applies even when the structure is larger than $\rho$.

**Smaller cardinals.** If $D_{b+2}(\lambda)$ holds, there are unboundedly many regular uncountable $\rho<\lambda$ with $D_b(\rho)$. Here is a direct reflection argument. Work on a club of limit ordinals above any prescribed bound and above $\omega$. At each limit ordinal of cofinality smaller than itself take a cofinal subset of order type smaller than that ordinal, and at regular cardinals use the empty set. After one thinning the resulting $D_{b+1}$ set consists of regular cardinals, possibly after another club restriction. Indeed, if the coherent union is bounded then high enough singular ordinals are excluded. If it is unbounded, intersect with the club of limit points where its initial segment has full order type. Neither the empty set nor the short cofinal set can be that initial segment.

Suppose $D_b(\rho)$ failed throughout this set of regulars. Start on the global side with $A=\lambda$. At a stage with a local failure of $D_k^\rho(A\cap\rho)$ for $k>0$, choose at each such $\rho$ a witnessing bad list. Code each list as a subset of $\rho$ on a club. Thin the set of regulars once to make these lists the restrictions of a single global list. Thin $A$ once, separately, to a homogeneous subset for that global list. Then its initial parts at the retained regulars must fail $D_{k-1}^\rho$, or the bad lists would have homogeneous subsets of the prohibited kind. After $b$ steps the global $A$ is still stationary, and the set of regulars still has $D_1$. Choose local clubs disjoint from $A$ below them. One last thinning makes those clubs coherent. Their union is a club of $\lambda$ disjoint from $A$, a contradiction.

**Comparison with measurability.** For a normal measure on a measurable, every measure-one set has $D_k$ for every finite $k$ by induction. Normality makes a list coherent on a measure-one set by deciding membership of each ordinal and diagonally intersecting the decisions. Thus the upper assertion holds even in the rank below a measurable, by the smaller-cardinals argument for each finite $k$. In particular the resulting upper proof gives a barrier to any measurable consistency lower bound, as detailed in §7.

### 6.2 Preparing the choices in the gaps

Use $\lambda$ as in the claim. As in §5, use an ambient order of length $\lambda$, but now mark the regular uncountable $D_b$ cardinals and their next $n$ successors as ordinals. For every possible anchor $\alpha<\lambda$ write $R_{\alpha,j}$ for the $j$th such cardinal strictly above $\alpha$, indexed from zero. There are enough by §6.1. We use $2n+1$ outer blocks, numbered $0,\ldots,2n$. Inside a block anchored at $\alpha$, group $j$ will consist of a spare $v$ and a primary point $u$ with
$$
\alpha+n<v<u<R_{\alpha,j}
$$
and also $R_{\alpha,j-1}+n<v$ for $j>0$.

Work in a countable Skolemized base language on $H_\chi$ naming the order, bit set, full search functions and the maps $\alpha\mapsto R_{\alpha,j}$, but **no chosen inner points**. The hulls later in the proof are always in this base language. Extra symbols used for choosing indiscernibles will not be used for taking hulls.

Begin with the full reservoir at $\lambda$ for anchors and one reservoir at each $R_{\alpha,j}$ for inner points, with the preceding lower bounds imposed. Perform $L$ successive rounds of the following two operations.

1. Thin all reservoirs at cost two for the current language as in §6.1. Each becomes homogeneous on singletons and increasing pairs over lower ordinal parameters. Impose the club of closure points for the term functions of the current language, relative to the reservoir's ambient cardinal. For anchors also impose closure under $\alpha\mapsto R_{\alpha,m}+n+1$.
2. Expand the language by functions naming the first two members of each just-thinned inner reservoir, as functions of its anchor for each group. Also name a function of $\alpha$ choosing an anchor in the just-thinned outer reservoir strictly above $R_{\alpha,m}+n$. These are auxiliary representative choices for this round. Keep all the preceding symbols.

The inner sets still have $D_{b-2L}$ and the outer set has $D_{b+2-2L}$. In particular all remain unbounded. After the rounds choose from each final inner reservoir two points $v_{\alpha,j}<u_{\alpha,j}$, leaving a further point available above them. Name these two functions of $\alpha$ in one last expansion. Thin the outer reservoir for types of lengths up to $2n+1$ over lower parameters, now including these last functions. This costs another $2n+1$. Choose its increasing anchors $p_0,\ldots,p_{2n}$. Write $R_{a,j},v_{a,j},u_{a,j}$ for the corresponding objects at anchor $p_a$ from now on. Each block precedes the next anchor.

### 6.3 Why later blocks cannot spoil an omission

We record the two consequences of this preparation needed below. Set $u_i=u_{n,i}$, $v_i=v_{n,i}$ and $R_i=R_{n,i}$. A term means a base-language term using the selected anchors and at most the two selected points of any inner group as its arguments.

* If a term does not use $u_i$ and has ordinal value below $R_i$, that value is below $u_i$.
* If it uses $u_i$ but not $v_i$ and has ordinal value $x<u_i$, replacing $u_i$ by $v_i$ leaves its value unchanged. Repeated occurrences are replaced together.

**Proof.** Temporarily freeze the groups strictly later than group $(n,i)$, working from right to left. Count one group for the anchor of a block and one for each inner pair. There are fewer than $L$ groups to freeze. An inner group in round $r$ is replaced by the first one or two representatives named at that round, in order, with repeated occurrences identified. An anchor $p_a$ later than block $n$ is replaced by the round-$r$ representative above $R_{a-1,m}+n$, expressed as a function of the previous anchor. Include unused anchors as dummy arguments so earlier anchors are available.

After the first $r-1$ replacements the expression is a term of the language before round $r$. In particular the already frozen arguments are now *functions* of the earlier anchors. When an anchor changes, reevaluate these functions. The remaining unfrozen earlier arguments lie below both possible first points of the current group. So does the old value $x<R_i$. The equation of the term to $x$ is preserved by the singleton or pair homogeneity at round $r$. This explains the reverse order of the replacements and the need for successive languages.

Once the later groups are frozen, a term omitting $u_i$ has all its remaining ordinal arguments below $u_i$, possibly including $v_i$. The last round of closure at $R_i$ now gives the first conclusion.

For the second conclusion, after freezing, compare the expression at $u_i$ and at a still later member $w$ of the final inner reservoir. They have the same value by using the parameter $x<u_i$. Now the equation saying the two term values are equal uses only parameters before $v_i$. By pair homogeneity, replace $(u_i,w)$ by $(v_i,u_i)$. This gives the same value at $v_i$ without assuming $x<v_i$. Undo the frozen substitutions in reverse order, keeping $v_i$ in place. Each earlier equality-to-$x$ argument applies since both $v_i$ and $x$ are below the later groups. The auxiliary representatives depend only on anchors, which were unchanged by the switch to $v_i$. This proves the second conclusion.

### 6.4 Small and large hulls

For $n\le a\le 2n$, take the base-language hull $H^a$ on the blocks up to and including $a$, using both selected points of each group. Omit group zero entirely in blocks before $n$. The hull $H_i^a$ omits in addition the primary $u_j$ of block $n$ for every $i\preceq j$, retaining the spares. Call an expression **restricted** if it uses at most one of the two generators in each group. Different expressions may use different choices.

Use $H^{2n}$ and $H_i^{2n}$ in the board construction of §5, with the very same relabeling. By §6.3 every ordinal in $H_i^a$ below $R_i$ is below $u_i$. Conversely, any $x<u_i$ with a restricted expression in $H^a$ belongs to $H_i^a$ with a restricted expression. Replace each omitted primary that occurs by its spare, one at a time. Its index $j$ satisfies $j\ge i$, so $x<u_j$. Section 6.3 applies at each replacement. Thus agreement below the cut holds on every position we retain. We make no claim of equality for arbitrary elements of the two full hulls.

The record calculation on these full hulls is justified as follows. Their intrinsic searches are the ambient searches restricted to each hull, by elementarity as in §5. For the starting labels $u_i+k$ on $Y_i$ use the underlying ordinals $R_i+k$. Every subsequent answer on either board, expressed as a common label, is a term in $p_n,u_i$ by the proof of (3). For an answer below $u_i$, its representation in $H_i^n$ uses $v_i$ instead of $u_i$ by §6.3. All the remaining labels used in the calculation are among $u_i+k$ for $0\le k\le n$. Therefore all calls are legal on both hulls. This proves (3) in the needed form, including the returned labels. For $i<j$ incomparable the primary $u_j$ is available in $H_i^n$. For comparable indices the hull inclusions hold as before.

For the shifts, block substitution on $H^a$, $a<2n$, gives an elementary map into $H_0^{a+1}$, with the same omission of one block as in §5. Use the final outer homogeneity with the selected pairs named as functions of the anchor. A term value below $p_i$ is fixed by skipping block $i$, by naming that value as a low parameter when shifting the suffix. The substitutions agree as $a$ grows. The copying equations hold on terms when there is room for two more blocks. The record terms use only block $n$, so replacing it by block zero proves the simultaneous generation clause as before. Closure at the following anchor ensures the required bounds for the successive terms.

### 6.5 Why the finite extraction needs only these partial substitutions

Here the argument uses the order in which §3 builds the finite boards.

**Witness trees.** In $X$ the required seed faces are contained in the small hull on the first $n+1$ blocks taking just the primary in each group. For $Y_i$ take the small hull on those blocks using the spare exactly where a primary has been omitted. For the shared records and their preimages this follows from the preceding paragraph. Positions on $Y_i$ are represented by the underlying ordinals before relabeling. Seed the forward paths by their first points in $X$, with the remaining points obtained under the maps. All the required first marks of each $Y_i$ are already represented by $R_i+k$.

These small hulls are elementary for the same ambient search functions. Choose every witness tree within the corresponding small hull. This works for arbitrarily deep trees and gives a restricted expression for each individual vertex. We do not take the hull of a union of different choices of spares when selecting witnesses.

**Transport.** A strict shift uses at most one new block. A fixed shift before $p_i$ needs none. Inclusion of hulls, a return to $X$, and identification across a common prefix consume no new block. For the last operation, change from primary to spare as above if necessary. These assertions use the underlying ordinal for a position on a relabeled board. A vertex therefore continues to have a restricted expression. All vertices of a face belong to the appropriate large hull, even if their individual expressions use different choices in some group. The ambient search and the large hull agree on the face, so the lists of witnesses carried along with it remain valid.

There are at most $n$ strict shifts along any path by the interval argument of §3. A position still below $p_n$ has used at most $n-1$. Thus all required shifts on retained inputs are available, using blocks only up through $2n$. More explicitly, for a face below $p_n$ use, for each vertex, a representation coming from one path to it. All of these expressions belong to $H^{2n-1}$, as do the corresponding expressions for the lower witnesses. This allows a single substitution on the whole configuration. A vertex fixed by this substitution can keep its earlier expression regardless of how the other vertices were represented. Agreement of substitutions on overlapping hulls ensures that a vertex reached by several paths still has one image. If a two-step copying equation is to be evaluated on a position, that position is below $p_{n-1}$, since the inner shifts in the law would otherwise reach $p_n$. At most $n-2$ strict moves have occurred, so the calculation of both sides has room for two substitutions. This verifies the equations on the entire finite domain.

Finally, when transporting a face across an identification below $u_i$, every position of its lower witnessing rows is also below $u_i$ and has the same restricted-expression property. The replies agree there by ambient agreement at the common labels. This is why the possibly incomplete overlap of the two large hulls causes no problem. Carry out the remaining closure and the induction on finite replies as in §3. This finishes the claimed bound.


## 7. Calibration and the next question

Let $S$ denote the theory consisting of ZFC and a separate axiom asserting existence of a $k$-subtle cardinal for each standard $k\ge1$. Write $M$ for ZFC plus existence of a measurable. The bounds in this note, over ZFC, are
$$
\bigl(\forall b\ge1\ \exists \rho\ D_b(\rho)\bigr)
\Longrightarrow F_{\times}
\Longrightarrow F
\Longrightarrow \operatorname{Con}(S).
$$
Here $\rho$ ranges over regular uncountable cardinals. The leftmost statement uses one internal universal quantifier over the natural numbers. The rightmost statement concerns the consistency of the indicated recursively axiomatized theory.

### The lower reduction

Keep only $X,Y_0$, the shifts and $g_0$. They witness the previous principle $F$. For completeness, the following is how to get the lower bound without any use of the extra returns.

* In $Y_0$, set $E=\{p_0,\ldots,p_n\}$. Each deletion of one point of $E$ is a face. The first $n$ deletions use the shifts on the starting face and the last uses the common prefix. Thus all $r$-tuples from $E$ are rows for $r\le n$.
* Fix a search. Take a tuple from $E$ and slide one occupied slot into an adjacent vacancy, moving all occurrences together. The resulting pair comes from a single source row by the two maps omitting one or the other slot. Use identity for omission of the last slot. The preimage row contains the lower slot $p_i$ of this pair. If the reply on either side is below the minimum entry, the preimage reply lies below the row minimum, hence below $p_i$. Both maps fix it. Any two placements of the same order type are connected by such slides. This proves regressive regularity.
* To realize a rule $B$ in Friedman's $\mathrm{BEF}(r+1,r)$ with $k$ lower witness rows, take $t=k+1$. The first lower row nominates the proposed value $z$ and its reply is ignored. Every $z$ below the current height can be nominated by its constant row. The remaining $k$ rows and their replies perform the comparisons of $B$. The pattern set ignores bits. For $z$ below the current height the required witness bound is exactly the current height. Induction on that height identifies the search with $\mathrm{Df}(B;A)$, where $A$ is the set of all $r$-rows of $Y_0$ numbered in order. This is a finite closed domain because coordinates may be reselected within their face.

For a requested $p$ take $n\ge\max(2,p,r,k+1)$ and use any $p$ members of $E$. This proves the conclusion of Lemma 5.3 of Harvey Friedman's [*Finite functions and the necessary use of large cardinals*](https://arxiv.org/pdf/math/9811187), pp. 839–840. I then use the argument of Part 5 starting with the elementary Lemma 5.4 and the application of 5.3 in Lemma 5.5, culminating in Lemmas 5.84 and 5.90 and the first conclusion of Theorem 5.91. This is a reduction in ZFC. I have not formalized it in PA.

### The ceiling

By §6.1, if $\kappa$ is measurable then for every finite $b$ there are regular $\rho<\kappa$ with $D_b(\rho)$. This is uniform in $b$. All the lists, clubs and subsets used to evaluate that assertion at $\rho$ are in $V_\kappa$, so $V_\kappa$ satisfies the upper hypothesis. It also satisfies ZFC by inaccessibility. Consequently
$$
M\vdash F_{\times}
\qquad\text{and}\qquad
M\vdash\operatorname{Con}(\mathsf{ZFC}+F_{\times}).
$$
If $M$ is consistent, $\mathsf{ZFC}+F_{\times}$ cannot prove $\operatorname{Con}(M)$ by Gödel's second incompleteness theorem applied to $M$. This rules out a consistency lower bound at a strong cardinal as well.

The distinction between iterating the operator and increasing the tuple length matters here. The thinning lemma gives one direction of comparison. I have no converse closing the gap between the displayed bounds. For the hierarchy by tuple length see [Friedman, *Subtle cardinals and linear orderings*](https://doi.org/10.1016/S0168-0072(00)00019-1). I have no proof that the extra returns raise the lower bound over $F$.

### What the obstruction suggests

The first return really does hit a position read differently by the second board, and the entire record of that interaction is copied. Yet the list of maps is fixed before the searches start. Keeping the input size fixed bounds how often a position moves, independently of how many searches can be performed. The omission argument can therefore reserve all the required substitutions in advance.

For the strong-cardinal program I would stop adding predetermined returns of this form. The next test is whether a reply can determine **which restriction of an extender is available next**, with its domain and action on earlier observations, in a way that gives no advance bound on the number of strict substitutions along a dependency path. A search that merely picks another argument for the existing maps is already covered here. A precise rule with the stronger dependence and an upper proof is still missing.

### Checks and scope

The companion Python program uses all subsets as faces in small diagrams of the positions and maps. With the isolated index $0$ added, it checks all 5,231 partial orders on $1$ through $6$ other indices compatible with their displayed linear order at $n=2$. It checks the nested factorizations, simultaneous generation of the marked strings and disagreement strings, the two-entry interval test at crossings, and the failure of that test after inserting a mark. It also checks the seven orders on three indices for $3\le n\le12$, the shift bound and 45,056 adjacent slides for $2\le n\le12$.

These examples only test the positional part and the indicated search. They do not give full finite witnesses, simulate all shared records, or verify the infinite upper and consistency proofs. The proofs above are research drafts. I make no priority claim.
