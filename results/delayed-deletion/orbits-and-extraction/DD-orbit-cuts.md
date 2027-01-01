> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-orbit-cuts.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 5 links remapped; one heading reworded. Not peer reviewed.

# What a third orbit link would have to use

Research note · 26 December 2026 · Follow-up to [Can forced orbit splits recover unbounded Laver periods?](../orbit-splitting/README.md)

**Main result.** There is a finite obstruction to the method in Problem A. Every pair of masks can obey the first-move law, the square at all arrows landing below any preassigned cutoff, and every equation with saturated right side. With those rules one can have arbitrarily many distinct decompositions of $[4,e]$ into two links based at 2 and still have **no three links with disjoint interiors**. All three comparisons between $j_8(4)$ and $R(2)$ occur with the same $j_1,\ldots,j_{10}$ and $j_{10}(4)>e$. The obstruction survives taking products to generate candidate intervals and then transporting those intervals repeatedly at base 2. Sections 4–6 specify the scope and give a computer-assisted proof.

**For full DD** I get a separate result. One comparison between two independently chosen masks suffices for eight links. If there are fewer than eight, a whole class of images is trapped strictly between two bounds. In particular, in the tight case of the proposal,

$$
j_7(1)<\min\{j(3),r(3)\}\le\max\{j(3),r(3)\}
<\min\{j_8(4),R(2)\}.
$$

The construction fails full DD at a specific pair, already at two small input ranks. Section 7 gives the resulting inequality on the unprescribed part of the second link. **Problem A for complete boards and the implication DD $\Rightarrow$ LT remain open here.**

## 1. Setup and notation

A mask on $[0,s]$ lists a subset of $[0,s)$ in increasing order, starting at input zero, then outputs the marker $s$ forever. Its first moved position is $\delta$, with default $s$. The board is complete if each ordered pair $f,g$ has an answer $h$ on the board with

$$
\delta(h)=f(\delta(g)),\qquad h(f(i))=f(g(i))\quad(0\le i\le s).
\tag{1}
$$

Write $f\triangleright g$ for a choice and keep each named answer fixed. A path starts at the first move and follows one mask. A $c$-link $[x,y]$ is a path $c\to x\to y$. Ordered links may have gaps, with the right end of each at most the next left end. All displayed paths are visible. Transport by $f$ means applying $f$ to the indicated points and using (1) to obtain a witness.

Start with the overlapping paths $a\to b\to c\to d$ and $b\to c\to d\to e$ on $j,r$. In a single orbit take $r=j\triangleright j$. The following is the [original split](../commuting-squares/orbit-split.md), written out to fix the choices.

| Mask | Data from the square |
| --- | --- |
| $g=r\triangleright j$ | $a\to c\to d\to e$, with $v=g(b)\in(c,d)$ |
| $q=g\triangleright j$ | $c\to v\to d\to e$ |
| $R=q\triangleright g$ | $R(a)=v,\ R(b)=d,\ R(v)=e$, with $w=R(c)\in(d,e)$ |
| $K=R\triangleright j$ | $v\to d\to w$ |
| $M=R\triangleright g$ | $\delta(M)=v,\ M(v)=w,\ M(d)=e$ |

Transport $c\to v\to d$ through $K,M$ to get $[d,w]$ and $[w,e]$ based at $c$. The tight case has $(a,b,c,v,d)=(0,1,2,3,4)$.

## 2. A comparison that forces eight links

Fix the data of §1. Consider the following two kinds of masks.

- A mask $B$ has first move $v$ and $B(v)\ge d$.
- A mask $F$ has either **type I**, first move $a$ with $F(a)=b,\ F(b)=c$, or **type II**, first move $b$ with $F(b)=c$. In both cases require $F(c)\ge d$.

**Lemma.** If $B(F(v))\le e$, there are eight ordered $c$-links inside $[d,e]$. No assumption about $j_{10}$ is needed.

Put $u=B(v)$, $T=B(d)$ and $X=B(F(c))$. We have $d\le u<T\le X<B(F(v))\le e$. Transport $q$ by $B$ to get the link $[u,T]$.

We first construct $D$ with first move $b$, $D(b)=c,\ D(c)=X,\ D(d)\le e$.

- For type II take $D=B\triangleright F$. We have $D(u)=B(F(v))$, so $D(d)\le e$.
- For type I take $U=B\triangleright F$. It sends $a,b,c,u$ to $b,c,X,B(F(v))$, respectively. Hence $U(d)\le e$. Take $D=U\triangleright j$. This gives $b\to c\to X\to U(d)$ and $D(d)\le D(X)\le e$.

Now $D\triangleright j$ gives $a\to c\to X\to D(d)$. To see why this is enough, perform the following short count, adapting the [copying argument with gaps](../laver-reversal-attempts/dd-trimming.md#L144).

1. The $c$-link $[u,T]$ copies $a\to b\to c\to d$ to $a\to b\to u\to Z$ with $Z\le T$.
2. Start with the $b$-link $[c,d]$. It doubles the $a$-link $[b,c]$ into two $a$-links on $[b,d]$. Transport these two through the new path in step 1. This adds two $b$-links inside $[u,Z]$, giving three altogether.
3. Use the three $b$-links successively to double the initial $a$-link $[b,c]$. Each witness fixes $a$ and moves $b$ to at least the previous end. This yields eight $a$-links ending by $T$, the first still $[b,c]$.
4. Discard that first link. Transport the seven others by $D\triangleright j$. Their images are $c$-links in $[X,D(d)]$. Prepend $[u,T]$. $\square$

### The resulting separation

Assume there are fewer than eight links. Define

$$
\lambda=\max\{t:\exists B\ \ B(t)\le e\},\qquad
\tau=\min_B B(d)
$$

over the indicated $B$'s. Both are defined because $K$ qualifies and $K(d)=w$. Every type I or II mask satisfies $F(v)>\lambda$ by the lemma.

If $L$ fixes through $v$ and $L(\tau)\le e$, then $L(d)\le\lambda$. Indeed take a minimizer $B$ and form $B'=L\triangleright B$. It has first move $v$, $B'(v)=L(B(v))\ge d$ and $B'(L(d))=L(\tau)\le e$.

Consequently **every** mask $A$ with $A(c)=d,\ A(d)\le e$ satisfies $A(v)<\tau$. First apply the preceding observation to $L=r\triangleright q$, which gives $d\to r(v)\to e$. If $r(v)\ge\tau$ we would have $r(v)=L(d)\le\lambda$, contradicting the type II inequality. Thus $\lambda<r(v)<\tau$. Now use $L=A\triangleright q$, which gives $d\to A(v)\to A(d)$. If $A(v)\ge\tau$, we again get $A(v)\le\lambda<\tau$.

In particular, for a single starter, both $j(v)$ and $r(v)$ are strictly in $(\lambda,\tau)$. With just overlapping paths the upper bound on $j(v)$ needs $j(d)\le e$. The lower bound still holds. Also $g(v)<\tau$.

### The comparison with the tenth row

Choose $j_1=j$, $j_{i+1}=j_i\triangleright j$ so $j_2=r,j_3=g,j_4=q$. Write $u=j_7(b)$, $Y=j_7(c)$, $E'=j_7(v)$ and $T=j_8(d)$. The successive squares give

$$
j_5(v)=e,\quad j_6(v)=j_5(c),\quad
j_7(a)=v,\quad E'=j_6(c)<j_6(v)<e,\quad
j_8:v\to u\to Y .
$$

When $u\ge d$, automatic in the tight case, $j_8$ qualifies as $B$ and $u\le\lambda$, since $j_8(u)=Y<e$. Thus $u\le\lambda<r(v)<\tau\le\min(T,w)$, with the same middle bounds for $j(v)$ in a single orbit. This conclusion under fewer than eight links includes the proposed difficult branch $j_{10}(d)>e$. That branch alone was never assumed to imply fewer than eight.

There is also a second link from the very same $j_7$. Put $N=j_7\triangleright g$. Then $\delta(N)=v,\ N(v)=Y,\ N(u)=E'$. Hence $[u,T]$ and $[Y,N(d)]$ are ordered $c$-links by transport of $q$, since $T\le Y$ and $N(d)\le E'$. In particular $w\le u$ or $w\ge N(d)$ would give three directly using the original split. The interval between the two cuts is the issue even when both decompositions abut.

## 3. Reuse and number of ranks

**Gaps cost nothing for reuse.** Suppose there are $m$ ordered $a$-links in $[b,c]$ and $n$ ordered $c$-links in $[v,d]$. We obtain $n2^m$ ordered $c$-links inside $[d,e]$, with no covering assumption on the input. The original $q$ always supplies $n=1$.

Transport the first list through $R$, giving $m$ ordered $v$-links in $[d,w]$. Each of their witnesses fixes $c$ and copies the entire accumulated $c$-list into its own interval, since every old input is at most its left endpoint. Append each copy. After $m$ doublings, remove the original $n$ links and append their images under $M$ in $[w,e]$. This proves the assertion. The same proof preserves an exact covering when both inputs cover.

For example, let $u_i=j^i(0)$ be visible through $i=8$. If §2 supplies eight links on $[u_3,u_4]$ based at $u_2$, use the window $u_2,\dots,u_6$ to get at least $256$ links on $[u_5,u_6]$ based at $u_4$. Then use $u_4,\dots,u_8$ to get at least $2^{256}$ on $[u_7,u_8]$ based at $u_6$. Each reuse costs exactly two more passes of the starter in this construction.

**Three specified ranks.** The type II test works in the variant where the challenger can request only three equations at a time. Ask for $b,c,v$ on $B\triangleright F$, then $a,b,c$ on $D\triangleright j$. Transporting an individual link needs two ranks, and copying the initial four-point path needs three. The separation argument using $r$ and the upper bound for every $A(v)$ use only type II and transports of triples. For the type I lower bound the displayed argument requests $a,b,c,v$ simultaneously on $B\triangleright F$. I have no three-rank reduction of that step. In the reuse argument request $a,b,c$ for each of $r,g,q,R$, and $a,b$ for $M$. Later three-edge tail paths can be obtained by shifting the requested three edges one step at a time through the original starter as in [Delayed deletion, §7](../statement/delayed-deletion.md#L222).

## 4. A finite limit on the search for a third link

For a prescribed integer $n\ge4$, retain the exact first-move equation for every pair, and demand the second equation of (1) simultaneously at every $i$ satisfying

$$
 g(i)\le n \quad\text{or}\quad f(g(i))=s \quad\text{or}\quad g(i)=i.
 \tag{2}
$$

This tests the **destination** of an arrow of $g$. In particular every square with a left mask having at most $n+1$ visible entries is a full square. This rule differs from asking for any three input ranks.

**Theorem (computer-assisted).** For each $n$ and each positive integer $m$ there is a finite board satisfying (2) with the following properties.

1. The starter has visible orbit $0,1,2,4,e$. There are common choices through $j_{10}$ with $j_{10}(4)=s$. The defining squares of these rows hold in full.
2. There are at least $m$ different values $w=R(2)$ from full answers to the **same** pair $q,g$. For every such constructed cut the board supplies the two abutting links $[4,w],[w,e]$ based at 2 via the full squares of §1. For $m\ge3$ the choices can realize $w<T$, $w=T$ and $w>T$ with $T=j_8(4)$ fixed.
3. Even the monoid of products of the board masks, including cuts, has no three ordered 2-links in $[4,e]$. Start with any of its 2-links, including links starting at 3. Close the list of intervals under any number of pointwise images by monoid elements fixing 2, discarding invisible endpoints. There are still no three ordered intervals in $[4,e]$.

The cutoff and the number of different cuts can even be a fixed positive fraction of the width in an unbounded family. Take $n=m=t\ge4$ in §6. The new width $s'$ is at most $(5t+2)2^{206}<2^{209}t$, so both quantities exceed $s'/2^{209}$. The constant is small. The point is that the obstruction persists when both quantities grow linearly with width.

Part 3 allows these images as candidate intervals even if no mask in the monoid realizes them. It does not give new masks for use as left operands. The square quantifier in (2) is over the board. In fact the construction allows an arbitrary product as **right** operand with a board member on the left.

Thus a proof using only (2), then products and fixed-base images in this sense, cannot succeed at any fixed cutoff. This is an obstruction at arbitrary nesting depth within those rules. It does not bound the number of ranks in a full DD proof. The missing test may involve just two arrows whose destinations grow with the board.

### Why four intervals of positions are enough

Choose $4<P<Q\le e$ and assign the four successive **bands** the numbers $0,1,2,3$.

| Band | Positions |
| --- | --- |
| 0 | $\{3\}$ |
| 1 | $[4,P)$ |
| 2 | $[P,Q)$ |
| 3 | $[Q,e]$ |

Write $\beta$ for the band number. The following two conditions suffice.

- For every board mask $F$ fixing 2, the function $\beta(F(t))-\beta(t)$ is nondecreasing for $t\ge3$ with $F(t)$ visible.
- For every board mask $A$ of first move 2, if $x=A(2)$ and $A(x)$ are visible, then $\beta(x)<\beta(A(x))$. Its last visible input must be $x$, with one allowed exception. When $x=3$, its last input may be 4 if $A(4)=e$.

The first condition preserves every strict band increase and is closed under composition by addition of the two differences. A product fixing 2 has each factor fixing 2 since masks never decrease an input.

For any product $L$ of first move 2 write $L=FAG$ with $A$ its rightmost factor of first move 2. Then $G$ fixes 2. Assume $X=L(2)$ and $L(X)$ are visible. We have $X=F(x)\ge x$ and $G(X)\ge X$. Thus $A$ is visible at $X$, and the second condition applies. If $X=x$, then $L(X)\ge A(x)$, enough for a strict band increase. If $X>x$, necessarily $x=3,X=4$ and $A(4)=e$, so $L(X)=e$ as well. This proves strict band increase for every product link and hence every admitted image. Only bands 1, 2 and 3 remain in $[4,e]$, permitting at most two ordered intervals. This explains how arbitrarily many different cuts can all fail to give a third link. They can all occupy band 2.

## 5. The finite certificate

Run [check-orbit-cuts.py](check-orbit-cuts.py) with Python 3.10 or newer and assertions enabled. It uses exact integers and rational numbers and has no package dependencies. The base case has

$$
 P=2^{73},\qquad w=T=2^{74},\qquad Q=2^{193},\qquad e=2^{206},\qquad s=e+1 .
$$

The starter is $(1,2,4,2^{22},e)$. The checker produces 2,075 masks before adjoining the cuts $P_i$ fixing $[0,i)$ and saturating from $i$ onward, including the identity $P_s$. Here is how a small computation certifies every pair, including pairs involving a cut.

**Two projections.** Retain the first five visible entries of $f$ or all its entries if shorter, calling the resulting tuple $p$. For $g$ retain just the outputs below 5, calling the tuple $b$. These are different truncations. There are 587 candidate tuples $p$ and 26 possible $b$'s in the check. The latter list is closed under composition. All initial segments of the identity through length five occur in both lists.

Put $i=\delta(g)$. If there is no moved arrow landing below 5 with visible image under $f$, answer by $P_{f(i)}$. This works because every fixed input below $i$ has image below $f(i)$ or at the marker, and every input at least $i$ has image at least $f(i)$. Otherwise $i$ is the first nonfixed entry of $b$ and $b_i<|p|$. The list of all required visible pairs at low destinations is exactly

$$
 (p_j,p_{b_j})\qquad (j<|b|,\ b_j<|p|).
$$

The checker constructs one actual mask with these pairs and first move $p_i$, ending at the last forced input. Any later equation whose right side is the marker holds automatically. Every fixed input of $g$ in this case is below $i$. This gives (2) for $n=4$, including for a product on the right. The fixed prefix and saturation checks cost no additional profiles.

**Constructing and verifying the entries.** The function `recipe` chooses up to five initial values for the answer, using rational symbols for points above 4. The 26 low actions are listed explicitly, and each proposed answer is verified independently of the choice rule. The function `generate` closes the profile list, then the symbols are realized as successively larger powers of two. All 6,684 active combinations are verified on these actual positions. The output of each combination belongs to the constructed board and has a checked profile for its own later use as either operand.

The masks are stored as successive integer intervals with formula $t\mapsto t+k$, followed by saturation. Increasing offsets check strict increase, and the first offset gives the fixed prefix. To verify the first band condition it suffices to check adjacent pieces and the two sides of each input band boundary. Inside a piece and a single input band, the difference can only increase. The second condition is checked by two evaluations and the last input. The pure cuts satisfy both conditions immediately. Finally the program replays the ten rows, both sides of the split and the failed full square in §7.

The resulting 2-links in $[4,e]$ have endpoints $(2^i,2^j)$ with exponent pairs

$$
 (2,74),\ (2,193),\ (2,196),\ (2,206),\quad
 (74,193),\ (74,196),\ (74,206).
$$

## 6. Moving the cut without moving the starter

This step proves the two unbounded quantifiers of the theorem without larger computations. Use the base example of §5. Choose $m$ different increasing relabelings $\phi_t$, $0\le t<m$, of the old visible indices. They fix $0,\ldots,4$, have positive nondecreasing successive gaps, and agree except at $w$. They take 5 above $n$. Put $L=n+2+2m$. Start with gaps from $i$ to $i+1$ equal to 1 for $i<4$, $L$ for $4\le i<w$, and $L+2m$ for $i\ge w$. Increase only the image of $w$ by $t$. The two adjacent gaps become $L+t$ and $L+2m-t$, still in order. All relabelings share the same new last point $e'=\phi_t(e)$. Set $\phi_t(s)=e'+1$.

For each relabeling lift every base mask $A$ by sending $\phi_t(i)$ to $\phi_t(A(i))$ and, between consecutive visible anchors, filling forward with slope 1 until the next anchor. Stop at the last visible anchor. The target gap beginning at $\phi_t(A(i))$ is at least the domain gap beginning at $\phi_t(i)$ since $A(i)\ge i$ and gaps are nondecreasing. Thus this gives masks. Include all the lifted noncut generators for every $t$ in one board and adjoin all new cuts.

The generators with a visible move have first move $\phi_t(\delta(A))$, since every earlier gap between fixed anchors was filled identically. On an interval from $\phi_t(i)$ inclusive to $\phi_t(i+1)$ exclusive, the input and its output stay in the bands of $i$ and $A(i)$ respectively, using the common boundaries $\phi_t(P),\phi_t(Q)$. The two band conditions persist, including the last-input condition. This statement about the first move only concerns masks moving an input to a visible point. Use the actual first move for cuts.

For (2), no moved output lies in $(4,n]$. At inputs through 4 this follows by relabeling. Between 4 and $\phi_t(5)$ a mask either fixes the input, is saturated, or already outputs at least $\phi_t(5)$. This property persists under products. The low projection of any right product therefore belongs to the same list of 26. If an active low arrow survives, choose the base answer for that projection and the underlying left profile, and lift by the **left** relabeling. Its last input is still the image of the last forced low rank under the left mask. The verification in §5 applies verbatim. For a new left cut $P_i$, its first five entries have the same profile as the old cut $P_{\min(i,5)}$. All surviving low destinations are fixed by the cut. Use the corresponding lifted answer, or the earlier cut rule if there is no surviving moved low arrow.

The initial rows $j_1,\ldots,j_6$ have last input at most 4 and none has output $w$. They are common to every lift. The base mask $R$ has entries $(3,4,w,e)$, so each of its lifts is a full answer to the same $q,g$. The masks $K,M$ also end at input 4. Their answers and the resulting two links lift as full squares because all these left operands have last input at most 4. Choose the middle relabeling for $j_7,\ldots,j_{10}$, which are also short. This fixes $T$ while $R(2)$ can range over all $\phi_t(w)$. For $m\ge3$ one may choose an interior index, proving all three comparisons. $\square$

## 7. Which missing square to use next

There is a direct test for the next investigation in a complete board. In the tight case take

$$
 X=r\triangleright g,\qquad I=M\triangleright q .
$$

Then $X(0)=4$, $X(2)=r(3)=z$, and $4<y=X(1)<z$. The mask $I$ has path $2\to w\to e$. With fewer than eight links, §2 gives $z<w$. Thus $I(y)$ and $I(z)$ are visible. An answer $J=I\triangleright X$ must obey

$$
 J(1)=I(y),\qquad J(w)=I(z),\qquad
 \boxed{I(z)-I(y)\ \ge\ w-1.}
$$

This follows at ranks 1 and 2 since $I(1)=1$ and $I(2)=w$. In the base certificate $y=2^{16}$, $z=2^{50}$ and $I$ has constant offset between them. The left side is $z-y<w-1$. **No full answer exists even among all masks** for that pair. This failure is why the example cannot refute Problem A. In particular it cannot even pass the variant testing any two chosen input ranks.

The same two ranks defeat every stretched example. Lift $I,X$ by the same $\phi_t$. Since $I(z)>I(y)>w$, the left difference becomes $(L+2m)(z-y)$ in the notation of §6. This is less than $2Lz<L(w-4)<\phi_t(w)-1$. The two inputs are still 1 and 2 while both destinations exceed the chosen cutoff $n$.

The inequality for complete boards extends to a whole family. Every board mask $X'$ with $X'(2)<w$ forces $I(X'(2))-I(X'(1))\ge w-1$. Moreover the answer $J$ above has $J(0)=I(4)$, so its own transports have to accommodate the entire newly created interval. A concrete next test is to impose all equations at input ranks 1 and 2 in addition to (2), and require the new answers to take part in those same challenges. This tests actual control over the intervening entries of $I$ while retaining the two-link obstruction as a diagnostic.

### Consequences for the program

The separation in §2 compares arbitrary choices but gives only bounds on images. The example shows how even many shared cuts can leave the missing interval unwitnessed. It supplies no equality on future arguments of the kind required by [the paired-transports condition (12)](../laver-reversal-attempts/DD-paired-transports.md#L106). The gapped copying lemma uses the same elementary copying method as [Dougherty, §2](https://arxiv.org/pdf/math/9205202#page=4). Neither this count nor the restricted board gives a comparison with actual classical periods. The present result locates an obstruction to one route to DD $\Rightarrow$ LT. No priority claim is intended.
