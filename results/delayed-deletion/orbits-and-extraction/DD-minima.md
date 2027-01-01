> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-minima.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Can we close a long DD orbit by taking minima?

26 December 2026

**The target remains open.** I did not prove DD from any one fixed finite order of hugeness. The construction I investigated turned out to have a purely finite part. It separates three goals that can look much the same when testing a proposed upper bound.

1. One can put the entire monoid of masks on $n$ points on a larger board and solve every ordered pair once. The exact minimum width is $2^{n-2}+1$ for $n\ge2$. Earlier equations survive, so one can repeat this for any prescribed finite number of rounds.
2. There is a stronger version. Begin with a complete board on which no mask has more than one pass, and allow pointwise minima. Repeatedly discard each left operand that cannot answer all current right operands with current answers. For any $r,k$ there is a width where a $k$-pass starter survives $r$ such rounds, even with the enormous set of right challenges in this test.
3. The stable remainder of that procedure is complete. Its strength is unknown here. **It can throw away every good starter at a given width.** At width 16 it retains at most two passes, even though a complete subfamily of the initial pool has three.

The second result includes an extension lemma for arbitrary surviving prefixes. Its proof spends one level of spacing on each round. The remaining problem is to end that expenditure. All constructions below are finite. No hypothesis about elementary embeddings or Laver periods is used.

## 1. Conventions and the relevance of the whole monoid

Let $M_s$ consist of the strictly increasing lists drawn from $[0,s)$. Read a list from input 0, with value $s$ at and past its length, including at the marker $s$. Write $\delta A$ for its first moved input, default $s$, and $AB=A\circ B$. Write $P_t$ for the list $(0,\ldots,t-1)$, so $P_s=e$ is the identity. An answer $D$ to $A,B$ satisfies
$$
                  DA=AB,\qquad \delta D=A(\delta B).                 \tag{1}
$$
A complete board has an answer in the board for every ordered pair. DD asks for one at some finite width with $h(0)>0$ and $h^k(0)<s$, for every $k$. We call $k$ the number of visible passes requested.

It is harmless to adjoin the identity and close a complete board under composition. Transport through a left product by successive transports, and answer a right product with a product of answers, since $\delta(AB)=\min(\delta A,\delta B)$. Clipping all outputs at a smaller width also preserves products and (1) by extensivity.

Suppose $c_i=h^i(0)$ for $i<n$ are visible. Clip at $s=c_{n-1}+1$, write $c_n=s$ and choose $R_0=h$, $R_{i+1}=h\triangleright R_i$ using (1). Then $R_i$ fixes below $c_i$ and sends $c_j$ to $c_{j+1}$ for $i\le j<n$. This follows by induction on $i$, evaluating at $h(c_{j-1})$. These actions on the marks generate **every member of $M_n$**. To omit several positions, apply their single deletions in increasing order. Thus every full DD solution already has a submonoid whose action on the orbit surjects onto $M_n$. This argument does not choose a multiplicative section.

## 2. The exact width for one round

Ask for marks $0=c_0<\cdots<c_{n-1}<c_n=s$ and one representative $\widehat a$ of each $a\in M_n$, acting as $c_i\mapsto c_{a(i)}$. Require that every pair of representatives has an answer in $M_s$, with no further requirement on those answers.

**Theorem 1.** The least $s$ is $2^{n-2}+1$ for $n\ge2$. The bound is attained even if representatives must preserve composition, pointwise minima, the identity and first moves.

For the lower bound, fix $1\le j\le n-2$. Take $a=(0,j,j+1)$ and $b=(1,2)$. At inputs 0 and $c_1$, (1) forces
$$
                       D(0)=c_j,\qquad D(c_j)=c_{j+1}.
$$
Consequently $c_{j+1}\ge2c_j$ and $c_1\ge1$. This also bounds every actual DD board by §1.

For the upper bound take $c_j=2^{j-1}$ for $1\le j<n$, $c_0=0$ and $s=c_{n-1}+1$. On $I_i=[c_i,c_{i+1})$ use
$$
    \widehat a(c_i+t)=\min(s,c_{a(i)}+t).
$$
Only the last visible block can be shorter than an earlier one, and it ends at the marker. Thus a visible value stays in the required block, with unchanged offset. This proves the assertions about products, minima and first moves, including saturation.

To answer $A=\widehat a,B=\widehat b$, fix everything below $A(\delta B)$, then prescribe $D(Ax)=ABx$. At the first moved anchor the prescription moves or saturates. Between consecutive visible prescriptions it suffices that their output distance be at least their input distance. Fill any intervening inputs consecutively, and saturate after the last visible prescription or required fixed point. This also handles a first moved anchor with invisible output.

Within a source block the two distances agree. At the start of block $i>\delta b$ write $j_0=a(i-1),j=a(i),l_0=a(b(i-1)),l=a(b(i))$, assuming both outputs visible. We need
$$
             c_l-c_{l_0}\ \ge\ c_j-c_{j_0}.
$$
This follows from $l\ge j+1$ and $c_l-c_{l-1}\ge c_j$. The offsets of the previous input cancel. All earlier anchors lie in the fixed part or are the first moved anchor. This proves the theorem.

**Iteration.** Start at $n=k+1$ with the one-step shift. Enlarge by $n\mapsto 2^{n-2}+1$ each round. Lift the entire previous width's monoid, including all previously chosen answers. Equations (1) survive. This gives any prescribed number of rounds with simultaneous choices, also for pairs involving earlier answers. The number of rounds enters the width. In particular this supplies no uniform finite board for all rounds.

## 3. A complete background with one pass

A pointwise minimum $\bigwedge A_i$ of finitely many masks is a mask. Composition distributes on both sides and $\delta(\bigwedge A_i)=\max_i\delta A_i$. For any finite complete monoid $B$, its nonempty minimum closure $L$ is a monoid. Every $A\in B$ can answer every $Y=\bigwedge_i Y_i\in L$ inside $L$, by taking
$$
                        \bigwedge_i(A\triangleright Y_i).
$$
This can be repeated without limit with old left operands. The problem is the new left operands.

At width $s=2^m$ write $x\preceq y$ if every binary 1 of $x$ occurs in $y$. Set
$$
 L_s=\{A\in M_s : x\preceq A(x)\text{ whenever }A(x)<s\}.
$$
It is a monoid. We now exhibit a particularly small complete background $B_s$ generating it by minima.

Begin at width 1 with both masks. From $B_t$ at width $t$ take the following three copies at width $2t$.

* $l(a)$ is the unchanged list $a$.
* $u(a)$ fixes $[0,t)$ and puts a translated copy of $a$ on the upper half.
* $v(a)$ is the list of $t+x$ for $x$ in the list $a$.

Their union is $B_{2t}$. They are binary extensive. Each proper mask has length at most its value at its first move by induction, so has at most one visible pass from there. The union contains all cuts and is closed under products by direct composition. For completeness take $d=a\triangleright b$ in $B_t$. Here is a full answer table.

| Left operand | $l(b)$ | $u(b)$ | $v(b)$ |
|---|---|---|---|
| $l(a)$ | $l(d)$ if $d\ne e_t$, else $e_{2t}$ | $e_{2t}$ | $P_{l(a)(0)}$ |
| $u(a)$ | $l(b)$ if $b\ne e_t$, else $P_{u(a)(t)}$ | $u(d)$ | $v(ab)$ |
| $v(a)$ | $u(d)$ | $e_{2t}$ | $P_{v(a)(0)}$ |

In the middle left cell, $l(e_t)=P_t$ is a cut. An identity at the old width becomes a genuine cut under $l$. The table follows by evaluating on the two halves, with marker $2t$ outside visible lists.

**Lemma 2.** $L_s$ is exactly the closure of $B_s$ under nonempty finite minima.

Given $x\preceq y<s$, a member of $B_s$ with last entry $y$ at input $x$ is obtained by following the high bits of $(x,y)$, choosing $l,u,v$ respectively for $00,11,01$ and using a cut to end the list. Denote it by $K_{x,y}$. For $i<x$ let $q$ be the highest differing bit of $i,x$. The recursion gives
$$
 K_{x,y}(i)=2^{q+1}\left\lfloor\frac{y}{2^{q+1}}\right\rfloor
                       +(i\bmod 2^q).
$$
Every $A\in L_s$ with $A(x)=y$ lies below this prefix. Indeed the last input $w$ in the lower half of the differing block is $\lfloor x/2^q\rfloor 2^q-1$. It satisfies $i\le w<x$. Its low $q$ bits are ones, so $A(w)$ must have those ones and be less than $y$. As bit $q$ of $y$ is 1, this gives $A(w)\le 2^{q+1}\lfloor y/2^{q+1}\rfloor+2^q-1$. Subtract $w-i$. Taking the minimum of these prefixes over all visible hits recovers $A$. The empty list is already a cut.

Arbitrary minima need not be usable on the left. At width eight the old masks $(0)$ and $(4,5,6,7)$ give $A=(0,5,6,7)$ by minimum. The old $Y=(2,3)$ gives $AY=(6,7)$. An answer would send 0 to 6 and 5 to 7, impossible even outside $L_8$.

## 4. Universal left operands and a stronger finite-round theorem

Define the decreasing sequence at a fixed binary width
$$
 E_0=L_s,\qquad
 E_{r+1}=\{A\in E_r:\ \forall Y\in E_r\ \exists D\in E_r\text{ satisfying (1)}\}.
$$
Each $E_r$ contains all cuts and is a monoid. For the inductive step transport through a product successively. A left cut $P_t$ can answer $Y$ by $P_tY$ if $\delta Y<t$, and by the identity otherwise. In particular one can truncate the input list of any survivor.

Call $2^q-1$ a mark in this section. Every mask whose visible moved outputs are marks lies in $E_1$. For $A$ such a mask and $Y\in L_s$ put $d=A(\delta Y)$. If $d=s$ use the identity. Otherwise begin with the minimum of $P_d$ and $AY$. For each $x\ge\delta Y$ moved by $A$ with $z=AY(x)<s$, put $y=A(x)$ and also take the minimum with the list
$$
                           (z-y, z-y+1,\ldots,z).
$$
Both $y,z$ are marks with $y<z$. This list preserves bits because $z-y$ is a multiple of $y+1$. It does not disturb earlier anchors, since $Y(x-1)\ge x$ when $x>\delta Y$ and the previous moved output of $A$ there is a smaller mark, at most $(z-1)/2<z-y$. All required fixed inputs are also respected. At anchors where $A$ fixes $x$, $AY$ gives the right value directly. At all other anchors $AY(Ax)\ge AY(x)$, and the extra list at $x$ supplies equality when visible. This proves the claim.

Thus the entire final monoid in §2 can be embedded once more so that **all** its representatives have this universal left property. For a width $n$, take $p(x)=2^{x+1}-1$, $c_0=0$, $c_{i+1}=p(c_i)$ up to $i=n-2$, and $s=c_{n-1}+1$. On block $i$ use $p^{a(i)-i}$ if $a(i)<n$, clipped at $s$, and saturate otherwise. It takes the block into the specified block up to saturation. Exponents add, so composition and all previous answers are preserved. All moved outputs are marks. Any string of left transports by these representatives or by $B_s$ can subsequently be applied to any member of $L_s$.

### Arbitrary depth in the decreasing sequence

Define $f_1(u)$ to be the least mark $\ge 2u+1$. For $r>1$ put
$$
                 f_r(u)= f_{r-1}^{\,u+1}(u).
$$
The functions increase strictly, take mark values, and dominate their predecessors.

**Extension lemma.** Suppose the first $p$ visible entries of $A$ agree with some $W\in E_r$. After those entries let every further visible entry $z=A(i)$ be a mark satisfying $z\ge f_r(A(i-1))$, using 0 for the predecessor at input 0. Then $A\in E_r$.

Prove this by induction, with $r=1$ handled below. Membership in $E_{r-1}$ follows from the previous step, or from binary extensivity when $r=1$. Given $Y\in E_{r-1}$, take $C\in E_{r-1}$ answering $W,Y$. We construct an answer to $A,Y$. If $d=A(\delta Y)=s$ take the identity. Otherwise fix the inputs below $d$.

For $x\ge\delta Y$ with $Y(x)<p$, keep the prefix of $C$ through the last such anchor $A(x)$. Indeed $x<Y(x)<p$, so the first move and both sides agree there. If there are no such anchors use just the fixed prefix $P_d$. This initial list comes from $E_{r-1}$ by truncation.

Consider successive remaining visible prescriptions
$$
                   y=A(x)\longmapsto z=A(Y(x)),\qquad Y(x)\ge p.
$$
Put $u=A(Y(x)-1)$. Since $Y(x)>x$, we have $u\ge y$. The previous entry already supplied is at most $u$ by strict increase of $Y$, or by the fixed-prefix bound. At most $y+1\le u+1$ entries remain to be filled through this anchor.

* If $r>1$, fill the intermediate positions with successive iterates of $f_{r-1}$ starting just above $u$, taking $f_{r-1}(u)$ first. Put $z$ at $y$. The spacing hypothesis leaves room for the last step as well. This is an extension of the initial prefix under the induction hypothesis for $r-1$.
* If $r=1$, $z$ is a mark $\ge2u+1$. Fill through $y$ with the corresponding segment of $K_{y,z}$. All its values are above $u$ because the highest bit of $z$ is absent from $y$ and belongs to all those outputs. Thus the answer is binary extensive.

Saturate after the last entry. If the first moved anchor is saturated, the fixed prefix alone suffices. Otherwise the prescription there moves strictly. This proves (1) and the lemma.

**Theorem 3.** For any $r\ge1$ and $k$ there is a power-of-two width with a $k$-pass starter in $E_r$. Take the list $h(i)=f_r^{i+1}(0)$ clipped at a width beyond its $k$th iterate from 0. Use the lemma with empty prefix. More generally one can start from any surviving prefix and spend the same spacing on its continuation.

This is a uniform finite calculation with a hierarchy of spacing functions. It gives $\forall r,k\ \exists s$, whereas the desired sufficient condition is $\forall k\ \exists s\ \forall r$ with the starter surviving at that fixed width. Finiteness makes the latter equivalent to survival in the stable remainder at the chosen width.

## 5. The exact force of binary closure, and failures of the test

**The binary restriction itself loses nothing.** DD is equivalent to the assertion that for every $k$ some $L_s$ contains a complete subfamily with a $k$-pass starter. The reverse direction is immediate. For the forward direction use the last embedding in §4. In fact we can insist that the whole subfamily lie in $E_r$ for **any prescribed finite $r$**. Replace the function $p$ of §4 by $p(x)=f_r^{x+1}(0)$ and form the marks $c_i$ by iteration as before. A lifted mask is initially the identity. All its subsequent visible outputs lie in the range of $p$, since each is produced by a positive power of $p$. Any two successively used values in that range obey the spacing rule. The first moved output at input $x$ is at least $p(x)\ge f_r(x)$, so the rule holds at the join as well. Apply the extension lemma with the identity as prefix. Thus a solution can be relocated past any finite number of rounds of pruning. This relocation changes the width and gives no reason it will survive to stabilization.

Alternatively a much smaller binary expansion works if we omit the $E_1$ requirement. Take $c_i=2^i-1$ for $i<n$ and $s=2^{n-1}$. Use the same block powers with
$$
 p(c_i)=c_{i+1},\qquad p(x)=x+2^{i+1}\quad(c_i<x<c_{i+1})
$$
up to the last block, with clipping and saturation at the end. Interior inputs lack the added bit. Thus every block power is binary extensive, and the block and composition argument is unchanged.

**The survivor test can lose good solutions.** At width 16 the exact counts are

| Pool | Size | Maximum visible passes from 0 |
|---|---:|---:|
| $E_0$ | 1164 | 4 |
| $E_1$ | 368 | 3 |
| $E_2$ | 357 | 2 |
| $E_3=E_4$ | 355 | 2 |

Nevertheless $L_{16}$ contains a complete board of size 26 with starter $(1,3,6,15)$. Begin with $(1,2,4)$ at width 5. At each pair use the consecutive filler from §2, ending after the final required input. In this example the generated lists are all legal and the process stops at 26 masks, as directly verified by the checker. Use the smaller binary expansion on marks $0,1,3,7,15$. The starter sends $0\to1\to3\to15$. Thus deleting a left operand for failure against even one current right challenge can destroy an entire solution. The failed challenge could instead have been omitted.

Here is a short witness of that phenomenon for two rounds. At width 16 take
$$
                       A=(0,3,7,15),\qquad Y=(2,3).
$$
The first mask belongs to $E_1$ by §4 and the second to $B_{16}\subseteq E_1$. All answers have $D(0)=7$ and $D(3)=15$. If $D\in E_1$, transport the singleton $(i)$ by $D$ for $i=1,2$. The answer must send 7 to $D(i)$, so $7\preceq D(i)$. There is no integer strictly between 7 and 15 with the three low bits set. Consequently $A\notin E_2$. There are five answers inside $L_{16}$, all excluded in this way. This illustrates the cost of retaining every old right challenge.

### A genuinely incompatible starter, with arbitrarily wide gaps

We can separate that issue from an obstruction in the starter itself. The following family realizes all the one-round equations of §2 inside the binary pool. Even if we discard all the other representatives and choose answers afresh, no complete subfamily of that pool can contain its starter when four passes are visible.

Take powers of two $R,m$ with $R\ge m+2$, $c_i=R^i-1$ for $i<n$ and $s=R^{n-1}$. For $i<n-1$ put
$$
 U_i(x)=
 \begin{cases}
 x+(R-1)R^i & x\le c_i,\\
 x+mR^{i+1} & c_i<x<c_{i+1},\\
 s & x\ge c_{i+1},
 \end{cases}
$$
clipped at $s$. Both additions use bits absent from the input. Let $h$ use $U_i$ on block $i$, saturating on the last block. As in §4, lift all masks by the corresponding powers of $h$ on each block. This preserves products and minima.

To answer $A=\widehat a,B=\widehat b$ begin with $P_{A(\delta B)}$. For each visible $l=a(b(i))>j=a(i)$ take the minimum also with
$$
                             U_{l-1}\cdots U_j.
$$
On block $j$ this term has precisely the desired values at $Ax$. On later blocks it is saturated. Its initial value is at least $(R-1)R^{l-1}$ up to clipping. All earlier moved prescriptions with output block below $l$ are at most $(m+1)R^{l-1}-2$, since their final step started in a strictly earlier block. Earlier fixed prescriptions are respected by extensivity. The cut handles the fixed prefix, and if $A(\delta B)=s$ the identity suffices. This proves all first-round equations.

Now let $a=c_1,b=c_2,c=c_3$ with $c_4$ visible. In any proposed complete extension choose
$$
                  r=h\triangleright h,\quad G=r\triangleright h,
                  \quad Q=G\triangleright h.
$$
The equations give $G(0)=b$, $G(b)=c$ and $Q(b)=G(a)=v$, with $b<v<c$. An answer to $h,Q$ must send $c$ to $h(v)$. But
$$
                     h(v)=m(c+1)+v,\qquad c\not\preceq h(v).
$$
Indeed $c+1$ is a power of two and the low bits of $h(v)$ in that block are just $v<c$. No answer in $L_s$ is possible. For $m\ge2$ we have $h(v)>2c$, so the earlier numerical test $h(v)\ge2c$ does not detect this obstruction. Taking $m$ arbitrarily large does not repair it.

## 6. What remains for a fixed-hugeness argument

The full binary pool has a very simple complete generating family. Its minimum closure is expressive enough to contain a copy of every finite DD solution after a change of positions. Long orbits and even arbitrarily many rounds of the universal test can be obtained without using hugeness. The difficulty is to choose a compatible subset of the new masks.

A useful test for any proposed background $B$ is to put $x\preceq_B y$ if some old mask sends $x$ to $y$. Every visible hit of a minimum of old masks is an old hit. If $Q$ is kept in the proposed solution and sends $x$ to $y$, then for **every** kept $A$ with $A(y)$ visible one must have $A(x)\preceq_B A(y)$ by (1). The same applies to every product of kept masks. The last example fails even for a single transport by the starter. Checking whether the background can supply the required transported hits is a preliminary to building the answers.

The extension lemma shows where an upper-bound argument could use more structure. A proof can avoid the round-dependent spacing if it can restrict the right inputs in a way preserved by its chosen answers, or bound the necessary rounds on a board before spending the spacing. No such argument from a fixed order of hugeness is given here. The failure of a specific family or of a universal deletion rule does not separate DD from LT.

## Verification

Run `python3 check-dd-minima.py` with assertions enabled. It uses only the standard library. The checker tests the complete backgrounds through width 32, enumerates the binary pools through width 16, checks the exact one-round construction on every pair through $n=8$, and checks the binary formula through $n=6$ for $(R,m)=(4,1)$ and at $n=5$ for $(8,2)$. It checks the explicit marked-output left masks from §4 through width 16, the extension lemma through four rounds at width 16, the survivor counts, and every pair of the alternative 26-mask board. The general results are mathematical arguments, not computer-verified proofs.
