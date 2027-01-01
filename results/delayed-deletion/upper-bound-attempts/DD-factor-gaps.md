> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/reading/DD-factor-gaps.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The theorem of section 4, with its argument in sections 1 to 4, is checked by a second reader (Claude, claude-opus-5-6; two reports), assuming 0♯ and the standard theory of Silver indiscernibles. Sections 5 and 6 are draft. Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-dd-silver-repair-refuted-summary.md](../../../reviews/2026-12-31-claude-dd-silver-repair-refuted-summary.md), for that claim only.

# Delayed deletion, gaps in powers and the cost of Silver parameters

Research note · 25 December 2026

**Status.** I did not get a weaker large-cardinal upper bound on DD. I did rule out the proposed repair of the Silver-indiscernible construction by naming the entire finite orbit. The obstruction already appears at three passes. It holds for arbitrary skips in the indiscernibles, even when the other maps are allowed to be virtual embeddings. For the version with a finite definable set of active points, the number of additional indiscernibles needed grows faster than every polynomial in the number of passes.

I also found an elementary construction that handles every factorization of every power of a single starter, for arbitrarily many successive applications of the rule. Four mixed challenges suffice to break that starter. The final theorem shows a general reason that constructions based on independently filling a tail fail. Even prescribing a long common block of orbit values leaves earlier choices that must be remembered.

## 1. The problem and the finite set

Work on a well-order with least position $o$ and a final marker $s$. A mask fixes $s$, is strictly increasing until it reaches $s$ and is constant thereafter. Its first moved position is $d(a)$, with default $s$. Write $ab=a\circ b$. A full answer to $(a,b)$ is a mask $c$ with
$$
ca=ab,\qquad d(c)=a(d(b)). \tag{1}
$$
DD asks for each $k$ for a finite order and a family answering all its pairs, containing a starter $h$ with $d(h)=o$ and $u_k=h^k(o)<s$. Write $u_i=h^i(o)$.

For the ordinal approach allow finite tests. For any pair and any finite list of positions we can ask for (1) on that list, with the first-move equality exact. Different lists may give different answers. We use no ranks in the obstruction. On a finite order identify positions with consecutive integers whenever taking differences.

Put $y=u_1$ and
$$
J_y=\{a(y):d(a)=y,\ a(y)<s\},\qquad X=\{o,y,s\}\cup J_y.
$$
Retain the labels with $d(a),a(o)\in X$ and adjoin the identity. Keep their actions on the **whole original order**, including when asking for answers. Write
$$
M=\{x\in X:\exists a\text{ retained with }x<a(x)<s\}.
$$
The [previous note, Theorem 1](DD-terminal-intervals.md) proved that finiteness of $M$, together with a rank drop for answers, suffices to extract a finite board. This is the condition we try to obtain here.

**Two useful closure facts.** The retained maps preserve $X$ and still pass every finite test. To recall the proof, if $a,b$ fix below $y$, an answer $c$ tested at $y$ gives $ab(y)=c(a(y))$. If $a(y)=y$ this belongs to $X$. Otherwise $d(c)\ge a(y)>y$, so testing $(c,a)$ at $y$ writes the same value as $e(y)$ for a map fixing below $y$. Thus every map fixing below $y$ preserves $X$. For a retained bottom move $b$, the test of $(b,h)$ at $o$ puts $b(y)$ in $X$. Then the test of $(b,a)$ at $y$ puts $b(a(y))$ in $X$ for all $a$ fixing below $y$. A general answer to retained maps is retained if the test includes $o$, by the first-move equation and the value at $o$. We can always add that test.

We can also take the monoid of retained maps. For a generator on the left and a word on the right, multiply the separate answers. For two right factors $b_1,b_2$ request the test at $x$ for $b_2$ and at $b_2(x)$ for $b_1$. For a product on the left, transport first by the rightmost generator and then by the remaining word, testing the latter transport at the image of the original list under that generator. The first-move equations follow from $d(ab)=\min(d(a),d(b))$. The monoid preserves $X$ and introduces no new active positions. The first factor in evaluation order to move an input visibly already witnesses activity.

## 2. A gap forced by any leading factor

For $r\ge1$ let $D_r$ consist of the visible $p\in X$ with the following property. For every finite list $E$ of **original** positions there are maps $a,b$ in the monoid such that
$$
d(a)=p,\qquad ab(x)=h^r(x)\quad(x\in E).
$$
The factors are allowed to vary with $E$. On the finite order with the retained monoid, this means that $p$ is the first move of some left divisor of $h^r$.

**Factor lemma.** Suppose $M$ is finite. Then

1. $u_1\in D_2$, provided $u_1$ is visible.
2. $D_r\subseteq D_{r+t}$, and $p\in D_r$ implies $h^t(p)\in D_{r+t}$ whenever that value is visible.
3. If $p\in D_r$ and $h^r(p)<s$, there is a point $q\in M\cap D_r$ such that
   $$
   h^r(x)<q<h^r(p)\qquad\text{for every }x<p. \tag{2}
   $$
   There is a monoid map taking $q$ to $h^r(p)$. If $p$ has a property preserved by visible monoid maps, then $q$ has it too.

**Proof.** A self-answer to $h$ gives the first assertion. To pad on the right, test the factorization on $h^t(E)$ and use $a(bh^t)$. To pad on the left, transport $a$ by $h^t$ testing at $b(E)$ and use the answer times $h^t b$.

For the third assertion enlarge $E$ to contain $p$. Take $a,b$ as above and let $e$ answer $(a,b)$ on $E$. Thus $ea=h^r$ there. Since $a$ fixes everything below $p$ and $a(p)>p$,
$$
e(x)=h^r(x)\quad(x\in E,\ x<p),\qquad
q_E=e(p)<e(a(p))=h^r(p).
$$
Strict inequality follows because the rightmost value is visible. Ask for $v$ answering $(e,a)$ on the same list. Then
$$
d(v)=e(p)=q_E,\qquad ve=h^r\text{ on }E,\qquad v(q_E)=h^r(p).
$$
Hence $q_E\in M$. For each $E$ there is a nonempty subset of the finite $M$ consisting of possible values from these choices. Enlarging $E$ shrinks that subset. The finite intersection property supplies one $q$ valid for every list. The displayed factorization $ve$ puts it in $D_r$. The map $e$ supplies the preservation claim. $\square$

In particular the full ordinal map $h^r$ has to be discontinuous from below at every such limit point $p$. The final quantifier in (2) ranges over the whole order. Taking the equation only at points of a finite projection would lose this conclusion.

One direct consequence uses $p=u_1$ and all $r=2,\ldots,k-1$. In every interval $(u_r,u_{r+1})$ there must be an active point strictly exceeding **all** images $h^r(x)$ for $x<u_1$. Even $J_y$ infinite is allowed here.

## 3. Iterating the factor lemma

Define the integers
$$
B(0)=1,\qquad B(n)=B(n-1)+B(\lfloor(n-1)/2\rfloor)\quad(n\ge1). \tag{3}
$$
For $1\le j\le k$, the interval $(u_{j-1},u_j]$ contains at least
$$
B\big(\lfloor(j-1)/2\rfloor\big) \tag{4}
$$
distinguished points of $X$. One is $u_j$ and the others are active. In a finite board this counts visible positions. For the application to Silver indiscernibles the separation of these points is much more important than their number alone.

### The recursion

Start a node at $p=u_1$ with exponent $r=2$ and remaining distance $d=j-1$. In general the node has $p\in D_r$ and $h^d(p)$ visible. If $d<r$, output the single point $h^d(p)$. Otherwise use (2) to make two children
$$
(q,r,d-r),\qquad (h^r(p),2r,d-r).
$$
The exponent on the right is justified by left padding. The left child has the same exponent as its parent. Thus the number of leaves is $B(\lfloor d/r\rfloor)$ by (3).

Every leaf $w$ below a node satisfies
$$
h^d(x)<w\le h^d(p)\qquad(x<p). \tag{5}
$$
This follows by induction, substituting $h^r(x)<q$ at a split. The left leaves are at most $h^{d-r}(q)$, while all right leaves strictly exceed that point by (5) for the right child. The rightmost leaf equals $h^d(p)$. All leaves are therefore distinct.

For activity use the **last** left turn on a path. At that turn there is a map sending $q$ strictly up to $h^r(p)$. After the turn there are only right moves and the terminal evaluation, so the leaf is $h^{d-r}(q)$. Transport the map by $h^{d-r}$ at $q$. It raises the leaf to $h^d(p)$, still visible. This proves (4).

Summing (4) gives $B(k)-1$, by telescoping (3). Including $o$ gives at least $B(k)$ visible positions. The count by itself is a relatively weak width lower bound. It has a second use below.

For each fixed $a$ one has $B(n)=\Omega(n^a)$. Start with the constant bound, and for the induction step sum the increments in (3) over the last half of $1,\ldots,n$. Each is bounded below by a constant times $n^a$ for all large $n$. This gives the next power, so $B$ eventually exceeds every polynomial.

## 4. The obstruction even with the orbit named

Assume $0^\#$ and let $I_\xi$ enumerate the Silver indiscernibles of $L$. Suppose $h$ is the clipped ordinal action of an elementary self-map $H:L\to L$ induced by an increasing map of indiscernibles. Its visible starter orbit $u_0,\ldots,u_k$ consists of Silver indiscernibles, starting at its critical point. Use all ordinals from $u_0$ to the marker as positions for the tests. No special spacing of the orbit is assumed.

**Theorem.** Suppose the finite-test family has finite $M$.

* If $M$ is definable over $L$ from the entire orbit, any ordinal parameters below $u_2$, and any finitely many Silver indiscernibles above $u_k$, then $k\le2$. This part allows arbitrary ordinal masks as auxiliary maps.
* More generally, allow further Silver indiscernibles as parameters. Suppose that every retained map preserves $L$-regular cardinals on visible arguments. Then any such definition of $M$ needs at least
  $$
  \boxed{B(k)-1-k}
  $$
  **additional distinct indiscernibles strictly between orbit points.** The same bound applies if $J_y$ itself is finite and defined that way, without a separate definition of $M$.

If only $J_y$ is definable and it can be infinite, finiteness of $M$ still makes $J_y\cap[o,u_{k-1}]$ finite. Indeed $h$ moves every point there visibly. A fixed point between $o$ and $u_{k-1}$ would block the strictly rising orbit. Thus the same argument through $k-1$ gives $B(k-1)-k$ extra parameters in the regularity case, and the first obstruction applies for $k\ge4$ even without regularity.

For the second assertion the unspecified ordinal parameters below $u_2$ require one clarification. Only intervals starting at $u_2$ or higher contribute to the count. The first two intervals contribute zero.

The regularity assumption holds for restrictions of elementary maps between $V_\gamma^L$ and $V_\theta^L$ with limit heights above the visible cardinals in question. These ranks are correct about regularity there, since the functions and bijections testing it have bounded rank. No assumption that all the auxiliary maps take indiscernibles to indiscernibles is needed.

### Facts about the indiscernibles

We use the closed class of Silver indiscernibles, Skolem generation of $L$, and the elementary maps of $L$ induced by increasing maps of that class. A map shifting a tail beginning at $I_\nu$ and leaving earlier indices alone fixes every ordinal below $I_\nu$. Each indiscernible is regular in $L$. See [Martin, §3.4](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=169). The discontinuity result used here is due to [Gabe Goldberg, 2018](https://mathoverflow.net/questions/298712/continuity-points-of-elementary-embeddings-from-0-sharp). For convenience here are direct arguments in the case of induced maps that we need.

For an ordinal $x$ above or equal to the first indiscernible, let $\sigma(x)$ be the greatest Silver indiscernible at most $x$. It exists by closedness. It is an external notation.

1. **Support.** If $x$ is defined over $L$ from parameters strictly below $\sigma(x)$ and indiscernibles strictly above $\sigma(x)$, there is a contradiction. Compare the two index shifts by one starting at $\sigma(x)$ and at the next indiscernible respectively. They agree on the parameters. The first takes $x$ at least to that next indiscernible and the second fixes $x$. Thus any definition from indiscernibles and ordinals below $\sigma(x)$ needs to name $\sigma(x)$. The same is true of an element of a definable finite set of ordinals, using its finite index in that set. This use of a definition over $L$ allows a formula defining a class. The finitely many ordinal values are the same inside and outside $L$.

2. **Moving upper parameters.** If a Skolem term has value below an indiscernible $I$ and its parameters are indiscernibles, the parameters at or above $I$ can be replaced by a suitably spaced increasing tuple of indiscernibles in the range of $H^r$. Indeed one can move the finitely many indicated indices into that range by an increasing map fixing all indices below $I$. Choose them successively far enough apart to fit all the intervening indices and continue the map above them. The induced elementary map fixes the value below $I$. In particular if $p$ is an indiscernible and $z<H^r(p)$ with $\sigma(z)$ defined and at least $H^r(u_0)$, the indiscernibles at or above $H^r(p)$ in a term for $z$ can be put in the range.

3. **Cofinality at regular cardinals.** Let $J=H^r$ and let $p$ be an infinite $L$-regular cardinal. If $z<J(p)$ is given by a Skolem term with upper parameters in the range of $J$ and all other parameters less than some $J(\beta)$ for $\beta<p$, then $z<J(x)$ for some $x<p$. In $L$ bound the values below $J(p)$ of that fixed term as the lower arguments range over tuples below $J(\beta)$. Use the supremum of the successors of those values, taking a positive bound if needed. Regularity makes the bound strictly below $J(p)$, and it is in the range of $J$ by elementarity. This argument uses the one fixed defining formula of the term.

   If $p$ is not an indiscernible and is above $u_0$, its greatest indiscernible $I$ below it satisfies $J(I)\le J(p)<I'$, where $I'$ is the next indiscernible after $J(I)$. To check the strict bound, express $p$ by indiscernibles at most $I$ and indiscernibles strictly above $p$. The transported expression for $J(p)$ has parameters at most $J(I)$ and others strictly above $J(p)$. If $\sigma(J(p))>J(I)$ this violates the support fact. Now any $z<J(p)$ can have the parameters at or above $I'$ moved into the range of $J$, fixing $z$. The others are at most $J(I)$, so we may take $\beta=I+1<p$. It follows that $J$ is cofinal at $p$. In particular **a discontinuity at an $L$-regular cardinal above $u_0$ forces that cardinal to be Silver**.

4. **Separation at a Silver point.** Let $U$ be a Silver indiscernible and let $w$ satisfy
   $$
   J(x)<w\le J(U)\qquad(x<U).
   $$
   Then, for any $q<U$ with $J(q)$ at least the first indiscernible,
   $$
   J(q)<\sigma(w).
   $$
   This is immediate if $w=J(U)$. Suppose instead that $w<J(U)$ and $\sigma(w)\le J(q)$. Take a Skolem term for $w$ and use step 2 to move **all** term parameters strictly above $w$ into the range of $J$, beginning at the next indiscernible after $\sigma(w)$. The remaining parameters are at most $\sigma(w)\le J(q)$. Apply step 3 with $\beta=q+1<U$ to contradict the inequalities. This proof also works if the inequalities were assumed only for $u_0\le x<U$, by increasing the chosen preimage if necessary.

### Applying these facts

For the first assertion just apply (2) at $p=u_1,r=2$. Its $q$ is in $M$ and
$$
H^2(x)<q<u_3\qquad(u_0\le x<u_1).
$$
By separation $\sigma(q)>H^2(u_0)=u_2$, whereas $\sigma(q)<u_3$. By support this indiscernible must be named. This requires at least one extra parameter even when the shift skips an arbitrarily large interval. For each $r=2,\ldots,k-1$ the same argument requires a distinct indiscernible in $(u_r,u_{r+1})$. For the shift through consecutive indiscernibles the first gap is empty, ruling out finite $M$ even without definability.

For the stronger count consider the tree in §3 for an endpoint $u_j$. Every node point is $L$-regular by induction, since a left child is an image under a monoid map and a right child is an image under a power of $H$. **Every node that splits is Silver** by (2) and step 3. Thus at a split the right child's point $U=H^r(p)$ is Silver. For any left leaf $v$ and right leaf $w$, set $J=H^{d-r}$. Then $v\le J(q)$ while $w$ satisfies the inequalities in step 4 at $U$, by (5). Therefore
$$
\sigma(v)\le v\le J(q)<\sigma(w).
$$
All leaves have different greatest indiscernibles. Each of their greatest indiscernibles is strictly above $u_{j-1}$, by applying step 4 at the root with $q=u_0$, $J=H^{j-1}$. There is no conflict with clipping since all values used in these comparisons are at most $u_j$.

The rightmost leaf is $u_j$. Every other leaf is active and has its greatest indiscernible strictly inside $(u_{j-1},u_j)$. Each must be named, by step 1. If $J_y$ is finite and definable instead, these same leaves for $j\ge3$ belong to that set and the support argument still applies. Summing the count minus one per interval gives $B(k)-1-k$. $\square$

| Passes $k$ | $B(k)$ | Additional indiscernibles required |
|---:|---:|---:|
| 3 | 5 | 1 |
| 4 | 7 | 2 |
| 5 | 10 | 4 |
| 8 | 23 | 14 |
| 16 | 119 | 102 |
| 32 | 1,015 | 982 |
| 64 | 14,583 | 14,518 |
| 128 | 359,671 | 359,542 |

**Scope.** The count concerns distinct Silver indiscernibles in an $L$-definition whose other ordinal parameters lie below $u_2$. A single unrestricted extra set or ordinal might code a long tuple. The theorem puts no bound on such coding. It does not rule out a different starter, a construction with different test positions, or another use of the large-cardinal hypothesis.

## 5. A positive construction for all factorizations of all powers

Switch to one-based finite positions $1,\ldots,n$ with marker $n+1$. Here $d$ is the first moved **one-based** position. This section deals with actual finite masks, with no large-cardinal hypothesis.

For a product $F=(F_1,\ldots,F_m)$ put $F_0=0$, $\Delta_i=F_i-F_{i-1}$, and let $p$ be the first $i\le m$ with $F_i>i$, if any.

**Exact criterion.** Every factorization $ab=F$ by masks of width $n$ has some answer of width $n$ if and only if
$$
\Delta_p-1\ \le\ \Delta_{p+1}\ \le\cdots\le\ \Delta_m. \tag{6}
$$
If $p$ is absent or $p=m$ the condition is empty.

**Proof.** An individual pair with product $F$ has an answer exactly when
$$
a(i+1)-a(i)\le F_{i+1}-F_i\qquad(1\le i<m). \tag{7}
$$
An increasing answer must have at least these spacings on the prescribed inputs. Conversely one can interpolate strictly between consecutive prescribed values. Before $a(d(b))$ use the identity. If this point is visible, its prescribed value is strictly larger or the marker, so the first move is correct. After the last prescription saturate as soon as possible while retaining the fixed prefix. If $a(d(b))$ is invisible the identity works throughout.

The possible left factors $a$ are precisely the increasing lists containing the range of $F$. For the converse choose $b$ to list the indices of the $F_i$ in $a$. The interval between $a(i)$ and $a(i+1)$ has no $F$-value strictly inside and it ends by $F_{i+1}$. Hence it lies in a gap with index at most $i+1$, using the auxiliary endpoint 0. If this is the first enlarged gap $p$ and $p<i+1$, then $a(i)\ge i\ge p$, so at most $\Delta_p-1$ of the gap is available. This proves sufficiency using (6).

For necessity insert the missing position $p$ into the list $F$. The new gap at ranks $p,p+1$ is $\Delta_p-1$, and for $p<i<m$ the new gap at ranks $i,i+1$ is $\Delta_i$. Apply (7). $\square$

In particular use $h(i)=2i$ clipped at $n+1$. Every power has constant gaps, so **any** factorization $ab=h^r$ can be rewritten $ca=h^r$ with the exact first move. The same guarantee applies again to $(c,a)$, for as many rounds as desired. If a right factor is given as a word, this guarantees transport of the whole word when the product is a power. It gives no corresponding guarantee for its individual subwords. This works simultaneously for all powers on the same board of all masks. Taking $n=2^k$ retains $k$ passes.

### Exactly where the construction fails

There is no complete board with this starter at any width $n\ge12$. This uses four challenges and does not require shortest answers. Write
$$
R=h\triangleright h,\qquad W=R\triangleright h,\qquad
D=h\triangleright W,\qquad E=D\triangleright h .
$$
The first two products both equal $h^2$. They force
$$
R(1)=1,\quad R(2)=4,\quad W(1)=4,\quad W(4)=8.
$$
Thus $5\le W(2)\le6$. Now $D$ starts at 2, $D(2)=8$, and $D(4)=2W(2)\le12$, visible by the width assumption. The last equation $ED=Dh$ requires
$$
E(1)=8,\qquad E(8)=D(4)\le12.
$$
Strict increase requires $E(8)\ge15$, a contradiction. The first product that departs from the protected powers is $hW$. For example its first value is 8 but its second is at most 12.

The appendix checks the exact criterion against every ordered pair at each width through 10, including 1,048,576 pairs at width 10. It also checks the four challenges with shortest answers at widths 8 through 16. At width 11 there are three ways to choose the first three shortest answers that still admit a fourth answer. At width 12 there are none. The proof above covers arbitrary answers at width 12 and higher.

## 6. Why choosing the continuation independently fails

Here is an obstruction that applies to **every** finite complete board with a long starter orbit. It concerns the values of a mask on a block of consecutive **orbit points**. The underlying positions can have arbitrary gaps.

First, any nonempty finite complete board already contains all products of its members. Starting at $a_{-1}=b,a_0=a$, take $a_{i+1}$ answering $(a_i,a_{i-1})$. Then $a_{i+1}a_i=ab$ throughout, and
$$
d(a_{i+1})=a_i(d(a_{i-1})).
$$
Until the identity occurs the sums of the two consecutive first moves are nondecreasing and increase strictly at least once every two steps. Indeed if the earlier first move is at least the later one it is strictly raised, and otherwise it stays fixed and the next step raises the other one. This uses finiteness of the order. An identity must occur, and its neighbor in that factorization is $ab$.

Put $R_0=h$, and choose $R_{i+1}$ answering $(h,R_i)$. Then $R_i$ fixes everything below $u_i$ and sends $u_j$ to $u_{j+1}$ for $j\ge i$ through the available orbit. Consequently we can realize any prescribed nondecreasing nonnegative integer displacement in orbit indices, as long as the requested endpoints are visible. Compose powers of the $R_i$ with the higher thresholds acting first. The exponent at threshold $i$ is the increment of the displacement there.

### A conditional minimum has to drop

Let $N,L\ge1$, and let $i\ge0$. Assume the starter survives through index $i+(2N+2)L$. In this section use
$$
U_a=u_{i+a},\quad t=U_L,\quad w=U_{2L},\quad
p_j=U_{(j+1)L}\ (0\le j\le N),\quad v=U_{(2N+1)L}.
$$
For each $j$ let $\mathcal A_j$ consist of the board masks $a$ satisfying (8) for $0\le x<L$.
$$
a(U_x)=U_{(j+1)L+x},\qquad
a(U_{L+x})=U_{(2N+1)L+x},\qquad a(w)<s. \tag{8}
$$
When $i>0$ also require $a(z)=h(z)$ for all $z<u_i$. Thus we can keep the entire early prefix fixed, and the two displayed blocks are consecutive in the sampled orbit. All masks have the same first move.

These families are nonempty. Use displacement 1 below index $i$ when needed, then $(j+1)L$ from $i$ and $2NL$ from $i+L$. The required image of $w$ has index $i+(2N+2)L$. The product construction above gives the exact prefix below $u_i$ since only the initial $h$ acts there.

Define
$$
m_j=\min_{a\in\mathcal A_j}a(w).
$$
Then, in ordinary position indices,
$$
\boxed{m_j\ge m_{j-1}+v-w\qquad(1\le j\le N).} \tag{9}
$$

**Proof.** Take $a\in\mathcal A_j$. Let $b=R_i^L$, and let $g$ have displacement 1 below $i$ when needed, $jL$ from $i$ and $(2N-j)L$ from index $i+(j+1)L$. The displacements are nondecreasing. In particular $g(p_j)=v$ and $g$ takes the first and second input blocks in (8) to the blocks beginning at $p_{j-1}$ and $p_j$ respectively.

Take $c$ answering $(a,b)$ and $e$ answering $(c,g)$. Then
$$
d(c)=p_j,\qquad c(p_j)=v,\qquad c(v)=a(w).
$$
The first two input blocks are below $p_j$, so on them $e(z)=c(g(z))$. This gives the required first block for $\mathcal A_{j-1}$, since its outputs are below $p_j$. On the second block we have
$$
e(U_{L+x})=c(a(U_x))=a(b(U_x))=a(U_{L+x}).
$$
The early prefix remains unchanged as well. Finally
$$
e(v)=e(c(p_j))=c(g(p_j))=c(v)=a(w).
$$
Therefore $e(w)\le a(w)-(v-w)$, and $e\in\mathcal A_{j-1}$. Taking the minimum proves (9). $\square$

**Consequence.** The possible continuations after the shared second block in (8) are different for every one of the $N+1$ first blocks. Already the minimum next output distinguishes them. In particular the board cannot allow arbitrary splicing of a prefix and a suffix whenever their last $L$ sampled values agree. For $N=L=1$ this already fails with four passes. For $i>0$ it fails even if one also checks the first move and the full prefix preceding $u_i$.

This is a constraint on membership in the family. It does not assume a deterministic rule for choosing answers. It rules out a fixed amount of memory of the stated kind on the orbit trace. It does not rule out a rule using intervening off-orbit positions or more elaborate information about previous choices.

## 7. Implications for the upper bound

The most restrictive new condition for the proposed Silver approach comes from the **same product** $h^r$ remaining unchanged while its factors vary. It forces gaps on the entire ordinal order even for answers that need only pass finite tests. Naming all the orbit points fails. Extra parameters must distinguish the descendants of repeated gaps. The theorem only applies to the specified definability and regularity conditions.

Conversely, §5 gives a complete solution of the factorization problem for the powers of a particular starter. The obstruction to full DD appears as soon as other products are brought back into play. Section 6 supplies a separate test for any construction that tries to resolve these additional demands by independently filling the remaining positions.

The missing step is a family that controls these mixed products uniformly for all $k$. Neither the factorization construction nor the lower bounds here give a proof of DD from a fixed finite order of hugeness, or a comparison separating DD from LT.


## Appendix. Verification of §5

Run with Python 3 and assertions enabled. The analytical arguments above use arbitrary answers. The second finite check enumerates shortest answers only.

```python
"""Check the factorization criterion and the doubling obstruction. Python 3."""
from itertools import combinations


def masks(n):
    return [a for k in range(n + 1) for a in combinations(range(1, n + 1), k)]


def first(a):
    return next((i for i, z in enumerate(a, 1) if z != i), len(a) + 1)


def value(a, i, n):
    return a[i-1] if i <= len(a) else n+1


def mul(a, b):
    return tuple(a[i-1] for i in b if i <= len(a))


def criterion(f):
    p = first(f)
    if p >= len(f):
        return True
    d = [x-y for x, y in zip(f, (0,)+f)]
    d[p-1] -= 1
    return all(x <= y for x, y in zip(d[p-1:], d[p:]))


def check(n):
    board = masks(n)
    failed = set()
    for a in board:
        possible = {(first(c), mul(c, a)) for c in board}
        for b in board:
            f = mul(a, b)
            if (value(a, first(b), n), f) not in possible:
                failed.add(f)
    assert failed == {f for f in board if not criterion(f)}
    print(n, len(board)-len(failed), len(board)**2)


for n in range(1, 11):
    check(n)


def short_answers(a, b, n):
    # Stop after the final forced input or the fixed prefix.
    p = value(a, first(b), n)
    if p == n+1:
        return [tuple(range(1, n+1))]
    f = mul(a, b)
    result = [tuple(range(1, p))]
    for i in range(first(b), len(f)+1):
        result = [c + middle + (f[i-1],) for c in result
                  for middle in combinations(
                      range(c[-1]+1 if c else 1, f[i-1]), a[i-1]-len(c)-1)]
    return result


for n in range(8, 17):
    h = tuple(range(2, n+1, 2))
    count = sum(bool(short_answers(d, h, n))
                for r in short_answers(h, h, n)
                for w in short_answers(r, h, n)
                for d in short_answers(h, w, n))
    print("doubling", n, count)
    assert (count == 0) == (n >= 12)
```
