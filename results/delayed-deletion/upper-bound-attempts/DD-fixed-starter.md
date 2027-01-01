> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/reading/DD-fixed-starter.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# Delayed deletion on a fixed countable order

Research note · 25 December 2026

**Result.** The additive filling rule from §4 of [the previous note](DD-fixed-hugeness.md) fails at the next round whenever five passes are visible. This holds even for the chain of huge embeddings. The contradiction uses just three of the chosen first answers and two more equations.

There is a replacement in ordinary ZFC. For each $k$ one can fix a countable ordinal interval below $\varepsilon_0$, a starter, every delayed shift, and answers to every pair of those shifts. **These same functions on the whole interval** admit any prescribed finite number of further rounds. One can even fix a single infinite sequence of blocks before choosing $k$ and clip it at the requested block boundary.

This does not prove a weaker upper bound for DD. The subsequent answers may vary with the requested depth. The key positive result is a lifting theorem that lets us prescribe an ordinal starter independently of all the finite boards that will be represented. The one-point theorem in §6 reduces the remaining task to bounding where maps that first move $h(0)$ can send it, with the least position denoted here by 0. Even answers depending on finite lists of test inputs would suffice.

## 1. Setup

A mask on an ordered interval is strictly increasing until it reaches a final marker, and constant at that marker thereafter. Every action fixes the marker. The marker is invisible. We use $ab=a\circ b$ and $d(a)$ for the first moved position, with the marker as default. An answer $c$ to $(a,b)$ satisfies

$$
ca=ab,\qquad d(c)=a(d(b)). \tag{1}
$$

A complete family answers every ordered pair from itself. At finite width $s$, the positions are $0,\ldots,s-1$ with marker $s$. Write $\mathrm{DD}(k)$ for the existence of a complete finite board containing $h$ with $d(h)=0$ and $h^k(0)<s$. Use the least position in place of zero on an interval starting elsewhere. All the actions we use are extensive. Clipping to an earlier marker preserves (1).

A tower of depth $t$ from $\mathcal F$ consists of nested finite families $\mathcal F=\mathcal F_0\subseteq\cdots\subseteq\mathcal F_t$, with all pairs from $\mathcal F_j$ answered in $\mathcal F_{j+1}$ for $j<t$. The tests always range over the entire position set, even if it is infinite.

## 2. The obstruction at five passes

Write $L_i=h^i(L_0)$, $I_i=[L_i,L_{i+1})$, with at least $L_5$ visible. A delayed shift $R_i$ fixes everything below $L_i$ and agrees with $h$ at and above $L_i$. For $i=1,2,3$ take an answer $W_i$ to $(R_i,h)$. On the free interval $I_i$ write $F_i=W_i\!\upharpoonright I_i$. In this section assume $F_i$ takes its values in $I_{i+1}$. This holds for the proposed construction.

For $x<L_i$, equation (1) forces $W_i(x)=R_i h(x)$. In particular $W_i=h^2$ on $I_{i-1}$ and $W_i=h$ below $L_{i-1}$. No assumption on how the answer is filled above $I_i$ will be needed. Put $D_i=F_i(L_i)$.

### A necessary inequality for any such patches

Let $C$ answer $(W_2,W_1)$ and let $E$ answer $(W_3,C)$. Substituting $L_0$ and $L_1$ gives

$$
C(L_1)=D_2,\qquad C(L_3)=F_2(D_1). \tag{2}
$$

The first equation uses $W_2(L_0)=L_1$ and $W_1(L_0)=L_2$. The second uses $W_2(L_1)=L_3$ and $W_1(L_1)=D_1$. Existence of $C$ implies $D_1>L_2$. For $x\in I_2$ the equations now give

$$
E(L_2)=F_3(D_2),\qquad
E(h^2(x))=W_3(C(x))<F_3(F_2(D_1)).
$$

In fact $W_3(L_1)=L_2$, $W_3(x)=h^2(x)$ on $I_2$, and $C(x)$ is strictly between the values in (2). These facts prove the following requirement, where $[u,v)$ denotes the actual ordinal interval.

$$
\boxed{
\operatorname{otp}[F_3(D_2),F_3(F_2(D_1)))
\ \ge\
\sup_{x\in I_2}\operatorname{otp}[L_2,h^2(x)).
} \tag{3}
$$

Indeed $E$ embeds each interval on the right into the one on the left. There is also a pointwise version. For each $x$ on the right the inequality with its individual order type is strict, since $E(h^2(x))$ itself must still fit below the upper endpoint. This last strictness is useful.

### Why the old rule cannot satisfy it

Suppose $h$ preserves ordinal addition on the relevant arguments and the filling rule on just $I_2,I_3$ is

$$
F_i(L_i+v)=D_i+h(v),\qquad i=2,3. \tag{4}
$$

As before, $h$ is defined also on the offsets before clipping. No special formula for $D_i$ is assumed. Write $D_1=L_2+t$ and $D_2=L_3+u$. Direct substitution gives

$$
F_3(F_2(D_1))
 =D_3+h(u+h(t))
 = F_3(D_2)+h^2(t).
$$

But $D_1\in I_2$ and
$$
W_3(D_1)=h^2(D_1)=L_4+h^2(t)\ \ge\ L_2+h^2(t).
$$

Hence monotonicity and strict increase of $E$ up to this visible value give

$$
E(W_3(D_1))\ \ge\ E(L_2)+h^2(t)
= F_3(F_2(D_1)),
$$

contradicting the strict inequality above. Here we used the elementary fact that an increasing ordinal map sends a displacement by $\xi$ to a displacement of at least $\xi$, proved by induction on $\xi$.

**Scope.** The obstruction is independent of the size of the gaps, of the choice of $C$ and $E$, and even of the first-move equations for $C,E$. Enlarging the two offsets cannot repair it. Neither the use of one fixed order of hugeness nor the use of the delayed shifts alone is ruled out. The prohibited combination is the specified behavior on the earlier blocks together with the shared additive increment in (4). A translated copy of $h$ on each inserted interval loses exactly the space needed for the next equation.

### An earlier obstruction for the explicit Cantor normal form example

This calculation is optional. It distinguishes the ZFC example of §4 of the previous note from a general embedding preserving addition. Now only $L_4$ need be visible. Keep (4) for $i=2$, the old rule $D_1=h(\mu+L_1)$ with $\mu=\sup h\,''L_1$, and $C$ as above. For $t<L_1$ the same substitutions on the first block give

$$
C(L_1+h(t))=D_2+h^3(t).
$$

Write $\nu=\sup h^3\,''L_1$. Then $C(L_2)\ge D_2+\nu$. If $Z$ answers $(C,h)$, we have $ZC=Ch$. The interval from $C(L_1)$ to $C(L_1+h(t))$ must fit between $C(L_2)$ and $C(L_3)$, strictly before the latter. Thus
$$
C(L_3)\ge D_2+\nu+\nu.
$$

For the exponent substitution in the previous note, $L_i$ are uncountable initial ordinals. The exponent map fixes values below $L_0$ and sends $L_r+v$ to $L_{r+1}+v$ on each block. For $j=1,3$ the powers $\omega^{L_0+v}$ for $v<L_1$ are cofinal in $L_1$, and their $h^j$-images have supremum $\omega^{L_j+L_1}$. Consequently $\mu=\omega^{L_1+L_1}$, $h^2(\mu)=\nu=\omega^{L_3+L_1}$ and $h(D_1)=\nu+L_3$. Since $L_2+D_1=D_1$ here, (2) gives $C(L_3)=D_2+\nu+L_3<D_2+\nu+\nu$. This rules out the pair $(C,h)$ already. The five-pass argument above has no need for this computation.


## 3. A replacement with fixed initial answers at every finite depth

**Theorem.** For every $k\ge1$, ordinary ZFC gives an ordinal interval below $\varepsilon_0$ and a fixed finite family $\mathcal A_k$ on it with the following properties.

1. The starter $h$ moves the least point and survives $k$ passes.
2. The family includes all delayed shifts $R_i$, $0\le i\le k$, and specified answers to all their ordered pairs.
3. For every $t$ there is a tower of depth $t$ from this same $\mathcal A_k$. In particular the answers that obstructed the last construction now admit further answers for every prescribed finite number of rounds.

The construction uses two disjoint ranges in each new block. The starter uses the earlier range. All the free intervals in the first answers use the later range. The separation lets us copy finite diagrams onto the **entire** ordinal interval without imposing two different prescriptions on the same target interval.

### The fixed ordinal maps

Start with $\lambda_0=\omega$, $\lambda_1=\omega^\omega$. Having chosen $\lambda_i,\lambda_{i+1}$, put $B_i=[\lambda_i,\lambda_{i+1})$. Assign two increasing maps $h_i,g_i$ on $B_i$, with all $h_i$ values first and all $g_i$ values second. Use the order of two consecutive copies of $B_i$, which has type $\lambda_{i+1}\cdot 2$. Write $\xi$ for a position in that order. Give its first point the value $\lambda_{i+1}$ and each $\xi>0$ the value

$$
\omega^{\lambda_{i+1}+\omega\cdot\xi+\omega}.
$$

Set $\lambda_{i+2}=\omega^{\lambda_{i+1}+\omega\cdot(\lambda_{i+1}\cdot2)+\omega}$. All assigned values lie in $B_{i+1}$. Each is additively indecomposable. Before every assigned value except the first there is room for arbitrarily many additively indecomposable cuts strictly above the supremum of **all** preceding values in this two-copy order. The same holds before the new endpoint. These statements follow from the final $+\omega$ in the exponents. All finitely many endpoints used for any $k$ are below $\varepsilon_0$.

Take $h$ equal to $h_i$ on $B_i$, and clip at the marker $\lambda_{k+1}$. Define the $R_i$ by fixing below $\lambda_i$ and using $h$ thereafter. Include the identity, also called $R_{k+1}$. For $i\le j$, answer $(R_i,R_j)$ by $R_{j+1}$. For $i>j$ use

$$
W_{ij}(x)=
\begin{cases}
R_i R_j(x)&x<\lambda_i,\\
g_i(x)&x\in B_i,\\
h(x)&x\ge\lambda_{i+1}.
\end{cases} \tag{5}
$$

The first piece lands below the new middle range. The last piece starts above it. On inputs $x\ge\lambda_i$, $R_i(x)=h(x)\ge\lambda_{i+1}$, so both prescribed composites give $h^2(x)$. Earlier inputs give the equation directly, and the first move is $\lambda_j$. These checks include clipping. Let $\mathcal A_k$ consist of precisely the indicated maps. The formulas through this point do not involve $t$.

### A finite diagram on a dense order

Use the rational construction in [the earlier comparison, §4](../laver-reversal-attempts/dd-versus-laver-tables.md), with the following extra first answers. Details are included to make clear what is fixed and what is allowed to vary.

On $Q=\mathbb Q_{\ge0}$ consider strictly increasing maps $A$ fixing everything below a rational first move $\alpha$ and strictly raising every point from $\alpha$ on. Require that
$$
\pi_A(y)=\min\{x:y\le A(x)\}
$$
always exists, that the fiber over each $x>\alpha$ has no least point, and that the displacement on the moved part of each bounded interval has a positive lower bound. Fibers have maxima $A(x)$.

Construct $H$ with $H(n)=n+1$ for every integer $n\ge0$. The fiber over 0 is $[0,1]$. Partition $(n,n+1]$ for $n\ge1$ into convex blocks without least points and with greatest points, indexed by $(n-1,n]$ in order. Such a partition exists by the countable dense order theorem, using the lexicographic sum of copies of $(0,1]\cap Q$. Send each index to its block maximum. On the first half of each unit interval the displacement is at least $1/2$ and on the second half it is bounded below by the excess of the midpoint image over the next integer. Thus the requirements hold. Use the rational delayed shifts of $H$ as well. They satisfy the same requirements by absorbing the gap at the new first move into its fiber.

For each $i\ge1$, choose a rational $z_i$ strictly between $\sup_{x<i+1}H(x)$ and $i+2$, possible by the nontrivial last fiber. Choose an irrational $\rho_i$ strictly between $z_i$ and $i+2$. On $[i,i+1)\cap Q$ make an increasing $G_i$ with $G_i(i)=z_i$ by partitioning $(z_i,\rho_i)\cap Q$ into blocks as before indexed by $(i,i+1)\cap Q$. For $i>j$ use the rational analogue of (5) with $G_i$ in the middle.

These maps have the required fiber conditions. At $i$ the earlier part is a product of delayed shifts, whose rounding map is the reverse composite of their rounding maps. Its fiber at $i$ has no least point because $i>j$ and the rounding map of the left factor is onto. Raising the maximum at $i$ to $z_i$ preserves that fact. At $i+1$ the irrational lower cut $\rho_i$ gives a fiber with no least point. On the middle piece the displacement is at least $z_i-(i+1)>0$. Elsewhere the previous lower bounds apply. The whole $G_i$ range is above the $H$ range of the same block.

For completeness, if $A,B$ satisfy the conditions, put $\beta=d(B)$, $u=A(\beta)$. Fix inputs below $u$ and assign $u\mapsto A(B(\beta))$. For each $x>\beta$ partition the fiber of $\pi_B\pi_A$ over $x$ into convex blocks without least points and with greatest points, indexed by the fiber of $\pi_A$ over $x$. The target fiber has no least point by surjectivity of $\pi_A$ and the fiber condition for $B$. Send each index to the maximum of its block. This gives an answer $D$ with $D(A(x))=A(B(x))$. For displacement on $u<y\le R$, put $x=\pi_A(y)$, so $\beta<x\le y$. Let $\eta$ bound the displacement of $B$ from below on $[\beta,R]$. Pick $\max(\beta,x-\eta/2)<w<x$. Then
$$
D(y)>A(B(w))>A(x+\eta/2),\qquad y\le A(x).
$$
The increments over intervals of length $\eta/2$ have a positive common lower bound here, by using a finite grid of mesh $\eta/4$ and strict increase. The point $u$ has positive displacement too. This proves closure of the class under some choice of answers.

Now form $t$ rounds starting with the indicated rational family for $k$. Close 0 under all these finitely many maps, discarding values at least $k+1$. The resulting $X$ is finite, since there is a common positive displacement bound below the cutoff and idle steps can be removed. Every integer through $k$ belongs to $X$. All visible first moves belong to $X$ too, first by construction and then by (1). The clipped maps therefore restrict to a finite tower on $X$. Importantly, for every $1\le i<k$ all $G_i$ values on the points of $X$ in block $i$ are present, because the first family contains $W_{i0}$. Order the points as $x_0<\cdots<x_{s-1}$ and use $x_s=k+1$ for the marker.


## 4. The lifting argument

We will realize all the finite masks on $X$ by full ordinal functions, preserving composition and first moves. The lifts of $H$ and the specified first answers will be exactly the fixed ordinal functions from §3. The crucial freedom is that we can choose how to map **between consecutive cuts** and then define every longer move by composing these choices.

### Step 1. Place the cuts

Assign additively indecomposable ordinals $\sigma_p$ in the order of $x_p$, putting each integer $i$ at $\lambda_i$ including the marker. Write $J_p=[\sigma_p,\sigma_{p+1})$ for $p<s$.

For every finite edge $x_p\mapsto x_q$ of $H$ or $G_i$ with visible target, impose
$$
f(\sigma_p)=\sigma_q,\qquad
\sup f\,''J_p<\sigma_{q+1}, \tag{6}
$$
where $f=h_i$ or $g_i$ respectively on the source block. Also put $\sigma_q$ strictly above all cuts of the preceding block, as its position requires.

Process the blocks upwards. With the source block placed, every forced cut of the next block is known. The prescribed targets are distinct and in order, since $H$ and $G_i$ have disjoint successive ranges there, and the ordinal maps have the same property. The first target is already the required block start. Between consecutive forced targets place all the remaining cuts, if any, strictly above the supremum of images of the preceding source interval and below the next forced target. The spacing in §3 gives arbitrarily many such cuts, including when the last preceding source interval runs up to the end of its block. In block zero of the source only $H$ needs to be prescribed. In the first block one chooses any missing cuts strictly between its endpoints before processing the next block. At the very end use the same spacing below the endpoint. This proves (6).

### Step 2. Factor the prescribed maps through adjacent intervals

Identify $J_p$ with its order type $\Delta_p=\sigma_{p+1}$ by $z\mapsto\sigma_p+z$. This works because the right endpoint is a strictly larger additively indecomposable ordinal. All coordinates are indexed from zero.

Construct strictly increasing maps $P_{q-1,q}:\Delta_{q-1}\to\Delta_q$ fixing coordinate zero, in order of increasing $q$ from 1 through $s-1$. Write $P_{p,q}$ for their consecutive composite and $P_{p,p}$ for the identity. For a prescribed edge $(p,q,f)$ we require
$$
\sigma_q+P_{p,q}(z)=f(\sigma_p+z)\qquad (z<\Delta_p). \tag{7}
$$

At stage $q$ there is **at most one** prescription ending there. Without one, use ordinary inclusion. With one, $p<q$ and $P_{p,q-1}$ is already defined. On its image prescribe $P_{q-1,q}$ to take exactly the target coordinates in (7). Zero goes to zero. Every later prescribed value in coordinates is simply $f(\sigma_p+z)$, since it is additively indecomposable and greater than $\sigma_q$. Its value is strictly above the supremum of all preceding prescribed values and is greater than the entire source length $\Delta_{q-1}=\sigma_q$.

Consequently every gap before a later prescription can be filled increasingly. The target gap ends at an additively indecomposable ordinal exceeding the source length, and the lower endpoint is strictly below it. The final unprescribed tail fits by the strict supremum bound in (6) and indecomposability of $\sigma_{q+1}$. No compatibility with earlier prescriptions is lost because the new adjacent map has never been used before. This completes the recursion.

### Step 3. Lift every mask at once

For any finite mask $a$ on the indices of $X$ define
$$
\widehat a(\sigma_p+z)=
\begin{cases}
\sigma_{a(p)}+P_{p,a(p)}(z)& a(p)<s,\\
\lambda_{k+1}&a(p)=s .
\end{cases}
$$
Fix the marker. This is increasing up to saturation. It fixes a whole interval when its index is fixed, and otherwise moves that interval into the indicated later interval or to the marker. Thus

$$
d(\widehat a)=\sigma_{d(a)},\qquad
\widehat a(\sigma_p)=\sigma_{a(p)},\qquad
\widehat{ab}=\widehat a\,\widehat b .
$$

The last identity uses $P_{b(p),a(b(p))}P_{p,b(p)}=P_{p,a(b(p))}$ when visible. Saturation agrees as well. These three identities preserve (1) exactly.

By (7), the lift of $H$ is $h$ on every interval, including saturation on the last block. Its delayed shifts lift to the specified $R_i$. The lifts of the first answers agree on the middle blocks by (7) for $G_i$, below by the product formula, and above by the formula for $h$. The unrestricted later answers lift along with everything else. This proves the theorem. $\square$

## 5. An exact reduction for the original DD

Leave the additional shifts and patches optional. For this equivalence use the fixed starter of §3 with **marker $\lambda_k+1$**, so that $\lambda_k$ itself is the last visible point. The tower theorem holds with this marker too by clipping. Then the following are equivalent for each $k\ge1$.

1. $\mathrm{DD}(k)$.
2. This particular $h$ belongs to a finite complete family on the entire interval with that marker.
3. This $h$ belongs to a complete family there with only finitely many distinct visible first moves.

**From 1 to 2.** Let $H$ be a witness on a finite board. Clip just above $H^k(0)$, so this is the last visible position. The orbit divides the indices into blocks. By strict increase $H$ sends each block into the next, except that images near the top may saturate. Put the orbit points at $\lambda_0,\ldots,\lambda_k$ as in §4, using only the $H$ prescriptions. The last finite block consists of a single point.

To check the last interval carefully, let $r$ be the first input index whose image under $H$ saturates. Then $H^{k-1}(0)<r\le H^k(0)$. With all cuts through $\lambda_k$ placed, take a temporary marker $\Gamma=h(\sigma_r)$ using the **unclipped** ordinal starter. This lies strictly above $\lambda_k$ and at most at $\lambda_{k+1}$. The supremum of images from the preceding interval is strictly below $\Gamma$ by construction. All inputs from $\sigma_r$ onward saturate at $\Gamma$, exactly as required. The temporary marker is additively indecomposable, so the entire factorization proof of §4 works. Now clip the resulting complete family to the fixed marker $\lambda_k+1\le\Gamma$. This retains all $k$ passes.

**From 2 to 3** is immediate. **From 3 to 1**, keep just the first moves and the marker. This set is invariant under all the actions by (1), and the starter orbit through its $k$th iterate is included. Restriction preserves each first move, and renumbering gives a finite complete board. There are only finitely many distinct actions on a finite set. $\square$


## 6. It suffices to control one kind of first move

Here is a stronger extraction result that does not require ranks on labels. In particular it applies to the finite-test approach in [§6 of the previous note](DD-fixed-hugeness.md) if one can thin its witnesses with the stated control.

Let $o$ be the least point, $s$ the marker, and $h$ a starter with $y=h(o)>o$ visible. For an arbitrary family $\mathcal B$ containing $h$ put
$$
J_y=\{a(y): a\in\mathcal B,\ d(a)=y,\ a(y)<s\}.
$$
This counts **only the possible first images of maps starting exactly at $y$**. There is no restriction on how many maps realize an image, on what they do further up, or on how many other first moves occur elsewhere in the family.

**One-point extraction theorem.** Suppose $|J_y|=m<\infty$. For each $a,b\in\mathcal B$ and each finite test set $T$, suppose there is a $c\in\mathcal B$ such that
$$
d(c)=a(d(b)),\qquad c(a(x))=a(b(x))\quad(x\in T). \tag{8}
$$
Then there is a complete finite board of width at most $m+2$ retaining every visible pass of $h$. It even suffices to have (8) for sets of size at most $m+2$.

**Proof.** Adjoin the identity if necessary. Let
$$
U=\{a\in\mathcal B:d(a)\ge y\},\qquad
X=\{o,y,s\}\cup J_y.
$$
The points of $X$ other than $o,s$ are exactly the visible values $a(y)$ for $a\in U$.

**Step 1. All maps in $U$ preserve $X$.** It suffices to show $a(b(y))\in X$ for $a,b\in U$. Test $(a,b)$ at $y$, giving $c\in U$ with $a(b(y))=c(a(y))$. If $a(y)=y$ this is $c(y)$. Otherwise $d(c)=a(d(b))\ge a(y)>y$, so $c(y)=y$. Test $(c,a)$ at $y$ to obtain $e\in U$ with
$$
a(b(y))=c(a(y))=e(c(y))=e(y).
$$
The argument includes saturation, since the marker is in $X$. This two-step calculation absorbs a product at a single input without adjoining arbitrary products to the family.

**Step 2. Bring back the starter and the other bottom moves.** Retain each $b$ with $d(b)=o$ and $b(o)\in X$. Such a $b$ has $b(o)\ge y$. Test $(b,h)$ at $o$. The answer $c$ has $d(c)=b(o)\ge y$, so Step 1 gives
$$
b(y)=c(b(o))\in X.
$$
Next, for any $a\in U$, test $(b,a)$ at $y$. The answer $v$ has $d(v)=b(d(a))\ge y$. Hence $b(a(y))=v(b(y))\in X$. This proves invariance of $X$ under all the retained bottom moves, including $h$.

**Step 3. Keep the answer inside the restriction.** Retain just the maps with $d(a)\in X$ and $a(o)\in X$. These are covered by the preceding two steps. For two such maps $a,b$, test on the one finite set $X\setminus\{s\}$. The answer satisfies $d(c)=a(d(b))\in X$. If $a(o)=o$, the test at $o$ gives $c(o)=a(b(o))\in X$. Otherwise $d(c)\ge a(o)>o$, so $c(o)=o$. Thus $c$ is retained as well.

All retained maps preserve $X$ and their first moves are present there. Restrict, remove duplicates and renumber. The tests now give the full equations, including the automatic one at the marker. The width is $m+2$ and the starter orbit is unchanged through saturation. $\square$

### A finite-depth version

Suppose the starter is in the first family of a depth-$t$ tower and the **last** family has $|J_y|=m$. Then
$$
\boxed{t\ \ge\ 2^{m+3}-4+3(m+1)
\quad\Longrightarrow\quad \mathrm{DD}(k)\text{ at width at most }m+2.}
$$
Here $k$ can be any visible starter length. One can clip just above the last required pass before counting $J_y$. This changes the quantity counted in [the earlier tower bound, §5](../laver-reversal-attempts/dd-versus-laver-tables.md). We count a single kind of image and allow three additional stages per constant stretch.

**Proof.** Adjoin the identity throughout. The sets $J_y$ are nested. Consider a stretch of $p$ successive stages with the same set, of cardinality $b$, and use the same $X$ throughout that stretch. At each stage with at least three further stages in the stretch, the maps retained by the criterion in Step 3 preserve $X$. In Step 1 both $a$ and the witness $b'$ for a point $b'(y)$ may be taken at the current stage, and at most two further stages are used. In Step 2 the newly produced member of $U$ may be one stage later, so applying Step 1 to it costs at most three further stages in total. The same image witnesses for $X$ are still available there.

We now have $p-3$ usable stages if $p\ge4$. Their restricted families are nested, contain the starter, and answer all pairs from one usable stage at the next usable stage by Step 3. There are at most $2^{b+2}$ possible masks on the visible part of $X$. Two consecutive equal families would prove the conclusion. Without that outcome we must have $p\le2^{b+2}+3$. Sum over $b=0,\ldots,m$. The sum is $2^{m+3}-4+3(m+1)$, whereas there are $t+1$ stages. This proves the claim. $\square$

Thus even a sequence of arbitrarily deep towers where $|J_y|$ grows more slowly than $\log_2 t$, for example $|J_y|\le\frac12\log_2 t$ for arbitrarily large $t$, would suffice at fixed $k$. Producing such towers uniformly in $k$ remains open here.

### Consequences for the upper bound

* Use the fixed starter of §5 with $o=\lambda_0$ and $y=\lambda_1$. The existence of a family satisfying (8) with finite $J_{\lambda_1}$ is equivalent to $\mathrm{DD}(k)$. The forward direction is the theorem. For the reverse direction use the finite complete family constructed in §5.
* For the existence of DD at all $k$, it would suffice to produce finite-test families with arbitrarily long starter orbits and **one** point early on each orbit at which the analogous image set is finite. Indeed for a fixed $i$ form a delayed starter at $h^i(o)$ by successive tests of $(h,R_j)$ on the finite orbit, beginning with $R_0=h$. The resulting $R_i$ has the correct first move and shifts the remaining visible orbit by one step. Maps fixing below $h^i(o)$ are closed under finite tests among themselves. Restrict to the tail and apply the theorem at $h^{i+1}(o)$, retaining $k-i$ passes. It is enough that these remaining lengths be unbounded.
* The additive contradiction of §2 already uses just two inputs in each of its last two challenges. For $C$ use $L_0,L_1$, and for $E$ use $L_1,D_1$. No choice of new answers depending on longer and longer test lists can repair that construction.

Each finite tower has a finite count automatically. The missing result is a bound across depths, or a single family satisfying the finite tests with finite $J_y$. In the latter case the theorem dispenses with a global rank and permits different answers on different finite lists.

## 7. What is still open

The fixed families of §3 give
$$
\forall k\ \exists\mathcal A_k\ \forall t\ \exists\text{ a tower of depth }t\text{ from }\mathcal A_k
$$
on one specified well-order per $k$. The cuts and the adjacent maps used to witness the last existential quantifier can vary with $t$. The construction does not even assert one infinite nested tower on the ordinals. Such a tower by itself would still need a finiteness argument.

For the strength question the target is now §6 with marker $\lambda_k+1$. It is enough to produce, from a weaker theory, a finite-test family for the fixed starter with finite $J_{\lambda_1}$. There is no need to keep the chosen delayed shifts or the disjoint fillings in that argument. Condition (3) in §2 remains a test for any approach that does keep the indicated block structure.

The unresolved point is control of $|J_{\lambda_1}|$ as the depth grows. The lifting proof preserves the count from its finite input before any additional clipping. It gives no uniform bound on it. In particular these results do not prove $\mathrm{ZFC}+H(2)\vdash\mathrm{DD}$ or separate DD from the Laver period principle.

