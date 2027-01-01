> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-stretched-probes/README.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped; remark on how the checker was run cut. Not peer reviewed.

# How far can reselection improve a one-step witness?

28 December 2026 · Finite paper proofs over PA · [Walk criterion][W] · [Checks](blocks.py)

**Theorem.** For every $k\ge4$, given any witness to $W_1(k)$ one can construct a finite algebra with $k$ marked pairs satisfying all of $W_1(k)$ in which

1. no choice of row labels satisfies $W_2$ on those pairs, and
2. no choice of row labels **or of any of the auxiliary probes** satisfies $W_3$ on those $k$ marks.

In fact the first assertion only needs the probe just after the third mark to remain fixed. Every marked triple is present. A further consequence is that even starting with F, via $F(2k)\Rightarrow W_1(k)$, one can manufacture a one-step example with these obstructions.

These are statements about repairing a given table. The implications $W_1\Rightarrow W_2$ and $W_1\Rightarrow F$ for existence of arbitrarily large witnesses remain open here. A proof can still pass to different marks, including subsets, or change the table. The proof below is uniform in the input instance. It does not require a prior unconditional construction of $W_1(k)$.

## 1. Notation and the two short walks

In a finite nonempty algebra require
$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z),
$$
and require $x\preceq y$ iff $L_x^3(y)=e$ to be a total preorder, where $L_x(y)=x*y$. Write $\delta$ for the quotient level, $\infty=\delta e$ and $x(\delta y)=\delta(x*y)$. A row $x:a\to b\to f$ starts at $a$ and sends $a$ to $b$, $b$ to $f$. Call $b=b_x$ its middle and $f=f_x$ its endpoint.

We use [the elementary action laws][W]. Rows are extensive and strictly increasing until saturation at infinity. They fix precisely the ordinary levels below their start. Left multiplication transports trajectories, since
$$
                         (x*y)(x(i))=x(y(i)).
$$
For every level $j$ choose a root $P_j$ with that start and $P_j*P_j=e$, using $P_\infty=e$. Left multiplication $R_j$ by this root is an idempotent endomorphism acting on levels as the cut at $j$. On a label starting below $j$ it replaces outputs at or above $j$ by infinity. For a proper label $z$ fixed by $R_j$ one has $z*P_j=e$ and
$$
                       R_j(z*w)=z*w.                              \tag{1}
$$
Indeed the action of $z$ commutes with the cut, so it kills the predecessor of an ordinary $j$ and therefore $j$. Now $R_j(z*w)=z*(P_j*w)=(z*P_j)*(z*w)$. The assertion at infinity is immediate.

Choose $k$ pairs of ordinary levels $m_0<s_0<\cdots<m_{k-1}<s_{k-1}$. The $m_i$ are marks and both members of each pair are probes. Write $s(f)$ for the probe after the mark $f$. For each increasing marked triple choose one row $g$ satisfying $R_{s(f_g)}g=g$.

For a mark $d$ which occurs as an endpoint, start a walk at $P_d$. A step with letter $g$ is
$$
       u\longmapsto u*g \qquad
       \text{when } u(b_g)<\infty,\quad u(s(f_g))=\infty .
$$
At any state $u$ read $u(p)$ on any probe $p$ when $u(p)<d$. In $W_l$ require $x(u(p))<s(d)$ for every row $x$ ending at $d$ and every reading through depth $l$, including depth zero. As proved in [the walk criterion §§3–4][W], allowing every finite walk is equivalent to F on taking universal closures.

Two observations will be used repeatedly.

* $W_1$ says exactly that each $x$ ending at $d$ passes this bound on every probe below $d$ and every first image $y(p)<d$ of a probe by a chosen row. Indeed if $b_y\ge d$ such an image is fixed. If $s(f_y)<d$, the image is bounded by the probe $s(f_y)$. All other cases are legal first steps.
* On a legal walk the state after a nonempty word is $R_d$ applied to the left-associated product of the letters. Every noninitial state is ordinary, fixed by $R_d$, so this follows from (1). Its readings are precisely those raw outputs below $d$.

## 2. Replacing each level by a finite block

This construction supplies the extra probes and controls the actions of **all** possible replacement labels on them. In particular it must preserve left distributivity on raw labels.

Let $T$ be any algebra as in §1, with ordinary levels $0,\ldots,n-1$. Fix $M\ge1$. Replace each ordinary level $i$ by a lexicographic block
$$
                           i_0,\ldots,i_{M-1}
$$
and retain one top. For a level $t$ in the new chain let $j(t)$ be the first old level $j$ with $j_0\ge t$, identifying $\infty_0$ with infinity. Write $\widehat x(i_r)=x(i)_r$ with all offsets at infinity read as infinity. The lifted maps are extensive, strictly increasing before saturation and satisfy
$$
                 \widehat{x*y}\,\widehat x=\widehat x\,\widehat y . \tag{2}
$$

**Labels.** Use $[e,t]$ for the new root at $t$, with identity $E=[e,\infty]$. Also allow $[x,t]$ when $x\ne e$ and $(\delta x)_0<t$. Normalize this second kind by replacing $x$ by $R_{j(t)}x$. Thus brackets denote normalized pairs. The two kinds have starts $t$ and $(\delta x)_0$, respectively. In either case the proposed action is $\widehat x$ clipped at $t$, which means replacing every output at or above $t$ by infinity.

**Product.** For $X=[x,t]$, $Y=[y,s]$ with proposed start $\partial Y$, set
$$
 X*Y=
 \begin{cases}
 E & \widehat x(\partial Y)\ge t,\\
 [x*y,\min(t,\widehat x(s))] & \widehat x(\partial Y)<t .
 \end{cases}                                                     \tag{3}
$$
In the second line, if $y=e$ this is the root at $\widehat x(s)$. Otherwise the raw product is proper and its start is strictly below the new cap. The start of (3) is therefore the proposed action of $X$ on $\partial Y$.

**Independence of normalization.** Formula (3) may be computed with unnormalized representatives. Changing the left representative preserves all comparisons and capped values, since the action before $t$ is unchanged. At the resulting cap $v\le t$ the products agree because $R_{j(v)}R_{j(t)}=R_{j(v)}$ and $R_{j(v)}$ is an endomorphism. For a change on the right, use
$$
                  x*(R_{j(s)}y)=(x*P_{j(s)})*(x*y).
$$
The left factor on the right starts at $x(j(s))\ge j(v)$, since $v\le\widehat x(s)$. It vanishes under $R_{j(v)}$. This proves the assertion for the proper labels. The special root representatives have no normalization choice. The cut absorption used here follows by applying the smaller cut to the larger root.

**Left distributivity.** Write $Z=[z,r]$. The identity laws follow directly from (3). If $X*Z=E$ then $X*(Y*Z)=E$ by extensivity. Suppose $X*Z\ne E$.

If $X*Y=E$ then $\partial Z<\partial Y$, so $Y$ fixes the start of $Z$. First consider $X=[e,t]$ and $y\ne e$. Here $(\delta y)_0\ge t$. The left cap is $\min(t,s,\widehat y(r))=\min(t,r)$, since $s> (\delta y)_0$ and $\widehat y$ fixes below $t$. At this cap the factor $y$ in $y*z$ vanishes on normalization, giving precisely $X*Z$. If $Z$ is a root the raw product is already $e$ and only the cap matters.

In every other case take normalized $x$. We have $x*y=e$, immediately for $y=e$, and otherwise because $x\ne e$ is normalized and the raw image of $\delta y$ is at or above $j(t)$, hence is infinity. Then $x*y=e$ gives $x*(y*z)=x*z$ and $\widehat x\,\widehat y=\widehat x$ by (2). As $\widehat x(s)\ge t$, the output cap is $\min(t,\widehat x(r))$ as desired.

Finally suppose both $X*Y$ and $X*Z$ survive. Put $q=\partial Z$. The left side survives exactly if
$$
             \widehat y(q)<s,\qquad \widehat x(\widehat y(q))<t .
$$
By (2) the right side survives exactly if $\widehat x(\widehat y(q))<\min(t,\widehat x(s))$. These conditions are equivalent by strict increase before saturation. On survival the raw labels agree by the old distributive law. The left cap is
$$
                 \min(t,\widehat x(s),\widehat x(\widehat y(r))).
$$
The right cap is $\min(t,\widehat x(s),\widehat{x*y}(\min(t,\widehat x(r))))$, the same value by extensivity and (2). Independence of normalization justifies using raw representatives throughout this case.

**Cube test.** A root acts by a cut. For a proper label the third iterate sends every level at or above its start to infinity by the old cube test, and it fixes every level strictly below its start. Only $E$ starts at infinity. Thus the relation defined by the new cube test is exactly comparison of the proposed starts. This completes the finite construction.

Two consequences are useful. Every genuine triple in the new table has all three entries at offset zero. For a proper normalized $X=[x,t]$ the action on block starts is exactly $X(i_0)=x(i)_0$, with infinity allowed, since normalization kills every old output at or above $j(t)$. Also, on any surviving block entry the old row gives the block index and the offset is unchanged.

## 3. One minimum controls every possible reselection

Fix an input $W_1(k)$ in $T$ and write its marks as $m_0=a,m_1=b,m_2=c,m_3=d,\ldots$. In $T$ consider **all** choices of one row per marked triple and auxiliary ordinary levels $p_j$ for $3\le j<k$ with
$$
              m_j\le p_j<m_{j+1},
$$
where $m_k=\infty$. Use the old probe set $B_0$ consisting of the marks and these $p_j$. Require only the following weak tests. For each $j\ge3$ and chosen $x$ ending at $m_j$,
$$
            x(v)\le p_j
 \quad\text{if } v<m_j \text{ is in } B_0
       \text{ or is } y(z)\text{ for a chosen }y,\ z\in B_0 .       \tag{4}
$$
There is no clipping requirement here. The input rows with $p_j=s_j$ qualify by §1.

For such a choice measure the quantity
$$
        \max\{g(b):g\text{ is chosen for }(a,c,f),\
                         f\ge d,\ g(b)<d\}.                      \tag{5}
$$
The row ending at $d$ contributes by strict increase, so the maximum is strictly between $c$ and $d$. Minimize (5) over all choices satisfying (4), including all the $p_j$. Denote the minimum by $q$, and fix an attaining choice. Write $h:a\to b\to c$ and $x:b\to c\to d$ for its two consecutive rows. Since $q$ itself is a first image, (4) gives $x(q)\le p_3$.

The point of minimizing the **maximum** is that a row ending later than $d$ might also take $b$ into the gap $(c,d)$. We must protect those first images now and must allow every possible replacement of all those rows later.

## 4. Constructing the new one-step witness

Take blocks of size $M=k+2$. Put the new marks at $(m_i)_0$. Use the following probes immediately after them in the list of pairs:
$$
 S_0=a_2,\qquad S_1=b_1,\qquad S_2=c_3,\qquad
 S_j=(p_j)_{j+1}\quad(3\le j<k).
$$
An old row $y$ ending at $m_j$ is represented by $[y,S_j]$ with one exception. Replace the row for $(b,c,d)$ by
$$
                     X=[x,(x(q))_2].                             \tag{6}
$$
Its cap lies above $d_0$ and below $S_3$ because $d<x(q)\le p_3$. In particular
$$
               X(q_1)<S_3,\qquad X(i)=\infty\quad(i\ge q_2).
                                                                    \tag{7}
$$
Both assertions follow from the offset rule and strict increase. All trajectories remain correct. Every chosen row is fixed by the cut at its assigned probe by (3), including the row with the shorter cap.

Let $H$ be generated by these chosen labels, the probe roots $[e,t]$ and $E$. Its levels are the corresponding subchain, since the cube test is equational. The following calculations may be performed in the larger block algebra.

**One-step tests at $c_0$.** Below $c_0$ the probes are $a_0,a_2,b_0,b_1$. The largest additional first image there is $b_2$, obtained from $a_2$ under the lifted $h$. Indeed moving rows with middle at least $c_0$ cannot produce a moved value below $c_0$, while a row with middle $b_0$ reaches its endpoint on $b_0$. The lifted $h$ sends $b_2$ to $c_2<c_3$.

**One-step tests at $d_0$.** All probes and first images below $d_0$ are at most $q_1$. The lifted $h$ is capped at $c_3$. For the remaining rows any moved output below $d_0$ comes from a probe strictly below their middle, and their middle must be $b_0$ or $c_0$. With middle $b_0$ the moved outputs there are at most $b_2$. With middle $c_0$ and start $b_0$ they are at most $c_1$. With middle $c_0$ and start $a_0$ the only further possibilities are $g(b)_0$ and $g(b)_1$ for the rows of (5). This proves the bound and handles $X$ by (7).

**All remaining tests.** Consider an ordinary lifted row with cap $S_j$, $j\ge3$, apart from $X$. An input below $(m_j)_0$ that is a probe or a first image of one projects to an input in (4). Indeed the probe projects to a member of $B_0$, and a surviving image has the old row's output as its block index. Its offset is strictly less than $j+1$ because every earlier probe has smaller offset and the maps preserve offsets on surviving values. Thus (4) gives a strict bound by $(p_j)_{j+1}$. This verifies $W_1$ on the entire list.

## 5. Why every repair on these marks fails

There are two facts about the generated subalgebra $H$.

**The first gap.** Below $b_0$, the only ordinary levels in $H$ are $a_0,a_2$. To see this, cut at $b_0$. All generators become roots, including possibly $E$, since every proper triple generator has first image at least $b_0$. A product of roots is a root at the level of the right operand or at infinity. Both stated levels occur from the probe roots.

**Rigidity.** Every row $V:b_0\to c_0\to d_0$ in $H$ kills the whole interval $[q_2,d_0)$. This is the first-four argument from [§2 of the previous note][W], repeated here because arbitrary replacements matter. Trace a term for $V$ to its rightmost generator. It transports the generator's trajectory by a word $D$ of left translations. The three entries of the original trajectory are ordinary and at most the target entries, so it is a triple generator on the first four marks. If its endpoint is $d_0$, $D$ fixes through $d_0$, leaving only $X$ as origin. By (7) and transport the required killing follows.

The other possible origin is the row on $(a_0,b_0,c_0)$. A word sending this triple to $(b_0,c_0,d_0)$ must at some first step move $a_0$. That factor starts at $a_0$. Its first image is at least $b_0$ and its second at least $c_0$ by tracing its own rightmost generator, allowing infinity. Since previous steps cannot decrease any input, the required final values force the factor to send $a_0$ to $b_0$ and $b_0$ to $c_0$. Then it kills $c_0$ by the cube test. This is impossible.

### Projecting an arbitrary proposed repair

Suppose some selection on these same marks passes $W_1$ in $H$, with any allowable new probes $S'_i$ and any allowed roots. Project the chosen rows to their normalized old components in $T$. Each is a proper old label with the required trajectory. Project $S'_j$ to its block index $p'_j$ for $j\ge3$. These indices satisfy the weak inequalities in §3.

We verify (4). For a probe projecting to $z$ and a chosen old component $y$, suppose $y(z)<m_j$. Then $z$ is strictly below the endpoint of $y$, since the row kills its endpoint and everything higher. The lifted probe is therefore below the associated new endpoint. Its image survives by the zero-step test at that endpoint, and projects to $y(z)$. Thus whenever (4) needs a first image, there is a genuine new first image below $(m_j)_0$. For direct probes use the probes themselves. Applying the proposed one-step tests to either input and projecting the result proves (4). This argument uses only the probes at block starts and the probes $S'_j$ for $j\ge3$.

Consequently some proposed row $G$ on $(a_0,c_0,f_0)$, $f\ge d$, has old component $g$ with
$$
                         q\le z=g(b)<d .                           \tag{8}
$$
Otherwise the projected array would improve the minimum (5). Let $J$ be the proposed row on $(a_0,b_0,c_0)$ and $V$ the proposed row on $(b_0,c_0,d_0)$. Use the walk at $d_0$. The first two letters $G,J$ are legal. Indeed the first state sends $b_0$ to $z_0<d_0$ by (8) and kills every input at or above $c_0$ because $G(c_0)=f_0\ge d_0$. These are the two required tests since $J$ has middle $b_0$ and assigned probe above $c_0$. The exact point of first saturation need not be $c_0$ when $f>d$.

### Two steps with the third probe fixed

Suppose $S'_2=c_3$. The product identity and the offsets give
$$
         (G*J)(c_3)=(G*J)(G(a_3))=G(J(a_3))=G(b_3)=z_3 .
$$
The calculation can use $a_3$ in the ambient block algebra even when absent in $H$. Every displayed ordinary output is below the relevant cap since it is in a block strictly below the row's endpoint. The actual input $c_3$ is a probe of $H$. The reading $z_3$ is below $d_0$ and is killed by $V$ by rigidity. This rules out $W_2$ even if all the other auxiliary probes change.

### Three steps with all probes free

By the first gap $S'_0=a_2$. Put $U=G*J$, which starts at $G(a_0)=c_0$. We have $U(c_0)=z_0<d_0$. Thus $G$ is legal again at the state $R_{d_0}U$, since its middle is $c_0$ and its assigned probe is above $d_0$. Now
$$
 \begin{aligned}
       (U*G)(a_2)&=(U*G)(U(a_2))=U(G(a_2))\\
                  &=G(J(a_2))=G(b_2)=z_2 .
 \end{aligned}
$$
The reading lies in $[q_2,d_0)$, where $V$ kills it. This rules out $W_3$ on the marked list with arbitrary replacement probes and finishes the proof.

Every optimization above is a bounded search over lists in the input table. Term provenance can use finite closure stages and the block expansion is explicit. No infinitary selection or reflection arguments enter the proof.

## 6. An equivalent existence test and the remaining gap

There is a positive byproduct. For $k\ge4$, existence of the weak data (4) in some finite algebra is equivalent to $W_1(k)$ over PA. The forward direction is §4, using a minimizing choice. The reverse direction is the initial choice in §3. The new formulation has no clipping requirement, allows weak upper bounds and needs auxiliary levels only from the fourth mark on.

In particular $W_1(4)$ is equivalent to asking for four ordinary levels $a<b<c<d$ and rows
$$
 h:a\to b\to c,\quad A:a\to b\to d,\quad
 G:a\to c\to d,\quad X:b\to c\to d
$$
such that $A,G,X$ all have ordinary values at $G(b)$. Indeed $G(b)$ is the largest mark or first image of a mark below $d$. Take $p_3$ to be the maximum of the three outputs and $d$. Adding this probe cannot give a new input below $d$ by extensivity. This also shows exactly what a small unconditional seed for the theorem must supply.

The obstruction is tied to the initial marks. For a proof of the universal implication I would allow discarding marks from the outset. The first question is whether the two-step configuration with $G,J$ above can persist at arbitrarily many **separated** quadruples in a complete one-step array, even when the choices can be made again on a subset. The first-gap and rigidity arguments use the absence of earlier generators. They do not answer that question.

## 7. Computational checks and limitations

Run the accompanying [blocks.py](blocks.py) with Python 3 and assertions enabled. It tests all instances of left distributivity, the identity laws, the action on levels and the cube relation on three block extensions.

| Original labels | Block length | Extended labels |
|---:|---:|---:|
| 8 | 3 | 43 |
| 9 | 4 | 81 |
| 31 | 3 | 184 |

It also checks a **partial family** in a 681-label subalgebra obtained from the size-128 classical table, using old rows $121,3,2$ and block length five. The marks are $0,5,10,20$ in ambient numbering. Use the three trajectories $(0,5,10),(0,10,20),(5,10,20)$ and probes $2,6,S_2,34$ after the respective marks. This check omits the fourth required trajectory $(0,5,20)$. The largest readings at 20 are

| $S_2$ | Zero steps | Through one | Through two | Through three |
|---:|---:|---:|---:|---:|
| 13 | 13 | 16 | 18 | 18 |
| 15 | 15 | 16 | 16 | 17 |

The row at 5 accepts through 16 and kills 17 and 18. Both probes work at one step. Moving the probe from 13 to 15 permits depth two for these rows. Depth three fails either way. All $3\cdot28\cdot26=2184$ possible choices of labels for these three trajectories give the forced readings 18 at probe 13 and 17 in the third-step calculation at probe 2. The checker also verifies the table laws on the 681 labels.

These are tests of the block construction and the local mechanism. The complete-family assertion is the paper transformation of §§3–5. The checks do not give an unconditional complete four-mark seed, a verification of the general proof in Lean or a separation of the universal principles.

[W]: ../compatible-rows/README.md
