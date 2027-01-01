> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower-3/README.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 7 links remapped. Not peer reviewed.

# Crossing triples force long right tests or extra levels

26 December 2026 · [P][P] · [Earlier decoder][L] · [Five-mark example][five] · [Check](check.py) · [How crossings transfer hidden labels](copies.md)

A test on a label $a$ multiplies it on the right successively by $y_1,\ldots,y_l$ and reads the **level** of the result. Its length is $l$. A pair has depth $l$ if this is the first length at which some test distinguishes it. All tests in the main theorem allow **every argument in the original algebra**. The pairs we produce are distinguishable.

Put $W_2=2$, $W_{j+1}=1+2^{W_j-1}$. For $k\ge4$ marks write $n=W_{k-1}-1$. The [doubling bound][G] for the number $N$ of levels below the identity is $W_k=1+2^n$.

**Theorem.** Every witness to $P(k)$ has the following properties.

1. If $N=1+2^n$, some pair has depth **exactly $n$**. For four, five, six and seven marks this gives depths $2,4,16,65536$. Larger depths may also occur. In the [five-mark example][tests] the maximum is 5.
2. Fix $2\le m\le n-2$. Either some pair has depth **exactly $m+1$**, or
   $$
   N\ \ge\ 1+2^n+2^{n-m-2}.
   $$
   More precisely the second alternative requires $2^{n-m-2}$ disjoint gaps of the construction below with an actual internal movement. Adding stationary points to the line does not supply these movements.
3. At arbitrary width, the changing-domain version of the test in [the previous note, §3][L] attains depth $n$. The earlier argument guaranteed a depth linear in $k$.

These are structural bounds. I have no unconditional unbounded-depth theorem for unrestricted tests, and no consistency or soundness lower bound. The width penalty in item 2 can be paid in principle. For example, at six marks, avoiding a pair of depth 4 costs at least 2,048 extra mobile positions above the 65,537-level bound.

## 1. Single labels for all the doubling steps

Use a finite left-distributive table with $e*x=x$, $x*e=e$, and a total preorder $a\le b$ defined by $L_a^3(b)=e$, where $L_a(y)=a*y$. Write $d(a)$ for its level. The last level $\infty$ consists of $e$. On levels write $a(i)$ for the action of $L_a$. Its visible outputs form its mask. It fixes levels below $d(a)$ and then strictly raises all inputs until saturation at $\infty$. Each word $F$ of left translations is an endomorphism acting on levels and $F L_a=L_{F(a)}F$. We use the [proof of these rules][rules]. Write $U_t$ for $L_v^3$ for a chosen $v$ of level $t$. It clips outputs below the cut $t$ for elements of level below $t$, meaning that outputs at or above $t$ are discarded. Take $U_\infty$ to be the identity.

Start with one witness to each consecutive marked triple. In their generated algebra $B$ with $e$, the first three marks are its bottom three levels, denoted $0,1,2$ locally. The [adjacency argument][rules] also shows that $B$ retains every marked triple. All inequalities involving ambient levels below refer to their actual order. Thus 0, 1 and 2 can have intervening levels outside $B$.

Let $c:0\to1\to2$ be the first generator. Recall the chain calculation from [Dougherty][D] and [the width proof][G]. A chain based at $a$ is a list of increasing points with a witness $a\to x\to y$ for each step $x,y$. To drop the base one mark from 1 to 0, start the new chain with $1,2$. For each old step $Q:1\to R\to S$, append the $Q$-image of the list so far, identifying the endpoint $R$ with the image of 1. This works by transport, since $Q$ fixes 0. A chain with $j$ steps gives one with $2^j$ steps. Starting with the last two marks as base and a single point, repeat the procedure down to 0. Write the final list as

$$
x_0=1,\quad x_1=2,\quad\ldots,\quad x_n=\text{last mark}.
$$

**Single-row lemma.** For each $1\le i<n$ there is a label $b_i$ of level 1 with $b_i(1)=x_i$, $b_i(2)=x_{i+1}$. It need not have $x_i$ as its second input.

Indeed at each doubling of a list of length $h$ in steps, the multiplier $Q$ gives $b_h=Q$. For $0<l<h$ put

$$
b_{h+l}=(Q*b_l)*Q.
$$

Here $Q*b_l$ starts at $x_h>2$ and fixes 1 and 2. Its action on $Q(1),Q(2)$ gives $Q(x_l),Q(x_{l+1})$, exactly the required entries. The first doubling has no inner indices. This proves the assertion at all scales.

This is the use of **crossing**. The new row $b_i*c$ starts at 0 and sends $0\to x_i\to x_{i+1}$. It must act through the input $x_i$, already high above its own level. A construction in which lower labels kill the entire upper table, such as the [elementary action construction][tail], cannot provide this transition across its dividing cut.

For $1\le i<n$ form

$$
u_i=U_{x_{i+1}}(b_i),\qquad w_i=u_i*c.
$$

In $B$, $u_i$ has mask $(0,x_i)$. Since $u_i$ kills the cut multiplier, distributivity gives $w_i=U_{x_{i+1}}(b_i*c)$. Hence $w_i$ lists an increasing copy of the whole interval $[0,x_i)$ in $[x_i,x_{i+1})$, taking 0 to $x_i$ and saturating at $x_i$.

## 2. Disjoint slots on the ambient line

For $S\subseteq\{1,\ldots,n-1\}$ let $F_S$ compose $L_{w_i}$ for $i\in S$, with **smaller indices applied first**. Include the empty word. Each pair

$$
P_S=F_S(0),\qquad Q_S=F_S(1)
$$

is visible. All $2^{n-1}$ pairs are strictly ordered disjointly before $x_n$. Indeed when adjoining index $i$ to the available indices, the old pairs are below $x_i$ and the new block is their increasing image in $[x_i,x_{i+1})$. This gives $2^n$ ordinary points plus $x_n$.

For $S\subseteq\{2,\ldots,n-1\}$, the next pair after this one begins at $F_S(2)$, since $w_1(0)=2$. In particular the half-open intervals

$$
I_S=[F_S(1),F_S(2))
$$

are disjoint and each contains just one of the specified $2^n$ points. Call such an interval **mobile** if some ambient label $y$ moves a point strictly inside it, in the sense that $j<y(j)$ with both points in $I_S$. Every mobile interval costs at least one extra level.

## 3. When an extra right probe is necessary

Consider a prefix $S$ of a decreasing list of indices, and a new, smaller index $i$ (any index if $S$ is empty). In the following formulas all entries have been transported by $F_S$. Put

$$
p=F_S(0),\quad q=F_S(1),\quad r=F_S(2),\quad R=F_S(x_i),
\qquad u=F_S(u_i),\quad c'=F_S(c),\quad w=u*c'.
$$

Here $u(q)=R$, $u(r)=\infty$, $w(R)=\infty$, and $q<r\le R$. These identities hold on the ambient table even if $u$ has extra outputs at inputs strictly between $q$ and $r$.

Let $a,a'$ be two labels above $R$ with identical ambient masks and least distinguishing length $l\ge2$. Lift them by $E(a)=a*u$. Since $a$ fixes every input through $r$, the mask of $E(a)$ is the composite $a\circ u$ on the whole line. Its level is $q$, and it kills $a$. Thus

$$
E(a)*y=a*(u*y)
$$

for every $y$, by distributivity. The same holds for $a'$. The masks of the lifts coincide.

**Local obstruction lemma.** If $I_S$ is not mobile, the lifts agree on every test of length at most $l$.

Write $v=u*y$ for an arbitrary first probe.

* If $d(y)\ge r$, then $v=e$.
* If $d(y)\le q$, the movement of $q$ must reach at least $r$. Hence $v(R)=u(y(q))=\infty$. The label $a*v$ also kills $R$ since $a$ fixes $R$. In particular it kills $a$, and
  $$
  (a*v)*z=a*(v*z).
  $$
  Two probes have reduced to one, so no test of length at most $l$ separates the lifts.
* If $q<d(y)<r$, the first image of $y$ must be at least $r$. Hence $v$ kills its own level, by transport. Its mask is a cut, and so is the mask of $a*v$ unless $a*v=e$. The corresponding labels for $a,a'$ tie because $a,a'$ have equal masks.

For the last case, any two cuts at the same level agree under all subsequent right tests. In fact a cut $v$ at $C$ satisfies $L_v=U_C$ with itself as the chosen representative. If $v*z\ne e$, it kills $C$ by clipping, so $(v*z)*h=v*(z*h)$. Continue until a first identity is reached, which happens at the same time for the two cuts. Thereafter the calculations are identical. This proves the lemma.

To see separation one step later, suppose the old separating test starts with $F_{S\cup\{i\}}(c)=w*c'$. Replace that argument by the two arguments $c',c'$. Indeed $a*w$ kills $R$, hence

$$
(E(a)*c')*c'=a*(w*c').
$$

All remaining arguments stay unchanged. Thus every clean lift increases the least separating length by exactly one, preserving the stipulated first probe.

## 4. Assembling the tests

**Minimum width.** Use all indices in decreasing order. At the last step $i=1$ let $S$ be the preceding prefix. Put $t=w(q)$, which is visible since $w_1(1)<x_2$ and $F_S$ is defined on that whole interval. We have $R=r<t$. There are no extra levels, so the last output of $u$ is $R$. Compare $E(a)$ for a cut $a$ at $t$ with $E(e)$. The masks coincide. Their products first by $c'$ and then by any element of level $q$ have levels $\infty$ and $t$, respectively. Thus the depth is two. Moving back out through the $n-2$ earlier indices uses only nonmobile intervals. The lift lemma gives depth $n$.

**Changing domains at arbitrary width.** The same proof works for the last step in $F_S[B]$, where $q,r$ are consecutive. Choose the cut at $t$ inside that image by clipping a label at $t$ just above its own level. For a path of $n-1$ steps write $B_j=F_{S_j}[B]$ for the algebra after the first $j$ frame choices, $0\le j\le n-2$. Allow the first two probes in $B_0$ and probe number $j+2$ in $B_j$. To check the length lower bound at an outer step in $B_j$, apply the [changing-domain reduction][L]. Here are its details. The image of $B_j$ under $L_u$ is generated by $w$, a cut at $R$ and $e$, since only the original first two generators started below 2. Every proper element of that image kills $R$ by the calculation with $v(R)$ above in this local algebra. The only possible non-cut is $w$. Indeed cuts at 0 and $R$, together with $e$ and $w$, are closed as types. A cut on the left clips, $w*w$ is a cut at $R$, and $w$ applied to a cut returns a cut or $e$. The cut branch is independent of the higher label, since all its descendants up to the first identity stay clipped at $R$. In the other branch the second probe gives $a*(w*z)$ with $w*z\in B_{j+1}$. The rest of the allowed probes now have precisely the inner domains. This proves item 3.

**The width penalty.** For each $P\subseteq\{m+2,\ldots,n-1\}$, begin inside $F_P$ and use the $m$ indices

$$
m+1,m,\ldots,3,\quad 1 .
$$

We skip index 2 so that $F_S(x_2)$ is still visible at the last step. At that step we need a depth-two pair in the *ambient* algebra. Put $b=F_S(b_1)$, $z=b*c'$. We have $b:q\to r\to F_S(x_2)$ and $z:p\to r\to F_S(x_2)$. Strict increase gives more outputs of $z$ than of $b$ strictly between $r$ and $F_S(x_2)$, since $p<q$. Choose one missed output $t$ there. Compare $U_t(b)$ and $U_{t^+}(b)$ where $t^+$ is the ambient successor. Their masks agree, but the products by $c'$ have different masks, since these are the respective clips of $z$. For this last identity both clipped left factors already kill input $r<t$, so they kill the cut multipliers. This is the [gap argument][G]. The depth is exactly two and the first separating argument is $c'$ as required.

If all $m-1$ earlier intervals on this path are nonmobile, the unrestricted depth increments to $m+1$. Otherwise at least one of those intervals is mobile. Distinct choices of $P$ give disjoint sets of candidate intervals because their high indices recover $P$. Consequently in the absence of a pair of depth $m+1$ there must be at least $2^{n-m-2}$ extra levels. This proves item 2.

**Concrete checks.** Running [check.py](check.py) verifies that the slots partition the first 4 and 16 levels of the two examples and that the lifted pairs survive every shorter test by partition refinement. The witnesses use the residue numbering of [the five-mark construction][five].

| Marks | Lifted pair | Right arguments in order | Final levels |
| --- | --- | --- | --- |
| 4 | 26, 18 | 25, 2 | $\infty,3$ |
| 5 | 110334, 77566 | 131065, 131065, 129280, 73728 | $\infty,15$ |

The unresolved step is whether internal movements can actually defeat the lifts throughout all these blocks. Existence of such a movement only invalidates a shortcut in the proof. It need not give a shorter separating test.

[P]: ../2026-12-26-fixed-huge-candidates/README.md
[rules]: ../2026-12-26-huge-lower/README.md
[L]: ../2026-12-26-huge-lower-2/README.md
[G]: ../2026-12-26-huge-elementary/README.md
[D]: https://arxiv.org/pdf/math/9205202
[five]: ../2026-12-26-huge-elementary-2/README.md
[tests]: ../2026-12-26-huge-elementary-2/probes.md
[tail]: ../2026-12-26-huge-elementary-2/tail.md
