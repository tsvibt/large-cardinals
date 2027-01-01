> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary/README.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped, one byline phrase about working process cut. Not peer reviewed.

# Four marks require exactly 28 elements

[Overlapping triples, §1][P] · [Checker](check.py)

A multiplication defined directly on masks cannot work, even with arbitrary space between four marks. At the minimum width for $k$ marks, a **single mask** needs at least $N-2$ different labels, where $N$ counts all levels below the top. The first values are 3, 15 and 65,535 for four, five and six marks.

These are obstructions to elementary constructions. The question of constructing arbitrarily large examples with enough labels remains open here.

## The problem and the calculus

Take a finite algebra with $e*x=x$, $x*e=e$ and $x*(y*z)=(x*y)*(x*z)$. Require $x\le y$ iff $x*(x*(x*y))=e$ to be a total preorder. A level is a tie class, and $d(x)$ is the level of $x$. For every three marked levels in order, we want an $x$ for which $x,x*x,x*(x*x)$ lie on them.

Write $L_a(b)=a*b$. The action of $L_a$ on levels is its **mask**. The top level contains just $e$ and is denoted $\infty$. A mask lists its visible outputs in order and returns $\infty$ thereafter. We use these facts from [§3 of the original question][P].

- Every composition $F$ of left translations acts strictly increasingly up to saturation. We use the same symbol for its level action. The mask of $a$ fixes all levels below $d(a)$ and moves $d(a)$ if $a\ne e$.
- If $u$ is on level $v$, the endomorphism $U_v=L_u^3$ acts by cutting off outputs at $v$. Choose one such $u$ for each $v$. The action on elements can matter even when the action on levels is known.
- Transport gives $L_{F(b)}F=FL_b$ and $d(F(b))=F(d(b))$.

For completeness, $E_a=L_a^3$ satisfies $E_a L_a=E_a$ by transport and reflexivity. Hence $E_a^2=E_a$, and $a\le b$ iff $E_aE_b=E_a$ by transport in one direction and evaluation at $b$ in the other. Endomorphisms fixing $e$ preserve comparison. If $a<b$, then $w=E_b(a)\ne e$ is fixed by $E_b$, so $w<b$. Thus $E_w=E_w E_b=E_b E_a$, giving $E_w(a)=e$, and also $E_a(w)=e$. Therefore $w$ ties with $a$. If $F(a)\ne e$, then $F(w)$ ties with $F(a)$ and is nonzero, so $F(a)<F(b)$. Strictness up to saturation on the finite line gives extensivity. The idempotent $E_b$ kills precisely levels at or above $b$, hence fixes all lower ones by strictness. This also determines the first move of $L_b$.

**Reading hidden information with a fixed probe.** If $x$ kills the level $v$ then $L_x U_v=L_x$, since $L_x L_u=L_{x*u}L_x=L_eL_x$. Consequently

$$
(U_v b)*c=U_v(b*c)
$$

whenever the mask of $U_v b$ kills $v$. In all uses below some input strictly below $v$ already saturates. This can be checked on the old mask since for every input $i<v$ transport gives $(U_v b)(i)=U_v(b(i))$. We use $a(i)$ as shorthand for the action of $L_a$ on level $i$.

## A gap in the output forces two labels

Let $p<q<r<s$ be marked. Let $c$ witness $p,q,r$ and $b$ witness $q,r,s$. Then $z=b*c$ sends $p$ to $r$ and $r$ to $s$. In the open interval $(r,s)$ it has as many outputs as there are levels strictly between $p$ and $r$, while $b$ has only as many as lie strictly between $q$ and $r$. Pick any output $t$ of $z$ there missed by $b$, and write $z(i)=t$.

Compare $U_t b$ and $U_{t+1} b$, where $t+1$ denotes the next actual level. Their masks coincide. Both follow $b$ until it jumps past $t$, then saturate by input $r<t$. Their products with the **same** $c$ differ at input $i<r$ by the probe formula. The first output there is invisible, the second is $t$. In particular no rule choosing one reply per pair of masks can be left-distributive on a solution with four marks.

## Counting 28 at any width

Use $t=z(q)$ now, whether or not it was a missing output above. Name the five levels $p,q,r,t,s$ by $0,1,2,3,4$ **locally**. They need not be adjacent and 0 need not be the bottom. A symbol $U_i$ uses that actual level. We record only the specified evaluations and leave all other levels unconstrained.

Put $f=z*c$ and $g=f*f$. Transport gives

| Element | First move | Further evaluations |
| --- | --- | --- |
| $c$ | $0\mapsto1$ | $1\mapsto2$ |
| $b$ | $1\mapsto2$ | $2\mapsto4$ |
| $z=b*c$ | $0\mapsto2$ | $1\mapsto3$, $2\mapsto4$ |
| $f=z*c$ | $2\mapsto3$ | $3\mapsto4$ |
| $g=f*f$ | $3\mapsto4$ | |

Count the following distinct elements.

1. **Six cuts.** For each named level choose an element there and clip its outputs at the immediately following actual level, possibly $\infty$. This makes its first moved value invisible. Include $e$.
2. **Ten first moves.** Every named $i<j$ occurs as a first move $i\mapsto j$. Start with the adjacent named arrows above, and transport successively by the later ones. Clip at the actual successor of $j$ to kill all inputs strictly after $i$.
3. **Nine more elements.** Each of the following has a further visible value after its first move. The table distinguishes them by the indicated data.

| Elements | First move | Next test |
| --- | --- | --- |
| $c, f*c, g*(f*c)$ | $0\mapsto1$ | input 1 gives 2, 3, 4 respectively |
| $z,U_4z,g*(U_4z)$ | $0\mapsto2$ | inputs 1, 2 give $(3,4),(3,\infty),(4,\infty)$ respectively |
| $f*z$ | $0\mapsto3$ | input 1 gives 4 |
| $b$ | $1\mapsto2$ | input 2 gives 4 |
| $f$ | $2\mapsto3$ | input 3 gives 4 |

4. **Three extra elements.** Replace two of the ten first-move entries by the following five elements. None overlaps the nine above.

   - For $1\mapsto2$ take $U_3 b,U_4 b,g*(U_4 b)$. All kill input 2. Their products with $c$ at input 1 give $\infty,3,4$ respectively. For the last case the new element kills $g$ because $d(g)=3$, so its product with $c$ equals its product with $g*c$.
   - For $1\mapsto3$ take $y=f*b$ and $U_4 y$. The product $y*(f*c)=f*z$ sends 1 to 4. The product $(U_4 y)*(f*c)$ sends 1 to $\infty$. Indeed $y(3)=f(b(2))=f(4)\ge4$, so $U_4 y$ kills input 3.

Thus there are at least $6+10+9+3=28$ elements, including $e$. The argument permits arbitrary behavior on the unnamed levels.

**Matching example.** In the ordinary size-32 Laver table with identity 0, generate the subalgebra on residues 2 and 25. It consists of all residues except 1, 5, 9 and 17. Its levels are the 2-adic valuations, with 0 at the top. Mark $0,1,2,4$. The generators witness $1,2,4$ and $0,1,2$. The [standalone checker](check.py) verifies all four triples, the comparison, the identities and all 21,952 instances of left distributivity. It finds 25 distinct masks. Precisely $(0,2)$ and $(0,3)$ have multiple labels, three and two respectively.

## When the width attains the tower bound

Number all visible levels from 0 through $N-1$. Write $b_2=2$, $b_{j+1}=1+2^{b_j-1}$. Assume $k\ge4$ marks and $N=b_k$. The following is conditional on attaining that width in the algebra problem.

The [chain argument in §4][P] gives a sequence $x_0,\ldots,x_m$ starting at the second mark and ending at the last, with $m=b_{k-1}-1$ steps, each witnessed with the first mark $a$ as base. To recall the construction, start with the last two marks as base and single point. When dropping a base $p$ to the preceding mark $e'$ with first point $q$, start with the step $p,q$ based at $e'$. For each old step append a transported copy of the entire chain built so far, using the witness for that old step based at $p$. This changes length $l$ to $2^l$. In particular the final chain begins at the second mark and its second point is the third mark.

Strictness forces $x_{i+1}-a\ge2(x_i-a)$. Equality in the total width forces $a=0$, $x_i=2^i$, and the witnessing translations act literally by $j\mapsto 2^i+j$ on $[0,2^i]$. The first four marks are $0,1,2,4$ since the chain based at the second mark begins with the third and fourth marks, and appending its first copy gives the third point of the final chain.

Consequently every adjacent move $j\mapsto j+1$ occurs as a first move. Start at 0 and copy the moves in each initial block to its upper half by the corresponding translation, including the right endpoint. The same copying gives the five-level pattern above in every block $[h,h+4]$ with $4\mid h$ and $h+4<N$. These copies use the transported $b,c$ and force the intermediate level $h+3$ by strictness.

**At least $N-2$ copies of one mask.** In the block at 0 start with $x=U_4 b$, whose mask is $(0,2)$ and whose product with $c$ sends 1 to 3. Apply successive adjacent moves at 3, 4 and so on, finally a cut killing the last visible level. The resulting masks remain $(0,2)$ by transport at inputs 0, 1, 2. Each element kills every multiplier involved, so the product with the unchanged $c$ sends 1 successively to $3,4,\ldots,N-1,\infty$. This proves the claim.

A count over the blocks gives a further lower bound. Begin with $N+1$ cuts and $N(N-1)/2$ single moves as before. In each block write $D=N-h$.

- The three patterns starting at $h$ with first images $h+1,h+2,h+3$ allow the output at $h+1$ to range over all visible values above the first image. Start with $c,U_{h+4}z,f*z$ respectively and move that second output one step at a time. This gives $3(D-3)$ labels.
- For $z,b,f$ vary the output originally equal to $h+4$ from there through $N-1$. This gives $3(D-4)$ labels. In the middle family of the previous bullet the output at $h+2$ stays invisible throughout, separating it from these copies of $z$.
- Replace the two single moves starting at $h+1$ with images $h+2,h+3$ by families distinguished by products. Shifting the previous single-mask argument to base $h$ gives $D-2$ members in the first family. For the second take $y=f*b$ and start with $w=U_{h+5}y$, interpreting the width $N$ as $\infty$. Since $y(h+3)=f(h+4)\ge h+4$, the clipped $w$ kills $h+4$ and $w*(f*c)$ still sends $h+1$ to $h+4$. Move this last output through $N-1$ and then to $\infty$. At each step the current element kills the current finite target by transport from $w(h+4)=\infty$. Thus the right probe $f*c$ stays fixed. This gives $D-3$ members, for a net gain of $2D-7$ across both families.

The groups use disjoint first moves or different subsequent evaluations. Altogether this gives

$$
N+1+\binom N2+\sum_{h=0,4,\ldots,N-5}\big(8(N-h)-28\big).
$$

The first three bounds are 28, 394 and 6,442,483,714. Only the first is claimed sharp. A proposed elementary lift at the tower widths must preserve enough information to distinguish these products even when its masks have forgotten the original outputs.

[P]: ../2026-12-26-fixed-huge-candidates/README.md
