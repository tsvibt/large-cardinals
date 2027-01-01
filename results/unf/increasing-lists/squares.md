> **Provenance.** Imported 2026-12-31. Source: branch cardinals/unf-increasing-lists, commit 350968181299, path jobs/2026-12-31-unf-increasing-lists/squares.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Many square roots in a finite magma

31 December 2026 · Paper proof of equivalence over PA · No Lean verification

A square has two associated cubes. Their positions on a chain suffice to recover all three parameters of a jump. The question below needs a single finite multiplication table. It has the same minimum number of idempotents for each requested component count as the minimum number of points in [UNF][N] for that root count.

## The question

Let the idempotents $P$ of a finite magma multiply as minimum on a chain. For each element $x$ require
$$
l_x=(xx)x,\qquad s_x=xx,\qquad r_x=x(xx)
$$
to belong to $P$, with $l_x<s_x<r_x$ if $x\notin P$. Grade $x$ by $r_x$. The parts strictly below each grade are closed under multiplication.

For each $x\notin P$, left multiplication by $x$ must **embed the part below its square into the part below its right cube**, fixing the part below its left cube and sending the rest strictly above its square. An embedding is an injective map preserving multiplication. Empty parts are allowed.

On $P$ join $p$ to $xp$ whenever $xp\in P$ and $p<xp$.

**Can there be arbitrarily many connected components if for every two component minima $b<t$ and every $p<b$ in $P$ one can solve**
$$
xx=b,\qquad bx=p,\qquad xb<t\ ?
$$

Equivalently one may require $P$ to be a left ideal and use all edges $p$ to $xp$ for **nonidempotent** $x$. Including the downward edges of idempotent multipliers in that version would collapse the graph. Both versions have the same finite reductions below.

## Reference statement and pruning

Here is the original [copying jumps with unique normal forms][N] principle, abbreviated UNF. On a finite chain take finitely many labeled strictly increasing maps $f$ on prefixes ending at $A_f$, with $B_f=f(A_f)$. The first moved point $c_f$ exists and $f(c_f)>A_f$. Distinct labels may act identically. Exactly when $B_g<A_f$ specify a product $h=f*g$ with
$$
(c_h,A_h,B_h)=(f(c_g),f(A_g),f(B_g)),\qquad
h(f(i))=f(g(i))\quad (i\le A_g).
$$
For fixed $f$ this product is injective in $g$ and equals $g$ if $B_g<c_f$. Require
$$
f*(g*r)=(f*g)*(f*r)\quad (B_r<A_g,\ B_g<A_f).
$$

Undo any strict move $f(i)\mapsto i$. A root admits no undo. UNF asks for arbitrarily many roots with a unique final root from every point, and the following supply. At consecutive roots $b<t$ and every $a<b$ some jump has $c_f=a$, $A_f=b$, $B_f<t$.

**Pruning lemma.** It suffices to have the supply at consecutive members of a list of marks lying in distinct connected components of the undirected jump graph. One can keep exactly these marks as roots, achieve unique normal forms, and require $c_f<A_f$ for every retained jump, without adding any points. This also works when the marks are separated in a graph containing extra edges.

Start with just the marks. Whenever a retained point $a<b$ needs a witness at a mark $b$ with next mark $t$, add a chosen supply jump. Close under eligible products and evaluations at retained points. Repeat to stability in the original finite system. The critical point and domain end of each chosen generator were present when chosen, and its target is an evaluation. All three parameters of a product are evaluations. Thus every added point has an undo path to a mark, by induction on the construction. A mark admitting an undo would lead to a smaller mark in its component. All paths terminate by strict decrease, and every component contains only one retained mark. The strict inequality between critical point and domain end holds for generators and survives copying. Restrict to the selected points and labels. All required endpoints and critical points are present, so restriction preserves the laws.

Conversely the roots of a confluent witness are exactly its component minima, since both ends of every jump edge have the same final root. The pruning argument is the one from [the earlier table variants, page 2][V]. Requiring supply at every pair of marks instead of consecutive marks makes no difference, since the next mark gives the tightest bound.

## From the magma to UNF

Write $X_{<p}=\{y:r_y<p\}$. For an idempotent $p$, all three terms are $p$. For each nonidempotent $x$ use the label $x$ and the jump $p\mapsto xp$ through $s_x$. On idempotents below $s_x$, the embedding preserves idempotence and minimum, so it is strictly increasing and has values below $r_x$. The last value is $xs_x=r_x$ by definition. The fixed and moved pieces of the embedding give exactly $c_x=l_x$, $A_x=s_x$, $B_x=r_x$.

For $r_y<s_x$ use $x*y=xy$. Since $X_{<s_x}$ is closed and all three parameters are terms, the embedding gives
$$
(l_{xy},s_{xy},r_{xy})=(x l_y,x s_y,x r_y).
$$
The strict inequalities show $xy$ is again nonidempotent when $y$ is. Preservation of multiplication on $y,p$ for $p\le s_y$ gives the point square, including the last input. On $y,z$ with $r_z<s_y$ it gives label distributivity. Injectivity and low fixation are part of the embedding condition.

A solution of $xx=b$, $bx=p<b$ is necessarily nonidempotent. Its two cubes are $p$ and $xb<t$, giving supply. Every strict move is among the edges tested in either version of the question. Apply the pruning lemma to the component minima. This direction permits extra edges arising from products beyond the jump domains.

## From UNF to the magma

First prune to the roots as above. Use an element $p_i$ for each chain point $i$ and one more element for each jump label. Define
$$
\begin{aligned}
 p_i p_j &= p_{\min(i,j)}, &
 p_i g &= \begin{cases}g & B_g<i, \\ p_{c_g} & B_g\ge i,\end{cases}\\
 f p_i &= \begin{cases}p_{f(i)} & i\le A_f, \\ p_i & i>A_f,\end{cases} &
 f g &= \begin{cases} f*g & B_g<A_f, \\ p_{A_f} & B_g\ge A_f.\end{cases}
\end{aligned}
$$
In particular $ff=p_{A_f}$, $(ff)f=p_{c_f}$ and $f(ff)=p_{B_f}$. Hence exactly the $p_i$ are idempotents. They form a left ideal. A product has grade at most the larger input grade, proving closure of the cuts.

Below $A_f$, multiplication by $f$ maps points to points and labels to labels. It transports each grade $i$ to $f(i)$ by the endpoint equation. Thus it lands below $B_f$, fixes the part below $c_f$ and sends the rest above $A_f$. It is injective by strict increase on points and label injectivity on jumps.

To check preservation of multiplication below $A_f$, two points use preservation of minimum. For $p_i g$ compare $B_g$ with $i$, and use critical-point transport in the second case. For $g p_i$ compare $i$ with $A_g$, using the square through $A_g$ and the unchanged input beyond. For $g h$ compare $B_h$ with $A_g$, using label distributivity when eligible and domain transport otherwise. Every comparison is preserved by strict increase, and all the parameters involved lie below $A_f$.

The two graphs give the original strict moves up to loops. A supply jump gives a solution of the displayed equations. This completes the equivalence. All translations use finite tables and bounded closure within the given witnesses, so PA proves both directions, preserving the requested count. No large-cardinal argument or lower-bound conjecture is needed for the equivalence.

## Finite checks

Run `python3 check_cubes.py` with assertions enabled. The [checker](check_cubes.py) independently verifies the jump axioms and the magma axioms, recovers the exact input rows and label products from the multiplication, prunes, and repeats the round trip. The first two examples use the generating lists from [UNF, §3][N].

| Input | Points | Labels | Eligible products | Distributive triples | After pruning, points / labels |
| --- | ---: | ---: | ---: | ---: | ---: |
| Sharp four-root example | 14 | 9 | 6 | 0 | 14 / 9 |
| Mixed products | 18 | 12 | 18 | 7 | 18 / 12 |
| Two labels for each mixed-example row | 18 | 24 | 72 | 56 | 18 / 12 |
| Two irreducibles in one component | 18 | 11 | 24 | 12 | 14 / 9 |

The last example connects irreducibles 13 and 14. Pruning removes 14 and three other points, leaving roots $0,1,4,13$. These tests check the examples only. The least increasing fillers used to build them are not a general construction.

[N]: ../copying-jumps/Normal-forms.md
[V]: ../table-variants/UNF-variants.tex
