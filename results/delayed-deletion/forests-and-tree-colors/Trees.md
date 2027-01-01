> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-forests-and-tree-colors, commit 06de7bb6ba94, path jobs/2026-12-31-dd-forests-and-tree-colors/Trees.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader (Claude, claude-opus-5-6; two reports) for the equivalences stated in this file, over PA. Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-dd-equivalent-forms-summary.md](../../../reviews/2026-12-31-claude-dd-equivalent-forms-summary.md), for that claim only.

# Two color tests suffice

Use ordered full binary trees on one leaf symbol $g$. Write $xy$ for joining $x$ and $y$, and $r_0=g,\ r_{i+1}=g r_i$. A leaf has depth zero. Fix a finite ordered palette, last color $\infty$, and abbreviate $c(x)$ to $|x|$. Write $x\sim y$ for equality of colors. Apply these two tests wherever the terms fit:

$$
\begin{aligned}
xy\sim y &\quad\Longleftrightarrow\quad |x|>|y|\ \text{or}\ |y|=\infty, \tag{E}\\
x(yz)&\sim(xy)(xz). \tag{D}
\end{aligned}
$$

**The statement.** For every $k$ some finite palette works through every finite depth $n\ge k$, requiring $|r_k|<\infty$. The order of choices is $\forall k\,\exists s\,\forall n\,\exists c$ where $s$ counts all colors. At fixed $s,n$ the last search is bounded. Thus this presents a $\Pi^0_3$ question. There is no coherence requirement between depths.

**Theorem.** This is equivalent over PA to DD. The tests never ask explicitly that a changed color go up, that prefixing preserve color equality, or that it strictly preserve order before saturation. These facts follow.

## From DD

Choose a DD answer $A*B$ for each pair in a finite board. Evaluate trees using the starter and this operation, coloring the result by its first moved point $d$. A mask $A$ fixes exactly the points below $d(A)$ and the marker, and $d(A*B)=A(d(B))$. This proves (E). The DD square $(A*B)A=AB$ evaluated at $d(C)$ proves (D). The right comb has color $H^k(0)$. This also proves invariance under a rewrite along the entire right edge, since each fixed left argument acts on colors by a function.

## Three deductions from the tests

For now assume enough depth for the terms used. An explicit bound follows.

1. **Every change raises the color.** For ordinary $y$, meaning $|y|<\infty$, we have $yy\not\sim y$. If $|yy|<|y|$, then $y(yy)\sim yy$ by (E) but $y(yy)\sim(yy)(yy)\not\sim yy$ by (D) and (E). Thus $|yy|>|y|$. If $|xy|<|y|$, replace the pair $(x,y)$ by $(yx,yy)$. Its product has the old color since $(yx)(yy)\sim y(xy)\sim xy$. Its second component strictly increases. In at most $s$ steps this contradicts (E) at $\infty$.
2. **Prefixing preserves weak order.** Suppose $|y|\le |z|$ and $|xy|>|xz|$. Set $z_0=z,\ z_{i+1}=y z_i$. By step 1 and (E), these reach $\infty$ within $s$ steps. Yet $x z_{i+1}\sim (xy)(x z_i)\sim xz$ by induction, keeping an ordinary color. This contradicts (E). In particular $y\sim z$ implies $xy\sim xz$.
3. **Strictness.** If $|z|<|y|$ then $yz\sim z$, whence $(xy)(xz)\sim x(yz)\sim xz$. When $|xz|$ is ordinary, (E) gives $|xy|>|xz|$.

Thus on the used colors with $\infty$ adjoined, the row $L_x(|y|)=|xy|$ is a mask. It has $d(L_x)=|x|$, including the identity case, and (D) gives $L_{xy}L_x=L_xL_y$. Step 1 shows the generator has least color by induction on trees. The right comb therefore measures survival.

## Why a single finite test suffices

Let $s\ge2$ include the last color, $B=s^s$, and put

$$
A=k+1+(s+1)(B+3),\qquad n=A+6s+20.
$$

This deliberately loose bound also covers the unordered variant below. For ordered colors step 1 on pairs of depth at most $A+s+2$ needs at most $s+3$ further levels. Step 2 on triples through $A$ uses the preceding result and at most $s+2$ further levels of terms. Step 3 and the square below only use those deductions with the indicated buffers.

Look at $s+1$ disjoint blocks $[t,t+B+2]$ starting with $t=k+1$, each next start $B+3$ later. The sets of colors seen through successive depths increase by inclusion. One block has the same set throughout. Adjoin $\infty$ if necessary and call the set $U$. Choose representatives through depth $t$ for all actual colors.

For $0\le i\le B$ collect the rows of all trees through depth $t+i$, computed on these representatives and extended to fix $\infty$. All outputs lie in $U$. The nonempty nested collections have at most $B$ possible rows, so two consecutive ones coincide. In the smaller collection take witnesses $x,y$ for any two rows. The row of $xy$ belongs to the next, hence to the same collection. Steps 1–3 give masks on $U$. In evaluating (D) on a representative $z$ one may replace $yz$ and $xz$ by representatives by step 2. This gives the exact square, including the automatically fixed last input. The generator and all $r_i$ through $i=k$ occur early enough. Renumbering $U$ gives a DD board of width at most $s-1$.

So a coloring to this explicit depth already yields a single finite board, and the board gives a coherent coloring at every depth. The proof uses finite induction and counting. It never extracts an infinite branch.

## Reducing the quantifiers again

A short $\Pi^0_2$ version asks for finite multiplication tables with a color on each element, satisfying (E) and (D) for all table entries, in which the sequence

$$
x,\quad xx,\quad x(xx),\quad x(x(xx)),\quad\ldots
$$

can take arbitrarily many distinct colors. On a DD board take the chosen product as above. Conversely evaluate trees in a table at such an $x$. The three deductions apply directly, so the color sequence strictly increases until it reaches the last color and stays there. At least $k+2$ distinct colors give $k$ surviving passes. For the unbounded assertion one can just as well ask for the first $k+2$ terms to have distinct colors. No associativity or equality of the two products in (D) as table elements is required.

## Optional removal of the order

Replace the linear order by a tournament on the ordinary colors. Put $\infty$ above them all. Interpret $p>q$ as an edge from $p$ to $q$. Keep exactly (E) and (D). The used colors are forced to be transitively oriented, with the depth buffer specified below.

First, $|xx|>|x|$ for ordinary $x$ by the same contradiction as in step 1. If $|x|>|y|$ then $(xx)(xy)\sim x(xy)\sim y$ with $xy\sim y$, so $|xx|>|y|$. Successive squaring therefore beats every earlier color of that sequence and reaches $\infty$ in at most $s$ steps. The pair replacement in step 1 still works: if $|y|>|xy|$, then each new second color beats the old product color. Hence every changed output beats its right input.

Suppose now that $p>q>z>p$ is a directed triangle, represented by $x,y,w$. Let $t=|xw|$. Then $t>z$. We claim $q>t>p$.

* Since $|wy|>q$, $x(wy)$ cannot have color $q$ (it must keep or beat $|wy|$). But $(xw)(xy)$ would have color $q$ if $t>q$. This excludes $t>q$.
* If $t=q$, then $x(yw)\sim (xy)(xw)$ has color beating $q$. Yet $yw\sim w$, so the previous bullet applied with $yw$ in place of $w$ excludes that. Hence $q>t$.
* If $p>t$, the triangle $p>t>z>p$ would yield $t>|xw|=t$ by the preceding two bullets. Equality $t=p$ is impossible since $t>z>p$ is here a pair of directed edges with $z>p$. Thus $t>p$.

Now $u=|x(xw)|>t$ and $x(xw)\sim(xx)(xw)$, so $|xx|$ cannot beat $t$. It beats $q$. If $t>|xx|$, the new triangle is $|xx|>q>t>|xx|$. If $t=|xx|$, apply the claim again with $xw$ in place of $w$ to obtain $q>u$ and use $u>t$. In either case we can square the first vertex and keep a triangle, contradicting eventual arrival at $\infty$.

For the finite buffer, exclude triangles on representatives through depth $A+2s+4$. Each triangle replacement increases the maximum representative depth by at most two and uses local tests within five extra levels, plus at most $s+3$ for the change argument. The bound $A+6s+20$ suffices. The ordered proof can now be run inside this initial part. Equivalently one can give no orientation at all. Require a blank last color, $xy\sim y$ when either input is blank, and for ordinary $x\sim x'$, $y\sim y'$ require exactly one of
$$
x\sim y,\qquad xy\sim y,\qquad y'x'\sim x'.
$$
These comparisons determine the tournament consistently on represented ordinary colors, with room for their products in the same buffer.

Allowing arbitrary missing edges with the unmodified test fails. Use two ordinary colors, no edge between them and an unused last color. Give $xy$ the opposite ordinary color to $y$. Both sides of (D) flip twice. This makes survival trivial at every depth. The tournament argument is stronger than needed for the first presentation, but isolates why one can infer an order.
