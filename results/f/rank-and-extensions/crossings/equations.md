> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/crossings/equations.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# A linear-size equation detecting the rank obstruction

28 December 2026 · Paper proof · [Three-map calculation](local-maps.md) · [Products](products.md) · [Finite lifting](quotients.md)

## 1. Scope

A finite F table need only satisfy the algebraic axioms and realize the marked triples with their interval bounds. Here is a test in the language $(*,e)$ for the cost of a common construction.

Use the class $\mathcal R$ of algebras built from legal rank-map generators as in [products.md §1](products.md), cuts and the identity. Allow products, restrictions and raw paddings at varying widths. At one width take any subalgebra consisting of labels so obtained, with the identity named. We impose no initial bound on trajectory lengths. Write $H(N)$ for the existence of a finite F table on $N$ marks that is a homomorphic image of a subalgebra of a set-indexed product of members of $\mathcal R$, preserving $e$. This is a first-order set-theoretic assertion using set-coded generation.

For each $n\ge3$ we give a term $T_n$ of length $O(n)$ with these properties.

1. Every F table on $n+3$ marks falsifies the identity $T_n=e$ at some assignment.
2. If a member of $\mathcal R$ falsifies $T_n=e$, an inaccessible rank satisfies $\mathrm{ZFC}+A(n)$.
3. From $A(n+1)$ we obtain a full ZFC rank in which **both** $H(n+3)$ holds and some member of $\mathcal R$ falsifies $T_n=e$.

Consequently the equation holds throughout the closure of $\mathcal R$ under homomorphic images, subalgebras and products whenever the rank in item 2 is absent. Preservation of identities by each operation follows directly by evaluation of terms.

## 2. The term

Write $D(x,y)=y*(y*(y*x))$. Use an extra variable $h$ and define
$$
 G(x,y)=D(h,D(h,D(x,y))),\qquad
 \neg g=D(h,g),\qquad g\wedge g'=D(g,D(h,g')).
$$
These are terms. Use $G(x,y)$ for $\delta(x)<\delta(y)$ and the conjunction of $\neg G(x,y),\neg G(y,x)$ for equality of levels. Use $G(x,e)$ for ordinariness. Combine the tests by **left-associated** conjunction. On $h,e$ the operations are Boolean when $h\ne e$ and $D(h,h)=e$. If $h=e$ the final result is $e$. See [the gate calculation](quotients.md).

Put $r=n-1$. Use labels $P_0,\ldots,P_{r-1},T,B,C$ and rows $X_i$ for $0\le i<r-1$, $Z_j$ for $1\le j<r$, and $Y$. All are variables. Write a capital letter for a label and the corresponding lower case letter for its level. Thus $X_i(p_k)$ abbreviates the level of the term $X_i*P_k$, and $X_i^2(p_k)$ the level of $X_i*(X_i*P_k)$. Other applications have the same convention. The full list is
$$
 \begin{array}{ll}
 p_0<\cdots<p_{r-1}<t<b<c,\\
 \delta(Y)=t,\quad Y(t)=b,\quad Y(b)=c,\\
 \delta(X_i)=p_i,\quad X_i(p_i)=t,\quad X_i(t)=b
                                  & (0\le i<r-1),\\
 X_i^2(p_{r-1})<c,\quad Y(X_i^2(p_{r-1}))\text{ ordinary}
                                  & (0\le i<r-1),\\
 \delta(Z_j)=p_j,\quad Z_j(p_j)=b,\quad Z_j(b)=c,\quad
 Z_j^2(t)\text{ ordinary}          & (1\le j<r).
 \end{array}                                                        \tag{1}
$$
Test the initial chain using adjacent inequalities. Include ordinary-level tests for every displayed variable except $h$ and every application in (1), including intermediate applications. Call the resulting term $T_n$. For a specific order take rows from top to bottom, indices in increasing order, then tests from left to right, including ordinary tests for the subterms of each comparison immediately before it. Each individual term has bounded size. Since $g$ occurs just once in $D(g,D(h,g'))$, the fully expanded term has linear size, counting one symbol per variable occurrence.

In an F table take $h$ on its highest ordinary level. Each $G$ compares the levels exactly by the cube preorder and maximality of $\delta(h)$. Take the $n+3$ marks in order as $p_0,\ldots,p_{r-1},t,b,c,d$ and choose witnesses with the nearest bounds. The row $X_i$ sends $p_{r-1}<t$ strictly below $b$ and its next image below $c$. Hence $Y$ sends that next image below $d$. Similarly $Z_j(t)<c$ and $Z_j^2(t)<d$. These uses of strict increase before saturation are the [finite level laws][L]. All tests succeed, giving $T_n=h\ne e$. This proves item 1.

## 3. Why a rank construction pays for the equation

**If any row fails cube saturation**, say $L_x^3(x)\ne e$, its first four orbit points are ordinary and strictly increasing. Write them $p<a<b<c$. The [extra-rank property](products.md) at $b$ gives an elementary map $V_{b+\omega}\to V_{c+\omega}$ with critical point $p$ taking $p,a,b$ to $a,b,c$. All these ordinals are inaccessible by the same argument as in [products.md §3](products.md). Restrict to $u:V_b\to V_c$.

This gives the stronger hypothesis $D$ of [the variable-prefix paper][V] at $(p,a,b)$. For every $f:p\to p$ use the fixed value $u(f)(p)$. Given $t<a$, choose $a,u(t)<r'<b$ with $V_{r'}\prec V_b$ and use $u|V_{r'}$ with target $V_{u(r')}$. It preserves the specified evaluation and reaches $t$. By [V Theorem 1][V] an inaccessible rank already satisfies all the $A(n)$. Here $D$ as a rank hypothesis is separate from the binary term of §2.

**Otherwise** the cube calculation in [quotients.md §1](quotients.md) applies at the actual first moves. If $T_n\ne e$, $h$ is ordinary and the ordinary-level tests put all listed terms at levels at most $\delta(h)$. Hence all the comparisons (1) hold literally. Fix $i<j<r$. The three rows to use are $X_i,Y,Z_j$. The only extra estimates needed in [local-maps.md §§2–3](local-maps.md) are
$$
 X_i^2(p_j)<c,\qquad Y(X_i^2(p_j))\text{ ordinary},\qquad
 Z_j^2(t)\text{ ordinary}.
$$
The first two follow from the tests at the single largest earlier point $p_{r-1}$ by monotonicity. The third is explicit. These estimates give the exact input heights used there, with no further bound required beyond ordinariness. The elementary maps at those inputs come from [products.md §3](products.md). Every pair $p_i,p_j$ therefore has at least one endpoint in $K(b,c)$ in the greatest target rank among the finitely many comparison maps. As in [local-maps.md §4](local-maps.md), transfer the count $r-1=n-2$ to the corresponding source to get $V_c\models A(n)$. This proves item 2.

## 4. Going the other way and calibrating the cost

By [insertion.md](insertion.md), $A(n+1)$ gives a full ZFC rank satisfying $\Gamma_{n-2}$. Work there. Use $N=n+3$ vertices. Keep all edges among the first $N-2$ vertices and all consecutive edges. On deleting the first $n-2$ and the very last vertex, the remaining graph is a triangle and a last adjacent edge. It is noncrossing. Therefore $I_G$ holds. The [one-map construction][I] restricted to those generators gives a finite subalgebra in $\mathcal R$ satisfying all the interval tests. Indeed a pair needing such a test must be among the first $N-2$ vertices. To include all bare triples, consecutive triples suffice by [N §6][N]. For rows $x:a\to b\to c$ and $y:b\to c\to d$, left distributivity gives $y*x:a\to c\to d$ and $(y*y)*x:a\to b\to d$. Induct on the span to fill all missing bare triples. This proves item 3.

Write $E(n)$ for the existence of a member of $\mathcal R$ falsifying $T_n=e$. In particular
$$
 A(n+1)\ \Longrightarrow\ \exists D'\ (V_{D'}\models\mathrm{ZFC}+H(n+3)),
 \qquad H(n+3)\Longrightarrow E(n)
 \Longrightarrow \exists c\ (V_c\models\mathrm{ZFC}+A(n)).
$$
Also $H(n+3)\Rightarrow F_{\rm loc}(n+3)$ by [the lifting lemma](quotients.md) in the cube case. In the noncube case the stronger assertion from §3 gives the desired local table via the previous array construction. This last alternative need not represent the original quotient table.

Thus $R(\mathrm{ZFC}+H(n+3))$, $R(\mathrm{ZFC}+F_{\rm loc}(n+3))$ and $R(\mathrm{ZFC}+E(n))$ each lie strictly between the reflection principles for $\mathrm{ZFC}+A(n+1)$ and $\mathrm{ZFC}+A(n)$ under consistency of the stronger theories. For the local version use the actual subalgebra constructed above and [local-maps.md](local-maps.md). The fixed proof translations and strictness argument are as in [insertion.md §1](insertion.md). In particular the universal assertions and the recursive unions match the corresponding cofinal-array versions, by the uniformity of the proofs and the fixed shifts in the indices. The recursive unions' uniform arithmetic $\Sigma^0_1$ reflection principles are therefore equivalent over PA.

**Six marks.** Take $n=3$. Since $A(3)$ is equivalent to $D^-$, $\mathrm{ZFC}+D^-$ cannot prove $H(6)$ or even $E(3)$ if consistent. This only constrains proof methods. An arbitrary finite F table can violate the displayed equation without providing any maps of ranks at all. We have no lower bound on ordinary F from this implication alone.

[L]: ../../full-domain-triples/drafts/F-two-copies-Mahlo.md
[V]: ../../variable-prefixes/README.md
[I]: ../../variable-prefixes/single-maps.md
[N]: ../noncrossing.md
