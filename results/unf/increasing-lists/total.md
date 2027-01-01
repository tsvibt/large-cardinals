> **Provenance.** Imported 2026-12-31. Source: branch cardinals/unf-increasing-lists, commit 350968181299, path jobs/2026-12-31-unf-increasing-lists/total.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# UNF from a left-distributive algebra with nested row kernels

Paper proof, 31 December 2026. All comparisons of finite principles below are over PA. The upper bound uses the existing complete-tree argument. No Lean verification.

## The shorter version after eliminating cancellation

Use a finite magma with
$$
 ex=x,\qquad x(yz)=(xy)(xz),\qquad x(xy)=e\text{ or }y(yx)=e\qquad\text{for all }x,y,z.
$$
Write $x\le y$ if $x(xy)=e$, write $\ell x$ for its level in this total preorder, and use $x(\ell y)=\ell(xy)$. On levels below $\ell e$, join each $i$ to each $x(i)$ below $\ell e$.

Can one have arbitrarily long increasing lists of levels below $\ell e$ in distinct components with
$$
 \forall b<d\text{ on the list}\quad\forall a<b\quad\exists x\quad \ell x=a,\qquad x(b)<d\ ?
$$

This implies full UNF. Setting $x=y$ in the last law gives $x(xx)=e$. The preorder and action calculations below apply directly. The strict endpoint quotient gives the label laws except possibly cancellation, even without comparing row kernels. Use [four spare marks](injectivity.md) to recover cancellation. The stronger nested-kernel upper argument below also suffices for this version. Conversely, given only UNF, producing either total algebra remains open here.

## A version with nested kernels

Use a finite left-distributive algebra with left identity $e$ and $x(xx)=e$. Require the kernels of its left translations to be linearly ordered by inclusion. In other words, of any two rows, one distinguishes every pair of columns that the other distinguishes.

Write $x\le y$ if $x(xy)=e$. This is automatically a total preorder. Write $\ell x$ for the level of $x$, $\infty=\ell e$, and $x(\ell y)=\ell(xy)$. Join $i$ and $x(i)$ whenever both levels are ordinary (below $\infty$).

**Can one find arbitrarily long increasing lists of ordinary levels in distinct components such that for consecutive entries $b<d$**
$$
\forall a<b\quad\exists x\quad \ell x=a,\qquad x(b)<d\ ?
$$

This version implies [UNF][N] even without spending any extra marks. The proposed upper bound is one Vopěnka cardinal. The converse from UNF remains open. The table simultaneously removes the auxiliary congruences, the order axiom and the confluence test from the [filtered formulation][T].

## Why the order is automatic

Let $L_x(y)=xy$ and $U_x=L_x^2$. The left-distributive identity $x(yz)=(xy)(xz)$ says that every row is an endomorphism. Since $U_x x=e$ we get $U_xL_x=L_eU_x=U_x$, hence $U_x^2=U_x$ and $xe=L_xU_x x=e$. We have
$$
x\le y\iff U_xU_y=U_x
$$
by the endomorphism identity in one direction and evaluation at $y$ in the other. Thus this is a preorder. Equivalently $x\le y$ iff $\ker U_y\subseteq\ker U_x$, by idempotence.

Call $p$ a projection if $pp=e$. Then $U_p=L_p$. Projections are preserved by each row, and any two projections are comparable by the row-kernel hypothesis.

If $x,y$ are incomparable, then $p=U_x y,q=U_y x$ are different from $e$ and still incomparable. Indeed $U_y p=U_q U_y y=e$ and $U_y q=q$, so applying $U_y$ to $U_p q=e$ would give $q=e$. The other direction is symmetric. Arrange $\ker L_y\subseteq\ker L_x$. Since $y(yy)=e$, we get $x(yy)=e$, hence $pp=U_x(yy)=e$. Now $qp\ne e$ but $pp=e$, so $\ker L_q\subseteq\ker L_p$. Repeating gives two incomparable projections $U_p q$ and $U_q p$, impossible. The second is a projection because $p$ is.

## The action and the cuts

The following action calculation is also in the [earlier note][T]. The top contains only $e$ since $U_e$ is the identity. Endomorphisms $D$ preserving $e$ preserve the preorder. For $x<y$ set $w=U_yx\ne e$. Then $U_yw=w$ implies $w<y$, so $U_w=U_w U_y=U_yU_x$. Hence $U_w x=U_x w=e$, i.e. $w$ ties with $x$. Thus if $Dx\ne e$ then $U_{Dy}Dx=Dw\ne e$. In particular rows act strictly increasingly up to saturation, hence extensively by finiteness. On levels $U_x$ fixes everything below $\ell x$ and sends the rest to the top. Consequently $x$ fixes the levels below $\ell x$ and sends any level at or above it past the entire ordinary domain or to the top.

Every ordinary level $\ell x$ contains a projection. Take $y$ at the next level, allowing $e$. Then $p=U_y x$ ties with $x$ and $pp=U_y(xx)=e$ because $\ell(xx)>\ell x$. Thus every $\ker U_x$ is a row kernel.

Write $u\sim_i v$ if $U_bu=U_bv$ for any $b$ of level $i$. These are decreasing congruences. They detect levels strictly below $i$ and identify every element at or above $i$ with $e$. For $x(i)<\infty$,
$$
xu\sim_{x(i)} xv\quad\Longleftrightarrow\quad u\sim_i v.
$$
In fact $U_{xb}L_x=L_xU_b$. Since $xb\ne e$ but $U_b b=e$, kernel comparability gives $\ker L_x\subseteq\ker U_b$, so $L_x$ is injective on the image of the idempotent $U_b$. This proves both directions.

## Reading off UNF

Use labels $(y,D)$ with $\ell y\le D$ and ordinary endpoint $B=y(D)$. The jump is the level action through $D$. At fixed $D,B$ identify rows modulo $\sim_B$. The terminal value is explicit and the congruence detects every proper value because it is strictly below $B$. It also detects the critical point. This use of the **strict cut at the endpoint itself** avoids the successor-gap issue in the earlier note.

For $B<A$ set
$$
(x,A)*(y,D)=(xy,x(D)).
$$
The identity $x(yz)=(xy)(xz)$ gives the square, including the endpoint $x(B)$, and $\ell(xy)=x(\ell y)$ gives the critical point. The same identity on labels and the square on domains give left distributivity. Changing $x$ within its class is harmless by congruence at $x(A)>x(B)$. Changing $y$ is harmless by forward transport. Equal products for a fixed copier determine $D,B$ by strict increase and then the right label by reverse transport. If $B<\ell x$, all the point data are fixed and $x\sim_B e$, so $xy\sim_B y$. This is fixation on low labels. The same argument **without any kernel hypothesis**, starting with the earlier total preorder, already gives fixation and all these laws except possibly injectivity. Only the forward direction of transport is needed for fixation.

Take the specified list as marks and use $A=b$ for its supply. Start with just the marks. Whenever a retained point $a<b$ needs a witness at $b$, add a chosen one, closing under eligible products and evaluation at retained points. Repeat to stability. Each new point is an evaluation, including the three parameters of each product. Hence each point reduces to a mark. Distinct marks are disconnected, so none can have a strict undo and each point has a unique final mark. Renumbering proves UNF.

## An iteration with no marked list

On a nonempty chain of ordinary levels put
$$
R(b)=\max_{a\le b}\min_{\ell x=a}x(b),\qquad
S(b)=\min\{d>R(b):d\text{ is the least vertex of its component}\},
$$
using only ordinary $d$ and taking an empty minimum or $S(\infty)$ to be $\infty$. Equivalently ask for arbitrarily many finite iterates of $S$ starting at the bottom. Indeed $R(b)>b$ and each successful step gives the required supply. Conversely, in a witness to the list question retain the subalgebra generated by $e$, representatives of the marks and the supply rows added only as their critical levels become present. Alternate adjoining those rows and taking product closure to stability. Every new level comes from a product acting on an earlier level, so all ordinary levels reduce to the original marks and these are exactly the component minima. For three consecutive marks $b<d<t$ the supply at $d$ gives $R(b)<t$, hence $S(b)\le t$. Monotonicity shows that two list steps per iteration suffice. This does not remove component separation from the iteration in substance.

## Upper bound and a general property of complete trees

Use the [existing Vopěnka construction of the total table][T], without the extra filtration test. Its generated tables are subalgebras of the complete trees of the [upper audit, U1][U]. They already satisfy the other requirements, with components separated by colors. It remains to check row kernels.

In **every** complete tree $x$ of proper mask length $r$ at width $s$, the entire child homomorphism $C_x:F_r\to F_s$ is injective. Suppose $C_x(b)=C_x(c)$. With $A_t$ the mask of $t$ and $a$ enumerating $A_x$, the axiom
$$
 A_{C_x(b)}\cap A_x=a\,''A_b
$$
recovers $A_b=A_c$. If full, both inputs are the identity. Otherwise for all $u\in F_r$ we have $C_x(bu)=C_x(cu)$ by the homomorphism property. Induction on the well-founded child rank of $b$ gives $bu=cu$ since $bu$ is a child of $b$. Every child index is attained by padding it to width $r$. Thus the two complete rules agree, proving $b=c$.

It follows that $\ker L_x=\ker R_r$, where $R_r$ is restriction to width $r$. For $e$ take $r=s$. These kernels form a chain by coherence of restriction, and this passes to every subalgebra. This proof uses equality of trees throughout. Equal masks alone would not suffice.

[N]: ../copying-jumps/Normal-forms.md
[T]: ../table-variants/total.md
[U]: ../../f/full-domain-triples/reports/F-upper-bound-audit.md
