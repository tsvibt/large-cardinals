> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-variable-prefixes, commit 9eabcf9c7bd3, path jobs/2026-12-27-f-variable-prefixes/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The order of the hypotheses in §§3 and 6 (B above B₀ above D above S_∀ above S_<ω, in reflection strength) is checked by a second reader (two reports, both by Claude, claude-opus-5-6); strictness assumes that the stronger theory is consistent. That D and S suffice for F stays a draft. Changes at import: 7 links remapped; one heading renamed. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-f-upper-strength-order-summary.md](../../../reviews/2026-12-31-claude-f-upper-strength-order-summary.md), for the order of the hypotheses only.

# Full-domain triples from shorter rank embeddings

27 December 2026 · Paper proof draft · [Project criteria](../../../method/criteria.md)

**Main result.** To prove F it suffices to make the embeddings agree on one evaluation $j(f)(\kappa)$ at a time. The previous [upper bound][old] $B$ required a common restriction to the whole rank at the first image and extensions with source heights cofinal in the second image.

Here is the new sufficient hypothesis $D$. There are fixed inaccessible cardinals $\kappa<\lambda<\nu$ with the following property.

For each $f:\kappa\to\kappa$ there is an ordinal $\xi<\lambda$ such that for each $t<\lambda$ there is an elementary embedding $j:V_r\to V_s$ with

$$
\begin{gathered}
\lambda<r<\nu<s,\qquad V_r,V_s\models\mathrm{ZFC},\\
\operatorname{crit}(j)=\kappa,\qquad j(\kappa)=\lambda,\qquad j(\lambda)=\nu,\\
j(f)(\kappa)=\xi,\qquad j(t)<r.
\end{gathered}
$$

All ranks are full. Embeddings, satisfaction and the displayed quantifiers are first-order set theory. In particular $j(t)<r$ says precisely that the map can act twice at $t$. The map can depend on both $f$ and $t$. The value $\xi$ can depend on $f$ alone.

Equivalently, keeping the rank and critical image conditions, ask that

$$
           \forall f:\kappa\to\kappa\quad \forall g:\lambda\to\lambda
           \quad \exists j:V_r\to V_s\qquad
                    j\big(g(j(f)(\kappa))\big)<r .
$$

Use $t=g(\xi)$ in one direction. If no $\xi$ works for a given $f$, choose $g(\xi)$ to be a failing input for that $\xi$ to refute the displayed condition. This is the quantifier order behind (5).

Write $T_X=\mathrm{ZFC}+X$ and $R(T)$ for uniform arithmetic $\Sigma^0_1$ reflection. The proposed conclusions include

$$
 T_D\vdash F,\qquad
 \mathrm{PA}\vdash R(T_B)\ \Longrightarrow\ R(T_{B_0})\
 \Longrightarrow\ R(T_D)\ \Longrightarrow\ R(S_{<\omega})\
 \Longrightarrow\ F.
 \tag{1}
$$

Here $B_0$ is the single embedding cut from the [one-column work][cut]. The recursive union $S_{<\omega}$ uses finite lists of inaccessibles satisfying a local extension property, defined in §2. Each displayed arrow **between reflection statements** is strict over PA assuming consistency of the theory on its left. I do not know whether F implies $R(S_{<\omega})$. Even the three-cardinal axiom of that union gives a rank model with a proper class of superhuge cardinals. This last observation measures the cost of the upper proof. The comparison of F itself with reflection for one huge cardinal remains open.

There are two independent arguments.

* **From $D$ to many triples (§3).** Try to assign each bad critical point its first failing input. This gives the function $f$. Fixing the single value $j(f)(\kappa)$ lets us choose how far the map should act twice. One restriction of the resulting map refutes the transferred failure bound. The same map yields a normal measure concentrating on a set all of whose triples work.
* **From those triples to the table (§§4–5).** At the second mark of a triple, fix the finitely many children that its row can actually use at the third mark. At the third mark, all descendants of those children together still have bounded first moves. This controls every unmarked input, even when the restricted row itself keeps changing.

The proof uses the project’s [tree algebra][audit]. It is independent of the lower-bound interpretation, the forcing iteration and their proof translations. The new arguments have been checked on paper only.

## 1. Finite statement

In a finite nonempty table require

$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z).
$$

Put $L_x(y)=x*y$ and require $x\preceq y$ iff $L_x^3(y)=e$ to be a total preorder. Write $\delta(x)$ for the level of $x$ in the quotient chain. Left translations preserve the preorder by left distributivity and $x*e=e$, so $x(\delta(y))=\delta(x*y)$ is well defined.

For $F(k)$ mark $k$ distinct levels below $\delta(e)$. Every increasing marked triple $a<b<c$ must have a row $x$ with

$$
 \delta(x)=a,\qquad x(a)=b,\qquad x(b)=c.
$$

For each further marked $d>c$ some such row must satisfy $x(i)<d$ for every level $i<c$. This includes the levels omitted from the marked list. F says $\forall k\,F(k)$.

For example, in the residue Laver table of size 32 delete 1, keep $e=0$ and mark valuation levels $0,1,2,4$. The witnesses in lexicographic order are $17,13,3,2$. Row 17 works for the quadruple. See the [original check][audit]. The interval condition ensures in particular that $x^2(i)<d$ for every $i<b$. The [triple-only construction][bare] illustrates how much easier it is to omit that condition.

## 2. A local extension property

For inaccessibles $a<b<c$, let $P(a,b,c)$ mean

$$
 \forall w<b\ \exists \gamma<c\ \forall z<c\ \exists (r,s,u)
 \quad
 \begin{cases}
 b<r<c<s,\quad z<r,\quad V_r,V_s\models\mathrm{ZFC},\\
 u:V_r\longrightarrow V_s\text{ elementary},\\
 \operatorname{crit}(u)=a,\quad u(a)=b,\quad u(b)=c,\quad u(w)=\gamma.
 \end{cases}
 \tag{2}
$$

Declare $P$ false unless the parameters are inaccessibles in the indicated order. Write $P(a,b,c;d)$ if also $s<d$ is required. For a given $w$, a bound on $u(w)$ strictly below $c$ for cofinally many source heights suffices. Regularity gives a single value on a cofinal subfamily.

The difference between (2) and $D$ matters. In (2) the input $w$ is fixed and its image stabilizes on maps of cofinal source height. In $D$ an evaluation of a function stabilizes, and the map must reach past the image of any one requested input. Its source heights may all be bounded below $\nu$.

Let $A(n)$ say there are $n$ increasing inaccessible marks such that each triple satisfies (2), with target heights strictly below the next mark after $c$ whenever there is one. All triples count, including those skipping marks. Use the theories

$$
 \begin{aligned}
 S_n &=\mathrm{ZFC}+A(\bar n),\\
 S_{<\omega}&=\mathrm{ZFC}+\{A(\bar n): n\in\mathbb N\},\\
 S_{\forall}&=\mathrm{ZFC}+\forall n\,A(n).
 \end{aligned}
$$

All three use a single fixed formula $A$. The finite lists here consist of genuine cardinals with elementary maps between full ranks. They are hypotheses for proving the theorem. The finite certificate of §1 is unchanged.

**Absoluteness.** If $V_\eta\models\mathrm{ZFC}$ is a full rank and satisfies $P$ with parameters in it, the same witnesses work in every larger full ZFC rank. The indices $w,z$ range over the same ordinals. The smaller ranks contain all the subsets, maps and satisfaction computations needed to verify a given witness there. This also proves downward transfer when all witnesses have heights $s$ strictly below the smaller height, provided the marks are present. For example, $A(n+1)$ gives a model of $S_n$ at the last inaccessible by dropping that mark. For $n=0$ the smaller assertion is vacuous.

## 3. How one evaluation gives a homogeneous set

**Theorem 1.** Under $D$ there is a normal measure $\mu$ on $\kappa$ with a set $Y\in\mu$ such that every increasing triple $a<b<c$ from $Y$ satisfies

$$
                       V_\kappa\models P(a,b,c).
 \tag{3}
$$

In particular $V_\kappa\models S_{\forall}$.

### 3.1. The failure bounds

In $V_\nu$ form

$$
 A=\{p<\kappa:P(p,\kappa,\lambda)\}.
$$

For every inaccessible $p<\kappa$ outside $A$ choose a bad input $f(p)<\kappa$ in (2). For each $\gamma<\lambda$ choose $B(p,\gamma)<\lambda$ so that every map in $V_\nu$ having the required ranks and images for $(p,\kappa,\lambda)$ and sending $f(p)$ to $\gamma$ has source height at most $B(p,\gamma)$. These choices are exactly the negation of (2). Put zero at the unused entries. Bound the second function by

$$
           g(\gamma)=\sup_{p<\kappa}(B(p,\gamma)+1)<\lambda .
$$

This uses regularity of $\lambda$. In particular the following single assertion holds in $V_\nu$.

> For every inaccessible $p<\kappa$ outside $A$, each map $v$ of the indicated type for $(p,\kappa,\lambda)$ has source height strictly less than $g(v(f(p)))$.

Apply $D$ to $f$. Obtain $\xi<\lambda$ **before** choosing the test height. Take

$$
 \max\{\kappa,\xi,g(\xi)\}<t_0<t_1<\lambda,
 \qquad V_{t_i}\prec V_\lambda\quad(i=0,1).
$$

Such heights are unbounded. Working externally, bound the witness ranks in $V_\lambda$ for all formulas and all parameters in a given smaller rank, then repeat countably often. Inaccessibility bounds each step and the supremum, and the Tarski–Vaught test applies there. This uses the satisfaction relation for the set $V_\lambda$.

Use $D$ at $t_1$, writing $j:V_r\to V_s$ for the resulting embedding. Put $R_i=j(t_i)$ and $D_i=j(R_i)$. Then

$$
 \lambda<R_0<R_1<r<\nu<D_0<D_1<s,\qquad V_{R_i}\prec V_\nu.
 \tag{4}
$$

Indeed the elementary inclusions of the $t_i$ transfer by $j$, and $R_1<r$ makes both second evaluations legitimate. All four displayed cut ranks are ZFC ranks by set satisfaction. We will use

$$
             U=j|V_{R_1}:V_{R_1}\to V_{D_1},
 \qquad      H=j|V_{R_0}:V_{R_0}\to V_{D_0}.
$$

These are elementary by relativization. The graph of $H$ belongs to $V_{D_1}$ since it is a subset of a product of two sets in that full rank. No assumption that $U$ belongs to its own target is needed.

### 3.2. The chosen measure sees good critical points

The sets $A,f,g$ belong to $V_{R_1}$. By (4), that rank agrees about the definition of $A$ and the failure bound from §3.1. If $\kappa\notin U(A)$, the transferred assertion in $V_{D_1}$ applies to $p=\kappa$ and the particular map $H$ for $(\kappa,\lambda,\nu)$. It gives

$$
 R_0 < U(g)\big(H(U(f)(\kappa))\big)
     =j(g)\big(j(\xi)\big)
     =j(g(\xi))<j(t_0)=R_0.
 \tag{5}
$$

Here $U(f)(\kappa)=\xi<\lambda<R_0$, so $H$ is defined there, and both maps are restrictions of the very same $j$. Thus $\kappa\in U(A)$.

Define $\mu=\{X\subseteq\kappa:\kappa\in U(X)\}$. This is a normal measure. All subsets and testing sequences belong to the source rank. Complements and intersections of length less than $\kappa$ give the ultrafilter and completeness laws, singletons are null, and the image of a regressive function at $\kappa$ is a fixed ordinal below $\kappa$. We have $A\in\mu$.

### 3.3. Two more applications of the same measure

For $a\in A$ let

$$
 B_a=\{b<\kappa:V_{R_1}\models P(a,b,\kappa)\}.
$$

By (4), $V_{R_1}\models P(a,\kappa,\lambda)$, hence so does $V_{D_1}$ by upward absoluteness. Since $U(a)=a$ and $U(\kappa)=\lambda$, this is exactly the test $\kappa\in U(B_a)$. Thus $B_a\in\mu$.

For $b\in B_a$ let

$$
 C_{ab}=\{c<\kappa:V_{R_1}\models P(a,b,c)\}.
$$

Now $V_{D_1}\models P(a,b,\kappa)$ by the same upward argument. Both $a,b$ are fixed, so $C_{ab}\in\mu$. These set definitions use separation by the formula $P$ inside $V_{R_1}$. The satisfaction notation describes the sets externally.

Fill unused indices with $\kappa$. Intersect $A$ with the diagonal intersection of the $B_a$ and the diagonal intersection indexed by $b$ of $\bigcap_{a<b}C_{ab}$. Normality and completeness give $Y\in\mu$. For $a<b<c$ in $Y$, membership of $b$ gives $b\in B_a$ and membership of $c$ gives $c\in C_{ab}$. Hence every increasing triple in $Y$ satisfies $P$ in $V_{R_1}$.

Finally $V_\kappa\prec V_\lambda$ because $j|V_\kappa$ is elementary into $V_\lambda$ and fixes everything in its domain. Transferring that elementary inclusion by $j$ gives $V_\lambda\prec V_\nu$. Together with (4) these give $V_\kappa\prec V_{R_1}$. This proves (3). In particular we did not have to push a common family of maps across a gap between consecutive images.

### 3.4. Bounding the targets by the next mark

For each triple in $Y$, (3) and Collection in $V_\kappa$ give a bound below $\kappa$ on the heights of a set of witnesses to (2) covering all its quantifiers. Starting with three marks in $Y$, repeatedly choose the next one in $Y$ above every bound for the finitely many triples already selected. The previous strict bounds persist. For any prescribed finite length this gives witnesses in $V_\kappa$ to $A(n)$. Its natural numbers are the ambient natural numbers, so it satisfies $S_{\forall}$. In fact the same recursion gives an $\omega$-sequence of marks inside $V_\kappa$, by regularity of $\kappa$. The entire measure-one set $Y$ need not belong to $V_\kappa$.

## 4. The tree construction used in the proof

Here are the imports from [the upper audit, U1–U2][audit], [the earlier embedding construction, §§3–4][old] and [the check for possibly singular ZFC ranks, §4][cut]. The shapes of the products and the ranks of raw trees matter below.

At width $l$ the marker is $l$. Each label $x$ in $\mathcal L_l$ acts on ordinals through $l$ by enumerating its mask in increasing order up to the length $q$ of that enumeration and returning $l$ on the remaining inputs. Write $\delta(x)$ for its first moved point, with default $l$. The full mask gives the unique identity $e$. A proper label has $q<l$, a finite iterate taking its first move to the marker, and a well-founded raw tree with child rule $C_x$ on $\mathcal L_q$. With $R_v$ denoting restriction to width $v$, the product is

$$
                  x*y=C_x(R_q y)\quad(x\ne e),\qquad e*y=y.
 \tag{6}
$$

The algebra is left distributive, $x*e=e$, and

$$
          (x*y)\circ x=x\circ y,\qquad \delta(x*y)=x(\delta(y)).
 \tag{7}
$$

Restriction is a surjective homomorphism, composes, and clips actions and first moves at the new marker. Padding to a larger width keeps a proper raw tree unchanged and replaces saturated outputs by the larger marker. It also preserves products and takes the identity to the identity. A cut at $a<l$ fixes the inputs below $a$ and saturates from $a$ on.

We use three further properties.

1. Each finitely generated subalgebra is finite. In the proof, restriction to a proper row’s length gives only finitely many inputs by induction on width. From finitely many roots only finitely many children per node can then be used. Well-foundedness and finite branching give finiteness.
2. Full ZFC ranks compute the algebras at smaller widths correctly. The recursion uses all subsets of sets already constructed inside the rank, including the tests of well-foundedness. At an inaccessible $c$, $\mathcal L_t\in V_c$ for $t<c$, and $\mathcal L_c\subseteq V_c$ element by element. For the endpoint, proper masks are bounded in $c$ and each proper node has fewer than $c$ children. Child induction and regularity bound their raw codes. In particular any single tree at width $c$ has fewer than $c$ descendants, counting children at all finite depths. Indeed each proper node has length $q<c$ and at most $|\mathcal L_q|<c$ children. Count each finite depth using regularity and then take the countable union.
3. For $u$ in (2) and $b<l<r$, put $m=u(l)$. The root at width $m$ with mask $u\,''l$ and rule $y\mapsto u(y)$ on $\mathcal L_l$ is legal. Here and below the graph of a rule is formed externally to the rank map. At a prefix $v\le m$ the mask length is $q_v=\operatorname{otp}(u\,''l\cap v)$, with $v\le u(q_v)$. For $v>a$ the rule there is $y\mapsto R_v u(y)$ on $\mathcal L_{q_v}$. Indeed $R_v u(y)=R_v u(R_{q_v}y)$ for inputs of sufficient width. Relativization gives the product and mask tests at image points. At widths at most $a$ the restricted child inputs are fixed individually, including at $a$ by the inaccessible endpoint fact. This is the prefix calculation in [the earlier construction][old]. No inaccessibility of $r$ or $s$ is needed.

Padding the last root to any common width $L\ge m$ gives a candidate $x$ with

$$
 \delta(x)=a,\quad x(a)=b,\quad x(b)=c,\quad x(c)=L,\qquad
 x(i)=u(i)<m\quad(i<l).
 \tag{8}
$$

In (8) and in the selection argument, $l$ denotes the mask length. If a next mark $d$ exists then $m<s<d$. At width $c$ the first omitted point of the enumeration is $u(b)=c$, so $R_c x$ has length exactly $b$. Its products are

$$
                  (R_c x)*y = u(R_b y)\qquad(y\in\mathcal L_c).
 \tag{9}
$$

In fact $R_b y\in\mathcal L_b$ and its image belongs to $\mathcal L_c$ by elementarity. Equation (9) is an equality of trees. Also $R_v x$ is already determined at every $v\le b$. It is the identity for $v\le a$ and the cut at $a$ for $a<v\le b$.

## 5. Coordinating the rows

**Theorem 2.** ZFC proves $\forall n\,(A(n)\to F(n))$.

Fix marks witnessing $A(n)$. For each triple and each $w<b$ choose $\gamma$ and a set of witnesses in (2) with this image of $w$ and cofinally many source heights. Collection and Choice suffice. Allow all $b<l<r$ for the corresponding candidates (8). Choose a common width $L$ strictly above all marks and all the collected target heights. Include the identity and the cuts at each mark. There will also be exactly one generator for each triple.

At any stage a completion is a choice of one remaining candidate per triple. Write $G$ for the generated algebra of such a completion. If the list of restricted generators at $v$ is fixed, then $R_v[G]$ is fixed too, since it is the algebra generated by that list. It is finite by local finiteness.

Process the marks in increasing order. Each row is prepared at its second mark and chosen at its third mark. At a mark $t$ first choose all rows ending there, then prepare all rows whose second mark is $t$. Here are the two operations and the induction justifying the order.

### 5.1. What to retain at the second mark

When a row for $(a,b,c)$ is prepared, the whole algebra $G_b=R_b[G]$ is already fixed. To check this, inspect the other generators.

* Rows whose third mark is at most $b$ have already been chosen, including those just chosen at $b$.
* A row with second mark strictly below $b$ and third mark strictly above $b$ has already had its restriction to $b$ fixed by the preparation rule below.
* A row with second mark at least $b$ has fixed restriction there by the cut calculation following (9).

The cuts and identity are fixed throughout. These observations also cover the earliest stages, when there are no previous choices.

Choose $w<b$ with $G_b\subseteq V_w$ using finiteness and the inaccessible endpoint fact. In (2) take the family for that $w$. Thus $u(w)=\gamma<c$ is fixed while the available lengths $l$ are cofinal in $c$. For every $y\in G_b$,

$$
                               u(y)\in V_\gamma.
$$

Thin the family so as to fix simultaneously

* the entire tuple $(u(y):y\in G_b)$, and
* $R_v x$ at every marked $v<c$.

There are fewer than $c$ possibilities. Indeed $|V_\gamma|<c$, each $\mathcal L_v$ for $v<c$ has size less than $c$, and there are only finitely many entries. Since $c$ is regular, one class still has lengths cofinal in $c$. Retain that class. No restriction at $c$ itself was used in this pigeonhole argument.

### 5.2. Why all ordinary inputs at the third mark have a common bound

At $t=c$ exactly the rows ending at $c$ may have variable restrictions to $c$. All earlier rows are chosen. Later rows either had their restriction to $c$ fixed in §5.1 or still have second mark at least $c$ and give the prescribed cut or identity.

At width $c$ take a finite list $K$ consisting of the fixed generators there, the identity, and the tuples of children retained in §5.1 for all rows ending at $c$. Let $T$ consist of those trees and all their descendants, allowing every child input. Thus $|T|<c$. The trees in $T$ are fixed for all remaining choices.

**Claim.** For any completion, every element of $R_c[G]$ lies in $T$ or is one of the variable roots $R_c x$ for triples ending at $c$.

Induct on a product term. The claim holds at the generators. If the left factor is the identity, return the right factor. If it is a proper member of $T$, (6) returns a child, hence another member of $T$, even when the right factor is a variable root. In the remaining case the left factor is a variable root for $(a,b,c)$. The right factor $y$ belongs to $R_c[G]$, so $R_b y\in G_b$ by composition of restrictions. Equation (9) returns one of the retained children. This proves the claim, including repeated occurrences of rows that are still being chosen.

Consequently the set

$$
  \{\delta(y):y\in T,\ \delta(y)<c\}
      \ \cup\ \{a:(a,b,c)\text{ is a marked triple for some }b\}
 \tag{10}
$$

has size less than $c$ and contains every first move below $c$ in every possible final algebra. For the latter statement use clipping of first moves under $R_c$. The variable roots themselves contribute just their prescribed first moves. Regularity bounds (10) strictly below $c$.

For each row ending at $c$ now choose a retained candidate with length $l$ strictly above (10). These choices can be made independently. For every realized $i<c$, (8) gives $x(i)<m<d$ if $d$ is the next mark. Each later fourth mark gives a weaker inequality. The previous restrictions fixed at all earlier marks persist. This proves the induction and completes the choices.

### 5.3. Reading off the required finite table

The resulting $G$ is finite. Every generator satisfies $x^3(\delta(x))=L$ by (8) or the cut and identity laws, where powers on ordinals denote composition. By (7)

$$
       (x*y)^3(\delta(x*y))=x\big(y^3(\delta(y))\big).
$$

The property propagates to every row. The only first move equal to $L$ is the identity’s. Monotonicity, fixation below the first move and (7) now give

$$
 L_x^3(y)=e
 \quad\Longleftrightarrow\quad x^3(\delta(y))=L
 \quad\Longleftrightarrow\quad \delta(x)\le\delta(y).
$$

This is a total preorder with exactly the realized first moves as levels. The cuts realize all marks. The induced action is the same one by (7). Hence §5.2 verifies the full-domain test on the actual finite chain and proves Theorem 2.

## 6. Comparison over PA

### 6.1. Cutting the previous upper embedding

Use the definitions in [the upper argument, §7][old] and [the endpoint argument, §7][cut]. The assertion $B$ supplies inaccessible $\kappa<\lambda<\alpha<\nu<\beta$ and an elementary $v:V_\alpha\to V_\beta$ of critical point $\kappa$ with $v(\kappa)=\lambda$, $v(\lambda)=\nu$, and $\sup v\,''\lambda<\alpha$. It additionally requires $V_\beta$ to see the old cofinal extension family for these images. Write $B^-$ for the condition obtained by deleting this last requirement.

Under $B$, in $V_\beta$ the common restriction $h$ of the old family has $\sup h\,''\lambda<\nu$. A member with source above this supremum witnesses $B^-$ there. Under $B^-$ set $\theta=\sup v\,''\lambda$. The restriction

$$
                    u=v|V_\theta:V_\theta\to V_{v(\theta)}
$$

belongs to $V_\beta$. We have $V_\theta\prec V_\nu$ by taking the union of $V_{v(t)}\prec V_\nu$ over the cofinal $t<\lambda$ with $V_t\prec V_\lambda$. In particular $V_\theta$ satisfies ZFC and its target does too. This gives $B_0$ in $V_\beta$.

Precisely, $B_0$ asserts there are inaccessible $\kappa<\lambda<\nu$, ordinals $\lambda<\theta<\nu<\sigma$ and an elementary $u:V_\theta\to V_\sigma$ between full ZFC ranks with the same critical point and images and $\theta=\sup u\,''\lambda$. Under $B_0$ we obtain

$$
                         V_\sigma\models T_D.
 \tag{11}
$$

For any $f:\kappa\to\kappa$ take $\xi=u(f)(\kappa)$. Given $t<\lambda$, choose $\lambda<r<\theta$ above $u(t)$ with $V_r\models\mathrm{ZFC}$. Such ranks are cofinal by the same union argument, using the original images of elementary cuts below $\lambda$. Now $u|V_r:V_r\to V_{u(r)}$ lies in $V_\sigma$ and witnesses the required instance with that $\xi$. Every $f$ in $V_\sigma$ is in the source $V_\theta$. The individual restrictions suffice to verify the formula inside $V_\sigma$.

There is another intermediate level if one wants it. The [endpoint review, §§1–2][frag] gives a rank model of $\mathrm{Frag}_{\rm top}$ from $B_0$. In that hypothesis all the smaller maps extend a common $h$ on $V_\lambda$ and their source heights are cofinal in $\sup h\,''\lambda$. Their target heights are below a single ZFC rank $V_D$ in the review’s notation. This rank satisfies our hypothesis by taking $\xi=h(f)(\kappa)$ and a small map reaching past $h(t)$. No comparison with the weaker $J$ of the [one-column paper][cut] follows from this reasoning.

### 6.2. The recursive union

Theorem 1 gives $T_D\vdash R(S_{\forall})$ via a transitive rank model. Theorem 2 gives $S_{\forall}\vdash F$. Moreover,

$$
 S_{\forall}\vdash R(S_{<\omega}),\qquad
 \mathrm{PA}\vdash R(S_{<\omega})\to F.
 \tag{12}
$$

For the first assertion, an arbitrary proof from the recursive union uses only finitely many instances $A(\bar n)$. Take a bound $N$ on their indices. Inside $S_{\forall}$ use $A(N+1)$. The rank at the last mark satisfies ZFC and every instance used, by §2 and passage to initial sublists. The proof is sound in that rank, which has the same integers. This works uniformly for all proof codes, without a truth predicate for the universe.

For the second assertion, fix the ZFC derivation of Theorem 2. Appending the axiom with index $n$ and instantiating the theorem yields an $S_{<\omega}$ proof of $F(\bar n)$. The operation on proof codes is primitive recursive with correctness provable in PA. The table test is primitive recursive, so the resulting sentences can be put uniformly in arithmetic $\Sigma^0_1$ form. Reflection gives the single assertion $\forall n\,F(n)$. In particular the upper comparison does not infer a single proof in the recursive union from its proofs at individual numerals.

For each rank-model result, use the fixed proof of soundness in the larger theory to turn any proof of an arithmetic halting assertion in the smaller theory into a proof of it in the larger one. This transformation is verifiable in PA. It gives the longer chain

$$
 \begin{aligned}
 R(T_B)&\Rightarrow R(T_{B^-})\Rightarrow R(T_{B_0})\Rightarrow R(T_D)\\
       &\Rightarrow R(S_{\forall})\Rightarrow R(S_{<\omega})\Rightarrow F
 \quad\text{over PA}.
 \end{aligned}
 \tag{13}
$$

For a reflection arrow $R(T)\Rightarrow R(T')$, $T$ proves $R(T')$. A PA reversal would make $T$ prove its own consistency, assuming the standard arithmetic interpretations, contradicting the second incompleteness theorem if $T$ is consistent. The same argument rules out $F\to R(S_{\forall})$ under consistency of $S_{\forall}$. It leaves the last arrow of (13) open in reverse.

The old comparison with the Laver period benchmark continues to apply. The [earlier upper proof][old] obtains a rank model of $T_B$ from almost 2-hugeness and a rank model of that theory from 2-hugeness. With [Hu’s Theorem A][hu], if ZFC with an $n$-huge cardinal for each $n$ is consistent, PA cannot prove $F\to\mathrm{LT}$, since that theory proves F and LT implies its consistency. No new LT equivalence is assumed in the proofs of Theorems 1 and 2.

## 7. How much strength is still being used?

This section concerns the upper hypotheses only. It is independent of (13).

### 7.1. A quick lower estimate on the cost of this method

One map $u$ as in (2) gives $V_a\prec V_b\prec V_c$ by the same two elementarity steps as in §3.3. Form

$$
       W=\{X\subseteq\mathcal P(b):u\,''b\in u(X)\}.
$$

The seed has order type $b=u(a)$, so $W$ concentrates on subsets of $b$ of order type $a$. It is fine by membership of all image points, normal by evaluating a regressive choice at the seed, and $a$-complete by fixation of shorter index sets. These tests and the measure have rank below $c$. Thus $V_c$ sees $a$ huge with target $b$.

For every $\eta<b$, $V_c$ therefore sees a huge target for $a$ above $\eta$. By $V_b\prec V_c$ the same is true in $V_b$ for each such $\eta$. Thus $V_b$ sees $a$ superhuge. Applying $V_a\prec V_b$ once more, for every $\zeta<a$ there is a superhuge cardinal above $\zeta$ in $V_a$. Already $S_3$ gives a rank model with a proper class of superhuge cardinals.

### 7.2. A sharper estimate using long extenders

For each fixed standard $n\ge 1$, the same argument gives a proper class of $C^{(n)}$-ultrahuge cardinals in $V_a$. Here the terminology is [Tsaprounis, Definitions 3.1 and 4.1][ultra]. For a requested $\eta>a$ one requires an embedding $i$ with critical point $a$, $i(a)>\eta$, closure of its target under $i(a)$-sequences, containment of $V_{i(\eta)}$ in that target, and $\Sigma_n$-correctness of $i(a)$ in the ambient universe. Use the set formulation by long extenders. Here is the local argument to justify the extra containment and closure.

Fix $a<\eta<b$ and choose $\eta<\tau<b$ of cofinality greater than $a$, for example a regular cardinal in $(\eta,b)$. Put $\delta=u(\tau)<c$, with $\operatorname{cf}(\delta)>b$ by transfer and fullness. Use the seed $Z=u\,''b$ together with arbitrary finite tuples of additional seeds from $V_\delta$. For a tuple $\vec y$ of length $m$, the corresponding ultrafilter on $\mathcal P(b)\times V_\tau^m$ is

$$
       X\in E_{\vec y}\quad\Longleftrightarrow\quad
                         (Z,\vec y)\in u(X).
$$

All subsets being tested belong to $V_r$. The entire system is in $V_c$ since its indices and its component measures have ranks bounded below $c$. We explain why it witnesses the required property **over $V_c$**, though $u$ need not be there.

* Coordinate projections give coherence. The direct limit uses representatives $[\vec y,F]$ for functions belonging to $V_c$ on the displayed index sets. Any countably many finite supports can be coded into one further seed in $V_\delta$ since its cofinality is greater than $b$. The coordinate decoding functions use the corresponding sequence and tuple codes on $V_\tau$, and their images decode the new seed. The resulting common ultrafilter is countably complete by elementarity. This proves well-foundedness by ruling out a descending sequence in a common ultrapower. Equivalently one can use the countable intersection test on the original sets, whose sequence is in $V_r$. The system gives the usual elementary ultrapower $i$ of $V_c$ by Łoś and collapse.
* On the initial segment of that ultrapower of rank below $i(b)$ the evaluation map into $V_c$ is $[\vec y,F]\mapsto u(F)(Z,\vec y)$. Representatives there can be changed to $V_b$-valued functions, all in $V_r$, so the evaluation preserves and reflects membership and equality by the definition of $E$. Its image contains $V_\delta$ by the seed projections. Consequently the collapse fixes this entire part of the image by induction on rank. In particular $i(a)=b$, $i(\eta)=u(\eta)$, the critical point is $a$, and $V_{i(\eta)}$ is contained in the target. The identity projection on the first coordinate is the seed $i\,''b$ by fineness and normality, even when considered in the full ultrapower.
* For closure, take a $b$-sequence of representatives, with functions $F_\rho$ and finite supports $\vec y_\rho$ for $\rho<b$. The list of supports is a single seed in $V_\delta$. At an input $(X,v)$ use the function returning, in increasing order of $\rho\in X$, the values $F_\rho(X,v(\operatorname{otp}(X\cap\rho)))$, with defaults on ill-formed codes. Here $v$ is a code for a list of tuples. In the ultrapower the first coordinate enumerates $i\,''b$ and the second decodes the support list. Its $\rho$-th output is precisely $[\vec y_\rho,F_\rho]$ by projection. More explicitly, in the defining measure for the comparison with that representative, $u(\rho)$ has index $\rho$ in $Z$, and decoding there returns exactly $\vec y_\rho$. This comparison uses only coordinate tests in $V_r$, even when the functions $F_\rho$ have high rank. The sequence of functions and the combining function are available in $V_c$ by inaccessibility.

The arguments are the long-extender tests inside $V_c$, with the needed facts about the system verified externally. Compare [Tsaprounis, §§3–4][ultra]. Since $V_b\prec V_c$, the target ordinal $b$ has the required correctness in $V_c$ for each fixed degree. Now reflect existence of a witness for each $\eta<b$ to $V_b$, using the first-order extender formula. Thus $V_b$ sees $a$ as $C^{(n)}$-ultrahuge. Reflect as in §7.1 to obtain the proper class assertion in $V_a$.

In particular the step of using even one such full rank map is expensive. Reaching an upper bound near plain hugeness will require a different source of rows, assuming the relevant consistency hypotheses. Neither estimate implies any large-cardinal lower bound on F.

## 8. What fails if the agreement is dropped?

Delete the requirement $j(f)(\kappa)=\xi$ from $D$ and call the remaining assertion $D^-$. It asks only for three fixed inaccessible cardinals and, for every $t<\lambda$, one of the displayed maps reaching past $j(t)$.

There is a precise limit on any attempt to repeat the proof with $D^-$. In (5), one would first have to choose $t_1$ and only then learn the value $j(f)(\kappa)$ used to set the lower bound on $t_1$. Taking a supremum over $\lambda$ possible answers could give $\lambda$ itself. More decisively,

$$
             S_3\vdash D^-,\qquad
             S_4\vdash R(T_{D^-}).
$$

Indeed (2) at $w=t$ lets us take $z=\gamma$, giving $u(t)<r$. Four marks put such a triple in the rank at the fourth mark. Thus, assuming consistency, $T_{D^-}$ cannot prove even $A(4)$. It cannot give Theorem 1 by any argument. Over PA, $R(T_{D^-})$ cannot imply $R(S_{<\omega})$ assuming consistency of $S_4$, since $S_4$ would prove its own consistency.

This also exposes a useful test for the one-column hypothesis $J$. It supplies a rank model of $D^-$ via the family in its clause (2), since one can fix $z=0$. Its top embedding and its shorter embeddings need not agree on the evaluation in (5). I have no deduction of $D$ from $J$ or converse. I have no counterexample to $T_{D^-}\vdash F$.

### Open next steps

**First open implication to try.** Can $T_{D^-}$ prove F directly? A positive answer would lower the reflection bound strictly below $R(S_{<\omega})$. Any such proof must avoid the four-mark conclusion $A(4)$. One target is a construction with restricted trees whose domains contain just the finitely generated algebras used at width $b$ in (9). It would have to show closure under products when the right input varies, the specific case handled by the descendants in §5.2.

**Checks worth repeating.** Verify the two different source cuts in (5), the use of upward absoluteness for each diagonal intersection in §3.3, and the order of choices at a mark serving simultaneously as a second and a third mark in §5. A separate review of the long-extender calculation in §7.2 would be useful. The main upper theorem and strictness proofs do not depend on it. I reran the size-32 example by the residue recursion, testing closure, left distributivity, the preorder and the induced actions after removal of 1. The ordinary inputs below 2 go to 1 and 2 under row 17. This is a finite check only.

**Prior work and scope.** The closest finite precedents are [Van Name’s permutative LD systems][vn], [Hu’s Laver table work][hu] and the [project review][review] of the triple and one-generator comparisons. The use of $j(f)(\kappa)$ is related to [Perlmutter’s clearance][clear], which takes a supremum over functions for a given embedding. Here we first choose a function, then require one evaluation to stay fixed across maps with different reaches. The reflection argument in [Tsaprounis, Theorems 3.4 and 4.3][ultra] uses normal measures and local rank maps in the same part of the hierarchy. The new use here of a single stable evaluation is to defeat a bound on every possible source for one failed input and then obtain simultaneous triples. The searches leave priority open.

**Decision — continue.** Keep the finite problem fixed. No general model construction, extra rule or certificate has entered the table. The interval condition still does real work. What makes the proof work is that every product with a varying leftmost row immediately enters a fixed set of child trees, unless the term simply returns the row itself. The remaining question is how much of the full rank-embedding construction that control actually requires.

[old]: ../exact-structural-reflection/F-almost-2-huge-upper.md
[cut]: ../columns-and-reflection/C-endpoint-upper.md
[frag]: ../columns-and-reflection/C-endpoint-referee.md
[audit]: ../full-domain-triples/reports/F-upper-bound-audit.md
[bare]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[review]: ../../../literature/f-hugeness/F-hugeness-literature-review.md
[vn]: https://arxiv.org/pdf/1812.02761#page=19
[hu]: https://hexagonmath.org/pdf/2612.03816v1
[clear]: https://arxiv.org/abs/1307.7387
[ultra]: https://myria.math.aegean.gr/~ktsap/ultrahuge_cardinals.pdf
