> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-variable-prefixes, commit 9eabcf9c7bd3, path jobs/2026-12-27-f-variable-prefixes/single-maps.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped; one heading and the subtitle reworded. Not peer reviewed.

# Full-domain triples with one map per triple

27 December 2026 · Paper proof and open next steps · [Previous paper](README.md) · [Criteria](../../../method/criteria.md)

## Result

Let $A(n)$ be the cofinal extension hypothesis of [§2 of the previous paper](README.md). Write $T_X=\mathrm{ZFC}+X$, and write $R$ for uniform arithmetic $\Sigma^0_1$ reflection. This note gives a condition $I(n)$ on $n$ inaccessible marks with **one rank map per triple**. For $n\ge3$,

$$
 \mathrm{ZFC}\vdash A(n)\ \longrightarrow\
     \exists\eta\;(V_\eta\models T_{I(n)}),
 \qquad
 \mathrm{ZFC}\vdash I(n)\ \longrightarrow\ F(n).
 \tag{1}
$$

In the first formula $n$ is a parameter in the model. Both proofs are uniform in $n$. Thus at the **same fixed index**, $R(T_{A(n)})$ strictly implies $R(T_{I(n)})$ over PA if $T_{A(n)}$ is consistent. With $S$ and $J$ the recursive unions of the $A$ and $I$ axioms respectively, we get

$$
            \mathrm{PA}\vdash R(S)\ \longrightarrow\ R(J)\
                                    \longrightarrow\ F.
 \tag{2}
$$

I have no proof that the first arrow of (2) is strict. There is a second, separate result. The much lower $D^-$ from the previous paper supplies arbitrarily long lists satisfying the new inequalities for all triples whose **first two marks are consecutive**, with arbitrary third mark. Section 5 identifies a specific failure of the natural way of filling in the missing triples.

Neither result proves F from a huge or a superhuge cardinal. Section 6 explains the obstacle to doing that with these particular maps, and gives tests for alternatives.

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

## 2. The new hypothesis

Call $u$ a map for $(a,b,c)$ if $a<b<c$ are inaccessible and

$$
 \begin{gathered}
  u:V_r\longrightarrow V_s\text{ is elementary},\quad
  b<r<c<s,\quad V_r,V_s\models\mathrm{ZFC},\\
  \operatorname{crit}(u)=a,\qquad u(a)=b,\qquad u(b)=c .
 \end{gathered}
$$

All ranks are full. Write $r_u,s_u$ for the heights. All references to elementary maps and substructures of sets use set satisfaction.

For $I(n)$ take $n$ increasing inaccessible marks. At each mark $d$ put two limit ordinals

$$
             d_{\rm prev}<\ell_d<h_d<d ,
$$

omitting the lower bound at the first mark. For each marked triple $a<b<c$, choose one map $u$ for that triple. Ask that

$$
   u(h_b)<\ell_c<r_u,\qquad
   \sup u\,''b<h_c,\qquad
   s_u<\ell_{c_{\rm next}}\quad\text{if there is a next mark}.
 \tag{3}
$$

For each intervening mark $b<d<c$, require a substructure $X=X_{u,d}\prec V_{s_u}$ containing every element of $u\,''V_b$ as well as $c$ and $d$. It may depend on $d$. Require

$$
              \sup(X\cap d)<\ell_d\qquad (b<d<c,\ d\text{ marked}).
 \tag{4}
$$

One may take $|X|=b$ by shrinking inside $X$. There is no substructure condition for consecutive triples. There is always room to bound the suprema individually by regularity. Simultaneous choice is the substance of the assertion.

Here is why there are two bounds. At $c$ the restriction of the new generator can have a code of rank well above its length $\ell_c$. Its children that occur in products must have first moves below $\ell_c$. The larger $h_c$ stores the generator itself when a later row acts on it. Requiring $\sup u\,''b<r_u$ instead would already lead back to the expensive endpoint argument of [§6.1](README.md).

## 3. Proof of (1) and (2)

### 3.1. From the maps to F

We use the raw tree algebra of [§4](README.md) and [the upper audit][audit]. At width $v$ a proper tree acts by enumerating its mask and then returning the marker $v$. Its first move is $\delta$. Multiplying a proper tree on the left returns its child at the restriction of the right input to the length of the mask. The identity returns the right input. Restriction $R_v$ clips first moves and is a homomorphism. Padding a proper tree leaves its raw code unchanged. At inaccessible $v$ every member of $\mathcal L_v$ has raw rank below $v$, and $\mathcal L_z\in V_v$ for $z<v$.

For each $u$ take the generator $x$ at width $m=u(\ell_c)$ with mask $u\,''\ell_c$ and child rule $y\mapsto u(y)$ on $\mathcal L_{\ell_c}$. Pad to a common width $L$ above all target heights and all marks. Include the identity and the cuts at the marks. Denote the generated algebra by $G$. It is finite by local finiteness. Put $G_d=R_d[G]$. We claim

$$
 G_d\subseteq V_{h_d},\qquad
       y\in G_d,\ \delta(y)<d\quad\Longrightarrow\quad\delta(y)<\ell_d.
 \tag{5}
$$

First check the generators at $d$.

* If $c<d$, the proper code before padding belongs to $V_{s_u}$, hence to $V_{\ell_d}$. Its external graph is a subset of the product of $\mathcal L_{\ell_c}$ and $u(\mathcal L_{\ell_c})$, both in the full target rank. Its width is below $\ell_d$.
* If $d\le b$, the restriction is the identity or the cut at $a$, as computed in [§4](README.md). Every surviving cut at an earlier mark has raw rank below $\ell_d$. The same applies to the separately included cuts.
* If $d=c$, the restriction has length $b$, mask $u\,''b$ and children $u(y)$ for $y\in\mathcal L_b$. Each $y$ has rank below $b$, so the child ranks belong to $u\,''b$. By (3) the whole raw code is in $V_{h_c}$. Its first move is $a$.
* If $b<d<c$, the whole restricted code belongs to $V_{\ell_d}$. Its mask is $u\,''b\cap d$, bounded by (4). Put $q=\operatorname{otp}(u\,''b\cap d)\le b$. The child at $y\in\mathcal L_q$ is $R_d u(y)$ from width $u(q)\ge d$. Each $y\in V_b$, including when $q=b$. Both $u(y)$ and $u(q)$ belong to $X$, using $u(b)=c$ in the endpoint case. Restriction and the rank of its result are definable in the full rank $V_{s_u}$ from these parameters and $d$. The result is in $\mathcal L_d$, hence its rank is in $X\cap d$. The input ranks are bounded by $b$. Thus the mask and all pairs of the child graph have a common rank bound below $\ell_d$. This argument needs no regularity at $q$.

Finite increments for pairing and forming the graph are harmless because the bounds $\ell_d,h_d$ are limit ordinals and the suprema are strictly below them. Proper products are raw subtrees of the left factor. Induction on terms already proves the first part of (5) at every mark.

For the second part, fix $d$. Every proper restricted generator belongs to $V_{\ell_d}$ except possibly the ones ending at $d$. For such a generator the exact product formula from [§4, equation (9)](README.md) is

$$
            (R_d x)*(R_d Y)=u(R_b Y)\qquad (Y\in G).
$$

The first part of (5) puts $R_bY$ in $V_{h_b}$. Its image is in $V_{u(h_b)}\subseteq V_{\ell_d}$. By term induction every proper member of $G_d$ is one of the exceptional generators or has raw rank below $\ell_d$. In the latter case its first move is below $\ell_d$, since fixation up to $\ell_d$ would make the mask contain that entire ordinal and have rank at least $\ell_d$. The exceptional generators have first move $a<\ell_d$. This proves (5).

By clipping, all realized first moves $i<c$ of $G$ satisfy $i<\ell_c$. Therefore the row for $a,b,c$ sends every such $i$ to $u(i)<m<s_u$, below the next mark whenever one exists. It sends $a$ to $b$ and $b$ to $c$.

Finally each generator sends its first move to $L$ in three iterations. The tree identities $(x*y)\circ x=x\circ y$ and $\delta(x*y)=x(\delta(y))$ propagate this assertion to products. As only the identity has first move $L$, monotonicity and fixation below the first move give $L_x^3(y)=e$ exactly when $\delta(x)\le\delta(y)$. The cuts realize the marks and the tree actions are exactly the induced actions. This proves $F(n)$.

### 3.2. Extracting all the maps inside a single ZFC rank

Recall that $A(n)$ gives $n$ inaccessible marks and, for each triple and each $w<b$, cofinally high sources $r_u<c$ with **fixed** $u(w)<c$. Targets must be below the next mark after $c$ if present.

First replace each family by maps admitting a larger target ZFC rank. Given a demand $z<c$, take $b<r'<c$ above $z$ with $V_{r'}\prec V_c$. Such cuts are cofinal by inaccessibility, bounding existential witnesses for all formulas with parameters in successive smaller ranks and taking the limit after countably many steps. Choose an original map $v$ with $r_v>r'$. Use $u=v|V_{r'}$ with target $V_{v(r')}$. Relativization gives elementarity, and satisfaction for the set $V_{r'}$ transfers, so both ranks satisfy ZFC. The value at $w$ is preserved, and $s_u<s_v$ with $V_{s_v}\models\mathrm{ZFC}$. Keep the outer height $s_v$ with each candidate. Choose also substructures $X_{u,d}$ as in §2 for each candidate and each intervening mark, initially without the inequalities (4). Downward Löwenheim–Skolem gives size $b$ since $|V_b|=b$. These choices can all be made on sets by Collection and Choice.

Process the marks $d$ from left to right.

1. Each triple with $b<d<c$ already has a cofinal family prepared at $b$. Thin it to give a constant $\sup(X_{u,d}\cap d)$. This supremum is less than $d$ since $|X_{u,d}|=b<d$ and $d$ is regular. There are fewer than $c$ possibilities, so some class still has cofinal source heights in $c$.
2. Choose $\ell_d$ above the preceding mark, all the constants just obtained, all target heights of previously finalized maps, and the fixed $u(h_b)$ values for the families ending at $d$. All these are below $d$. For each family ending here choose one of its maps with source height above $\ell_d$.
3. Choose $h_d$ above $\ell_d$ and all $\sup u\,''b$ for the maps just selected. These suprema are below $d$ by regularity. Both cuts can be taken to be limit ordinals.
4. Prepare each family whose middle mark is $d$ by using the preceding construction with $w=h_d$.

This gives (3) and (4). Take $\eta$ to be the largest retained outer height $s_v$ among the finitely many selected maps. Every selected $u$, including its graph and substructures, belongs to $V_\eta$ since $s_u<\eta$ and both ranks are ZFC ranks. The largest mark is below $\eta$ when $n\ge3$. Fullness makes all the tests absolute. This proves the rank-model assertion of (1) with exactly the original number of marks.

### 3.3. Reflection

For fixed $n\ge3$, $T_{A(n)}$ proves $R(T_{I(n)})$ by (1), and PA verifies the resulting proof translation. A PA reversal would make $T_{A(n)}$ prove its own consistency. For (2) use the uniform proof of $A(n)\to I(n)$ by upward absoluteness, with the cases below 3 immediate. This replaces every $I$ axiom used in a $J$ proof by an $S$ derivation. Instantiating §3.1 produces a $J$ proof of each arithmetic $\Sigma^0_1$ sentence $F(\bar n)$ uniformly in $n$. Both proof operations are primitive recursive with correctness provable in PA. This proves (2).

The distinction matters. To verify all $J$ proofs at once using the model argument, one would need to handle an arbitrary maximum index inside $S$. The recursive union has each standard axiom separately. The fixed-index strictness proof does not supply that uniform assertion.

## 4. Free choice of the last two marks under a weaker hypothesis

Let $D^-$ assert that there are three fixed inaccessible cardinals $\kappa<\lambda<\nu$ such that for each $t<\lambda$ some map $j$ for $(\kappa,\lambda,\nu)$ has $j(t)<r_j$. There is no agreement condition across maps. Write $F_{\rm adj}$ for F when the required triples $a<b<c$ have $a,b$ consecutive in the list of marks. Keep **all** choices of $c$ and of the fourth mark, and the full interval test on actual levels.

**Theorem.** $\mathrm{ZFC}+D^-\vdash F_{\rm adj}$. In fact a single increasing $\omega$-sequence below $\lambda$ satisfies §2 for every required triple. Consequently $\mathrm{PA}\vdash R(T_{D^-})\to F_{\rm adj}$.

This hypothesis is strictly lower on the previous reflection scale. $A(3)$ gives $D^-$ directly by taking a fixed image of $t$ and a source above that image. $A(4)$ gives a rank model at its last mark. Thus $R(S)$ implies $R(T_{D^-})$ over PA, and a reversal would contradict consistency of $T_{A(4)}$ as in [§8](README.md). The result here concerns a restriction of F.

### 4.1. The central embedding and a supply of families

Choose the least possible $\nu$ in $D^-$, with witnesses $\kappa,\lambda$. Write $P_w(a,b,c)$ for the existence of a family of maps for $(a,b,c)$ with sources cofinal in $c$ and one fixed value of $u(w)$, where $w<b$. There is no next-mark requirement in this notation. The ambient rank in which $P_w$ is evaluated matters.

In $V_\nu$ define $g:\lambda\to\lambda$ as follows. For $\gamma<\lambda$, and each inaccessible $p<\kappa$ and $w<\kappa$ for which $P_w(p,\kappa,\lambda)$ fails, bound the source heights of all maps for $(p,\kappa,\lambda)$ with $u(w)=\gamma$. Such a bound exists by failure of $P_w$. Choose $g(\gamma)$ strictly above all those heights over all failing pairs. Regularity of $\lambda$ suffices.

Take $\kappa<t_0<t_1<\lambda$ with $V_{t_i}\prec V_\lambda$. Apply $D^-$ at $t_1$ and put $R_i=j(t_i)$ and $D_i=j(R_i)$. Then

$$
 \lambda<R_0<R_1<r_j<\nu<D_0<D_1<s_j,\qquad V_{R_i}\prec V_\nu .
$$

Use the elementary restrictions $U=j|V_{R_1}:V_{R_1}\to V_{D_1}$ and $H_0=j|V_{R_0}:V_{R_0}\to V_{D_0}$. The graph of $H_0$ belongs to $V_{D_1}$. These are the two cuts of [§3.1](README.md). We can impose any bounded list of lower bounds below $\lambda$ on $t_0$ before making these choices.

For any $w<\lambda$ with $g(w)<t_0$ we have

$$
                    V_{D_1}\models P_w(\kappa,\lambda,\nu).
 \tag{6}
$$

Indeed the defining bound for $g$ holds in $V_{R_1}\prec V_\nu$. Its transfer under $U$ would, in case of failure at $(\kappa,w)$, apply to $H_0$ and give

$$
           R_0<U(g)(H_0(w))=j(g(w))<j(t_0)=R_0.
$$

Let $\mu=\{B\subseteq\kappa:\kappa\in U(B)\}$ and $W=U(\mu)$. The first measure belongs to $V_{R_1}$ by fullness. Both are normal measures on their respective cardinals, with all relevant subsets and sequences present.

First do this construction with $t_0>g(0)$. There is an unbounded set $T\subseteq(\kappa,\lambda)$ of inaccessibles $t$ such that $P_0(t,\lambda,\nu)$ holds in the ambient universe. Indeed let $B=\{p<\kappa:P_0(p,\kappa,\lambda)\}$ in $V_{R_1}$. By (6), $\kappa\in U(B)$, so $U(B)\in W$. Its members above $\kappa$ work by upward absoluteness. Keep $T$ from this first construction.

Here is the reason the same $T$ can be used with **different** choices of $j$ later. In any new construction, if $t\in T$ and $t<t_0$, then every map $k$ for $(t,\lambda,\nu)$ has $s_k\le D_0$. Otherwise $V_{s_k}$ contains $H_0$. For each $w<t$ it therefore sees a map for $(\kappa,\lambda,\nu)$ reaching beyond its value at $w$, since $H_0(w)<R_0$. Pull this assertion back by $k$ separately for each $w$, using fixation of $\kappa,w$ and the images of $t,\lambda$. This gives maps for $(\kappa,t,\lambda)$ in $V_{r_k}$ reaching beyond their values at every requested $w<t$. Fullness makes these witnesses genuine, contradicting minimality of $\nu$ since $\lambda<\nu$. Thus all these maps, and a witnessing family for $P_0(t,\lambda,\nu)$, are in $V_{D_1}$. For the family one can bound the ranks of all the graphs by $D_0$ plus a fixed finite increment.

### 4.2. Histories and the two future marks

A history is a finite list of inaccessible marks with the cuts and selected maps of §2 for all triples with consecutive first two marks. Retain the following additional data for each such triple ending at $c$.

* A set $\mathcal U_{ab,c}$ of maps for $(a,b,c)$ with cofinal source heights in $c$, sharing a fixed value $\gamma_{ab,c}=u(h_b)<\ell_c$.
* Every member satisfies (4) at every intervening mark. The selected map is a member with $r_u>\ell_c$ and $\sup u\,''b<h_c$.

At each mark require that the entire previous history have rank below $\ell_c$. This puts all earlier target heights below $\ell_c$ as needed. Substructures can be quantified over when testing a map. They need not be stored. Before three marks there are just the marks and cuts. Extension preserves the old history exactly.

For $z<\xi$ let $\varphi(z,\xi,p)$ say that $p\in V_z$ is a history and can be extended first by $z$, with the enlarged history in $V_\xi$, and then by $\xi$ in the ambient universe. Both new marks must be inaccessible. Write $\psi(z,\xi,\zeta,p)$ for the analogous three appends $z,\xi,\zeta$, with the first enlarged history in $V_\xi$, the second in $V_\zeta$, and the third in the ambient universe. These are fixed first-order formulas.

### 4.3. Extending through the central point

For each $p\in V_\kappa$ with $V_\nu\models\varphi(\kappa,\lambda,p)$, choose one such two-step extension in $V_\nu$. We can arrange that for a $t_p\in T$,

$$
             \max\big(\{\kappa\}\cup\{\gamma_{ab,\lambda}\}_{a,b}\big)
                       < t_p <\ell_\lambda<h_\lambda<\lambda .
 \tag{7}
$$

First choose $t_p$ above the finitely many fixed images. Then raise $\ell_\lambda$ above $t_p$, reselect the maps ending at $\lambda$ from their cofinal families, and raise $h_\lambda$ above their suprema. This leaves their earlier substructure tests unchanged. All this takes place with witnesses in $V_\nu$.

Now make the final construction of §4.1 with $t_0$ above all these $t_p$ and all $g(h_\lambda)$ for these choices. There are at most $\kappa$ histories to consider, so this is possible. In $V_{D_1}$ we claim that at $z=\kappa$,

$$
 \forall p\in V_z\quad
 \big( V_\nu\models\varphi(z,\lambda,p)
               \ \Longrightarrow\ \psi(z,\lambda,\nu,p)\big).
 \tag{8}
$$

Take the prepared extension for $p$. To append $\nu$ we need families for each consecutive pair in the list through $\lambda$. The new pair $(\kappa,\lambda)$ has $P_{h_\lambda}(\kappa,\lambda,\nu)$ by (6). There is no intervening mark for this pair.

For all older pairs we can use one map $k$ for $(t_p,\lambda,\nu)$ in $V_{D_1}$ with source high enough to contain the entire history through $\lambda$. Such sources are cofinal in $\nu$ by the last paragraph of §4.1. For each old pair $a,b\le\kappa$ consider its family $\mathcal U_{ab,\lambda}$.

For each member $u$ choose a substructure of $V_{s_u}$ of size $b$ containing $u\,''V_b$ pointwise and containing $t_p,\lambda$. Thin the family to a fixed bound $\rho<t_p$ on the supremum of these substructures below $t_p$. This is possible by regularity of $t_p$ and $t_p<\lambda$. The thinned family and the assertion that such substructures exist are available in $V_{r_k}$. Indeed that rank contains the original family, all its subsets, and the full ranks of its targets with their subsets. The bound can be chosen separately for each old pair.

Take $k$ of the thinned family **as a set**. Its sources are cofinal in $\nu$. The common value at $h_b$ is still $\gamma_{ab,\lambda}$ by (7), since $k$ fixes both ordinals. Earlier tests (4) transfer unchanged. At the new intervening mark $k(t_p)=\lambda$ the transferred substructure has supremum at most $\rho<t_p<\ell_\lambda$. Here we use the permission for a different substructure at each intervening mark. Thus every old pair has its required family at $\nu$ as well. The argument does not presume that the pointwise images of the old sources are cofinal.

Choose $\ell_\nu$ above the rank of the previous history and the finitely many new common values. Pick one map per family with source above $\ell_\nu$. Choose $h_\nu$ above $\ell_\nu$ and their suprema in (3), using regularity of $\nu$. These operations take place in $V_{D_1}$ and prove (8).

### 4.4. Two uses of the measure

Use the measures $\mu$ and $W$ from the final choice in §4.3.

**First**, the set of $z<\lambda$ satisfying (8) in $V_{D_1}$ belongs to $W$. Form $X$ in $V_{R_1}$ by the same test on $z<\kappa$, with $\kappa,\lambda$ replacing $\lambda,\nu$. Then $U(X)$ is precisely the stated set. By (8), $\kappa\in U(X)$, so $X\in\mu$ and $U(X)\in W$.

**Second**, for every $p\in V_\lambda$,

$$
 \{z<\lambda: V_\nu\models\varphi(z,\lambda,p)\}\in W
 \quad\Longleftrightarrow\quad
 V_{D_1}\models\varphi(\lambda,\nu,p).
 \tag{9}
$$

To prove it, take any $p\in V_\kappa$ and form $B_p=\{z<\kappa:V_\lambda\models\varphi(z,\kappa,p)\}$ in $V_{R_1}$. Since $U(p)=p$,

$$
 B_p\in\mu
 \ \Longleftrightarrow\
 V_\nu\models\varphi(\kappa,\lambda,p)
 \ \Longleftrightarrow\
 V_{R_1}\models\varphi(\kappa,\lambda,p).
$$

The last equivalence uses $V_{R_1}\prec V_\nu$. Thus $V_{R_1}$ satisfies the universal statement for all $p\in V_\kappa$, with the last occurrence of $\varphi$ read directly in its universe. Apply $U$ to that universal statement to get (9). This step permits parameters above $\kappa$ in the later recursion.

Start with the empty history, for which the right side of (9) holds. At each step choose $z$ in the intersection of the two measure-one sets, above the previous marks. By (8) we have a single three-step extension in $V_{D_1}$. Retain its first step as the new history $p'\in V_\lambda$. The remaining two steps witness the right side of (9) for $p'$. Recursion proves the theorem. The same final $U,W$ work throughout this recursion. Applying §3.1 with only the requested generators proves $F_{\rm adj}$.

## 5. Why the second mark is harder to move

There are two distinct obstructions to upgrading §4.

**Inside the central extension.** Suppose the history in (8) already has a mark $a<\kappa$. Full I would require a map $v$ for $(a,\lambda,\nu)$ with $v(h_\lambda)<r_v$. This is impossible in $V_{D_1}$. Indeed $h_\lambda>\kappa$, so for each $w<\kappa$ that rank would see a map for $(a,\lambda,\nu)$ reaching beyond its value at $w$. Apply elementarity of $U$ separately to each assertion. Both $a$ and $w$ are fixed, and the result in $V_{R_1}$ is a map for $(a,\kappa,\lambda)$ reaching beyond its value at $w$. Together these contradict minimality of $\nu$. This rules out even the single-map version of this particular three-step extension.

**Inside the resulting algebra.** Take five successive marks $a<b<c<d<f$. Let $x$ be the generator for $(a,b,c)$ from $u$, and $y$ the generator for $(b,c,d)$ from $k$. A natural candidate for $(a,c,d)$ is $z=y*x$. Indeed the tree identities give

$$
             \delta(z)=a,\qquad z(a)=c,\qquad z(c)=d .
$$

But if $u(t)\ge\ell_c$ for some $t<b$, this candidate necessarily fails the interval test. The raw code of $x$ has rank below $s_u<\ell_d$. Thus the product is the padded $k$-image of this code, with length $k(\ell_c)$. Since $k$ fixes $t$,

$$
      z(b)\ \ge\ z(t)=k(u(t))\ \ge\ k(\ell_c).
$$

Also $z(b)<z(c)=d$ by strict increase within the mask. Set $i=z(b)$. This level is realized since $\delta(z*\mathrm{cut}_b)=i$. Yet $z(i)=L$ since $i$ is beyond the domain of the mask enumeration. In particular $z(i)$ is not below $f$.

So success of this product would require $\sup u\,''b\le\ell_c<r_u$. This already gives the endpoint construction of [§6.1](README.md) by restriction at $\sup u\,''b$. The earlier paper uses inaccessible ambient heights for $B^-$, but this particular restriction only needs full ZFC ranks and the inaccessible marks. Indeed the images of the elementary cuts below $b$ give a cofinal chain of elementary cuts in $V_c$, and the union is $V_{\sup u\,''b}$. In fact the candidate **always fails on the sequence of §4**. Otherwise $u$ itself would have $u(t)<r_u$ for every $t<b$, giving $D^-$ with third cardinal $c<\lambda<\nu$ in contradiction to minimality. This last contradiction needs no endpoint lemma.

Neither obstruction rules out other rows in the algebra or other constructions from $D^-$. In particular neither proves a nonimplication between the two finite principles.

## 6. What to change to approach hugeness

### 6.1. The cost of full ranks

Even a single map from §2 yields a rank model with a proper class of superhuge cardinals, as in [§7.1](README.md). Briefly, $V_a\prec V_b\prec V_c$ by restriction and transfer. The ultrafilter on $\mathcal P(b)$ derived from the seed $u\,''b$ is fine, normal and $a$-complete, and concentrates on subsets of order type $a$. All tests and the measure itself are in $V_c$. Thus $V_c$ sees $a$ huge with target $b$. For every $\eta<b$, existence of a huge target for $a$ above $\eta$ reflects to $V_b$. Then $V_b$ sees $a$ superhuge, and for each $\zeta<a$ existence of a superhuge cardinal above $\zeta$ reflects to $V_a$. This measures the price of **one proof method**. It gives no corresponding lower bound on F.

### 6.2. The missing input in a small graph

Consider an attempted representation in which the finite levels are actual ordinal points, rows act increasingly up to saturation with their true critical points, and products satisfy $(Y*X)\circ Y=Y\circ X$. Suppose $X$ witnesses $(\kappa,\lambda,\nu)$ through the next mark $\rho$ and $Y$ witnesses $(h,\rho,\sigma)$, where

$$
                  \kappa<\lambda<h<\nu<\rho<\sigma
$$

are marked. Then $X(h)<\rho$, hence $Y(X(h))<\sigma$. Thus $Y*X$ must be ordinary at $Y(h)=\rho$ and, by monotonicity, at $h$.

If $X$ is stored as a graph $G$ of size less than $h$ in the source of a genuine elementary map $Y$ of critical point $h$, the transported graph $Y(G)=Y\,''G$ cannot contain an input at $h$. Smaller ordinals are fixed and every ordinal at least $h$ goes strictly above it. A product given just by that transported graph with missing entries saturated is therefore impossible. This test applies to pointwise transport under the stated size and action assumptions. A representation that supplies new inputs in gaps must be analyzed separately.

There is a related issue for a standard huge ultrapower $j$ on $\mathcal P(\lambda)$ with critical point $\kappa$ and $j(\kappa)=\lambda$. Put $\nu=j(\lambda)$. In the ambient universe $|\nu|\le 2^\lambda$ when the measure concentrates on sets of order type $\kappa$ and $\lambda$ is inaccessible. Indeed these sets have cardinality $\kappa$ and there are at most $\lambda^\kappa=\lambda$ of them, so functions from this support to $\lambda$ suffice to represent all ordinals below $\nu$. Suppose an internal nonprincipal measure on an ordinal $p$ with $\lambda<p\le\nu$ is to be extended to an ambient $\lambda$-complete ultrafilter on $p$. Such an extension would still be nonprincipal since all singletons are internal. Its ultrapower has critical point at least $\lambda$ and at most $|p|$, the latter by the identity seed or a bijection with the cardinal of $p$. No measurable cardinal strictly above $\lambda$ is at most $2^\lambda$, by the strong limit property. Hence the critical point must be $\lambda$, losing fixation of $\lambda$. This calculation requires no GCH. It rules out this direct lift when fixation is needed.

## 7. Open next steps

* **Next question.** Can the finite conclusion of §4 imply full F over PA? For the specific construction, try to create a row for $(a,c,d)$ that supplies an ordinary value at the generated input $z(b)$ of §5. Merely multiplying the two adjacent generators incurs the endpoint cost there. For a bound near one huge cardinal the first target should be a representation that fills the gap of §6.2 without using any full map of §2.
* **Checks.** These are paper arguments. I reran the size-32 check, including the quotient and interval tests. For review, the sensitive points are the re-choice of $j$ after fixing $T$, taking the image of a family as a set in §4.3, and the universal transfer in (9). The proof of (1) is independent of §4.
* **Context.** The [earlier proof](README.md), the [hugeness review][review], [Van Name][vn] and [Hu][hu] are the nearest project and literature comparisons. The specific issue here is bounding a generated level at which an application product runs out of inputs. No priority claim is made. The previous conditional separation from the LT benchmark over PA continues to apply.

**Decision — continue.** The finite definition has not changed. The restricted conclusion in §4 isolates one missing step. The interval test remains essential, as the [triple-only construction][bare] and the explicit failed product in §5 illustrate.

[audit]: ../full-domain-triples/reports/F-upper-bound-audit.md
[bare]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[review]: ../../../literature/f-hugeness/F-hugeness-literature-review.md
[vn]: https://arxiv.org/pdf/1812.02761#page=19
[hu]: https://hexagonmath.org/pdf/2612.03816v1
