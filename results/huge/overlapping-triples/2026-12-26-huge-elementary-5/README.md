> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-5/README.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# Doubling a table and adding a long crossing

[Problem P][P] · [Earlier tail construction][tail] · [Checker](check.py)

**Partial result.** There are elementary finite left-distributive tables on the marks

$$
0,1,2,4,\ldots,2^n
$$

with **every triple starting at 0**. We can prescribe an arbitrary collection of additional triples $2^i\to 2^{i+1}\to 2^{i+2}$. This is possible exactly when no two prescribed starts are consecutive. The width $2^n+1$ is optimal even for the triples starting at 0 alone.

A more general construction permits each additional triple to be

$$
2^i\to 2^{i+m}\to 2^{i+2m},\qquad m\ge 1,
$$

provided the exponent intervals $[i,i+2m]$ have disjoint interiors. Every such triple also has copies ending at any later level. We can start with any reduced base table ending at $r\ge 1$ and multiply all positive displayed levels by $r$, retaining the old table. The stage adding a long crossing is sharp given the intervening triples starting at 0.

This leaves P open. In particular we do not know how to run the construction with earlier crossings already present inside the **source** interval of a later one. The sharpness argument explains why leaving more space on the right matters there.

## 1. The bounds

We write $d(x)$ for the level of a row, $e$ for the identity at level $\infty$, $L_x(y)=x*y$, and $x(i)$ for the induced action on levels. We require $e*y=y$, $y*e=e$, left distributivity, and

$$
L_x^3(y)=e\quad\Longleftrightarrow\quad d(x)\le d(y).
$$

A triple $a\to b\to c$ means $d(x)=a,x(a)=b,x(b)=c$ for some row. Use the [action rules][laws]. Each row fixes lower levels, then increases strictly up to saturation. Every left translation transports triples by applying its level action to all three entries whenever the last stays visible.

A triple $0\to u\to v$ forces $v\ge 2u$ by counting inputs. Thus a star of all triples starting at 0 on $n+2$ marks costs at least $2^n+1$ levels. More generally if $x:r\to q\to R$ and the star includes the marks $r,2r,\ldots,2^m r=q$, transport gives

$$
x(2^{j+1}r)\ge 2x(2^j r)\quad(0\le j<m).
$$

Hence $R\ge 2^m q$. If both $r\to 2r\to4r$ and $2r\to4r\to8r$ occur then transport gives $r\to4r\to8r$, contrary to $R\ge16r$. This argument uses the specified locations of the marks even if there are extra levels afterwards.

## 2. Data used by the recursion

Take a table $B$ with levels $0,\ldots,r,\infty$, a unique element $u$ at $r$, and cuts $K_i$ for all levels, $K_r=u,K_\infty=e$. They act by fixing levels below $i$ and killing the rest. Require

$$
a*K_i=K_{a(i)},\qquad K_{a(0)}*a=K_0\quad(d(a)=0).
$$

We also use a bottom row $j$ with

$$
j*a=\begin{cases}u&d(a)=0,\\e&d(a)>0,\end{cases}
\qquad a*j=K_{a(0)}\quad(a\ne e).
$$

These data are available in any [reduced table][cuts] after adjoining $j$ if necessary. Indeed two cut rows at the same level agree in the reduction. Their left actions agree by idempotence and the canonical cut calculation. Acting on both by any multiplier gives cuts at the same level again, so they pass every term test together. Cuts are obtained by clipping a row just after its own level. Clipping a bottom row at its first image gives the cut at 0. The highest level consists of a cut alone. For a fresh $j$ use the displayed rules. Its left action preserves products since $a*b$ has level 0 precisely when $d(a)>0$ and $d(b)=0$. For a proper $a$, both $a*(j*z)$ and $(a*j)*(a*z)$ are $e$. For $a*(b*j)$ with $a,b$ old and proper use transport of cuts. If $a*b=e$, then $a(b(0))=a(0)$ since either $b(0)=0$ or $a(0)=\infty$. The comparisons follow from the new row's single move.

Let $a\circ b$ be the product obtained by reducing the two-letter word $ab$ via $ab\mapsto(a*b)a$ and deleting identities. We use the [elementary reduction proof][comp] that this is associative, $L_{a\circ b}=L_a L_b$, $(a*b)\circ a=a\circ b$, and identity-preserving homomorphisms preserve $\circ$. In particular, for proper $p$,

$$
p\circ K_0=p\circ j=K_0.
$$

Indeed either right factor first gives $K_{p(0)}$, and $K_{p(0)}*p=K_0$ also for $d(p)>0$. Also $j\circ p=j$ when $d(p)>0$, and $j\circ p=K_0$ otherwise, by $u*j=K_0$.

## 3. One doubling

The table $C=\Delta B$ ends at $2r$. Use an upper copy $J(B)$ starting at $r$, with $J(e)=e$, and [lower copies][tail] $i_t(B)$ tagged by cuts $t\in B$, including $e$. Put $i_t(u)=J(t)$ and $i_t(e)=e$. Below level $r$ identify

$$
i_e(a)=i_e(u*a)=i_t(u*a).
$$

Keep all other copies separate. An upper row acts by $J(p)*i_t(a)=i_{p*t}(a)$. Define a projection $\rho:C\to B$ by

$$
\rho J(p)=\begin{cases}u&d(p)=0,\\e&d(p)>0,\end{cases}
\qquad
\rho i_t(a)=\begin{cases}a&t=K_0,\\u*a&t\ne K_0.\end{cases}
$$

A lower row $i_t(a)$ with $d(a)<r$ acts by $i_t(a)*z=i_t(a*\rho z)$. These rules give the tail table, since $a*(u*b)=a*b$ for lower $a$. Here $\rho$ is a surjective homomorphism. For an upper left input of level $r$, a tag $K_0$ is changed and the projection is clipped by $u$. Higher inputs preserve the test for tag $K_0$. For lower left inputs the projection formula follows since $u*(a*b)=(u*a)*b$ when $d(a)<r$. The lower cuts are $i_e(K_i)$ for $i<r$ and the upper ones are $J(K_i)$ at $r+i$. Write $j_C=i_u(j)$.

**Add translations.** Put $X_h$ at level 0 for every $h\in B$. Identify $X_{K_0}=K_0^C$ and $X_j=j_C$. Use superscripts only where needed to specify the table. Define

$$
\rho X_h=\begin{cases}j&d(h)>0,\\K_0&d(h)=0,\end{cases}
\qquad
X_h*z=J(h*\rho z),\qquad J(p)*X_h=X_{p\circ h}.
$$

All lower rows still act through $\rho$, including on the newly added labels. In particular $X_e$ translates $i\mapsto r+i$ through input $r$, then saturates. It gives $0\to r\to2r$.

Here are details ensuring this works on labels.

- The two identifications agree with the new formulas by §2 and the definition of $j$. In particular the lower copy $i_u(j)$ outputs $J(u)$ precisely on inputs at level 0.
- Projection is still a homomorphism. For $J(p)*X_h$, the level of $p\circ h$ is the minimum of the two levels, and $u*j=u*K_0=K_0$. For $X_h*z$, the projection is $u$ just when $d(h)>0$ and $d(\rho z)=0$. All lower rows are now composites of homomorphisms.
- Upper multipliers preserve upper actions on the new labels since $(p*a)\circ p=p\circ a$. They preserve the lower $i_t$ rules by the old identity, using surjectivity of the old projection. For the $X_h$ rules use $L_{p\circ h}=L_pL_h$. The extra factor $L_{\rho J(p)}$ on the right has no effect since it is the identity or $L_u$ with $(p\circ h)*u=e$.
- The mask of $X_h$ has values $r+h(i)$ through input $r$ with the usual convention for infinity. The third iterate kills every input. All other masks are unchanged. Every row transports designated cuts, directly from the rules. For a bottom $i_t(a)$ the identity $K_{i_t(a)(0)}*i_t(a)=K_0^C$ follows from the same identity in $B$ if $a(0)<r$. If $a(0)=r$, the tag is killed at its own cut and $u*a=K_0$. For $X_h$ use $K_{h(0)}\circ h=K_0$, also valid for $d(h)>0$. Finally $\rho j_C=K_0$ gives $a*j_C=K_{a(0)}^C$ for lower rows, and all proper upper rows kill the tag $u$. Thus all the data of §2 persist.

The embedding $i_{K_0}$ keeps the entire old table in place. The map $i_u$ stretches just its last level to $2r$ and takes $j$ to $j_C$. More generally $i_{K_s}$ places the endpoint at $r+s$.

## 4. Lifting a homomorphism and making it a row

Suppose $h:B\to B'$ preserves the identity, cuts and bottom jump, taking levels strictly increasingly to levels, with 0 and the last level going to their counterparts. Then

$$
(\Delta h)J(a)=J(h(a)),\qquad
(\Delta h)i_t(a)=i_{h(t)}(h(a)),\qquad
(\Delta h)X_a=X_{h(a)}
$$

defines a homomorphism $\Delta B\to\Delta B'$ of the same kind. The identifications are respected since $h$ takes $u$ to $u'$ and $j$ to $j'$. Projection commutes with the map by its formulas and the preservation of level 0 in both directions. This verifies the lower rows, and preservation of $\circ$ verifies the upper rows. Its action on levels is two copies of the old increasing map, matched at the common endpoint.

Here is the step that makes such an external map act by actual left multiplication. Put $D=\Delta C$, with $C$ ending at $s$. Write $\rho:D\to C$. Suppose $F:C\to D$ is an identity-preserving homomorphism transporting cuts, and

$$
\rho F=L_b\quad\text{on }C,\qquad 0<d(b)=r<s.
$$

Assume $F$ acts on levels by fixing everything below $r$, strictly raising the rest until saturation, taking $s$ to $2s$ or infinity. Assume its first image $q=F(r)$ is finite and $F$ kills all levels strictly above $q$. Extend the action to inputs above $s$ by infinity.

Adjoin $Y_p$ at $r$ for every $p\in C$ and set

$$
\rho Y_p=\rho J(p)*b,\qquad J(a)*Y_p=Y_{a\circ p},\qquad
Y_p*z=J(p)*F(\rho z).
$$

Keep all old lower rows acting through $\rho$. The new projection is a homomorphism by $\rho F=L_b$ and preservation of composition. Consequently all lower rows, new ones included, are homomorphisms. The check for upper rows acting on $Y_p$ repeats the $X_h$ check. In detail, transport of the upper action uses $(a*p)\circ a=a\circ p$. In the $Y_p*z$ rule, the extra $L_{\rho J(a)}$ is harmless since if $\rho J(a)$ is the top cut of $C$, $J(a\circ p)$ kills its image under $F$. Old lower rows are handled by the old distributive identity and surjectivity of the old projection.

The masks of $Y_p$ are the indicated map followed by the upper row $J(p)$. These fix the prefix below $r$ and have first image at least $q$. The next step is invisible or strictly above $q$, so the third kills. These rows transport cuts, and $Y_p*j_D=K_0$ since $\rho j_D=K_0$. No new bottom or top label was added. The output again satisfies §2 and $Y_e$ has exactly the requested action.

## 5. Building the long crossing

Start at $A_0=B$, ending at $r$. Use $m$ pure doublings $A_1,\ldots,A_m$, ending at $q=2^m r$. At each subsequent stage $t=1,\ldots,m$, form $\Delta A_{m+t-1}$, apply the row construction of §4, and call the result $A_{m+t}$. Let $\pi_{j,i}:A_j\to A_i$ denote the composite of projections down to $i$, allowing the identity.

Begin with $h_0:A_0\to A_m$ stretching the endpoint by $i_u$ at each stage. There is already a row $b_0$ on $A_m$ with

$$
L_{b_0}=h_0\pi_{m,0}.
$$

In $A_1$ take $J(j)$. On $J(a)$ the formula tests $d(a)=0$. On $i_t(a)$ it changes $K_0$ to $u$ and all other tags to $e$. On $X_a$ it follows from the formula for $j\circ a$ in §2. For each further pure doubling take the stretched lower copy of this row. The lower rule gives the same identity with one more projection.

Now use

$$
h_t=\Delta h_{t-1}: A_t\longrightarrow \Delta A_{m+t-1},
\qquad F_t=h_t\pi_{m+t-1,t}.
$$

After adjoining rows, regard $h_t$ as landing in $A_{m+t}$ via inclusion. The source is a pure doubling because $t\le m$. The projection calculation is

$$
\rho F_t=h_{t-1}\pi_{m+t-1,t-1}=L_{b_{t-1}}.
$$

The level map of $h_t$ consists of $2^t$ copies of the stretch from $[0,r]$ to $[0,q]$. Explicitly $kr+i$ goes to $kq+i$ for $0\le i<r$, $0\le k<2^t$, and $2^t r$ goes to $2^t q$. Thus $F_t$ first moves $r$ to $q$ and kills inputs above $2^t r\le q$. The last input of $A_{m+t-1}$ is killed or sent to the last level of the double. Section 4 applies. Take $b_t=Y_e$. Its left action is $h_t\pi_{m+t,t}$, closing the induction.

At $t=m$ the resulting row sends $r\to q\to 2^m q$, as required. At every doubling the new $X_e$ supplies a triple starting at 0 with the last two endpoints. Endpoint replacement in subsequent doublings supplies every larger last level. This proves the star claim, and concatenating these operations, with pure doublings in any unused gaps, proves the assertions at the start. A four-element base at $r=1$ suffices. Each doubling with optional added rows uses at most $(r+5)|B|$ labels when the old endpoint is $r$. All the recursions and verifications use finite induction with elementary size bounds in the number of doublings for a fixed base.

## 6. Arbitrarily many steps followed by a single step

For a fixed level $a$, count the maximum number of consecutive steps inside a closed interval, where a step $v\to w$ may use any row $x$ with $d(x)=a$, $x(a)=v$, and $x(v)\le w$. In a table with $r=1$ from §5, put $q=2^m$ with $m\ge4$. The four marks $0,1,q,q^2$ realize all four triples. The counts are

$$
\text{maximum at }0\text{ on }[1,q]=m,\qquad
\text{maximum at }1\text{ on }[q,q^2]=1.
$$

Indeed every first-interval step at least doubles and the powers of two attain the bound. For a second-interval step put $v=x(1)\ge q$. Since $x(v)\le q^2$, transport of the intervening triples at 0 gives

$$
q^2\ge x(v)\ge x(q)\ge qx(1)=qv.
$$

Thus $v=q$ and $x(v)=q^2$. This conclusion is independent of which extra labels are present. In particular these two counts can be arbitrarily far apart even in the presence of a genuine overlap.

## 7. What is missing for P

In a prospective induction a new $r\to q\to R$ has to transport earlier rows with first move **below** $r$ but second or third point in $[r,q]$. For the first $m$ pure doublings §4 tells exactly how to transport every label. If those doublings had rows $Y_p$ added, the definition of $\Delta h$ would also need values on those rows compatible with every lower right argument. Merely copying $Y_e$ into the same place is already ruled out by the bounds for consecutive starts. For example a previous $a\to r\to q$ forces a new derivative $a\to q\to R$ and hence $R-q\ge q-a$. If the star includes all intervening powers, the stronger multiplicative bound in §1 applies to this derivative too. A promising remaining test is to insert extra target doublings between source stages and construct those derivatives with the newly available space.

Run `python3 check.py` for the first two short examples. The option `--long` also checks two consecutive applications of the construction and the crossing $1\to4\to16$. The checker tests every ordered triple for left distributivity, all comparisons, the projection and lift equations, and the specified marks. Reduction counts use partition refinement by left and right multiplication. Both runs passed, including all 873,722,816 ordered triples for the 956-label double application and 690,807,104 for the 884-label long crossing. Their reductions have 766 and 743 labels respectively.

[P]: ../2026-12-26-fixed-huge-candidates/README.md
[tail]: ../2026-12-26-huge-elementary-2/tail.md
[comp]: ../2026-12-26-huge-elementary-4/README.md
[laws]: ../2026-12-26-huge-lower/README.md
[cuts]: ../2026-12-26-huge-lower-3/copies.md
