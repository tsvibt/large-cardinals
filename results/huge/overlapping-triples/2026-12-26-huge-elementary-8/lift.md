> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-8/lift.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader (Claude, claude-opus-5-6), as part of the proof of P in [the construction](README.md), assuming the earlier notes named in its header, which are drafts. Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-p-elementary-construction-summary.md](../../../../reviews/2026-12-31-claude-p-elementary-construction-summary.md).

# The lift on normalized arrows

This is the induction from an exponent table $B$ ending at $N$ to a table $A_N$ ending at $2^N$. We use the [endpoint properties](endpoints.md) of $B$ and the [doubling and generator argument][gen] for the output. The main issue is the mixed equation in [§5 of that argument][gen]. We prove it by composing maps between *different* stages. Among exponent rows with two visible moves we use only those whose second move reaches the current endpoint.

## 1. Projections in the exponent table

Use $e$ for the identity, $K_a$ for a cut, $U_a=L_{K_a}$ for its left action and $K_\infty=e$. A row $x$ has level $d(x)$ and level action $x(r)$. The input has the table laws, transports cuts, and has unique cuts and unique single jumps $s_k$ sending $k$ to $N$ for $k<N$. Write

$$
 P_k=L_{s_k}\quad(k<N),\qquad P_N=1,\qquad B_k=P_k B.
$$

The endpoint properties used here are

* $B_k=\{e,K_N\}\cup\{x:d(x)<k,\ U_N x=U_k x\}$,
* if $x(t)=N$ then $L_x$ factors through $P_t$.

If $x(t)=\infty$ and $t<N$, then $x*s_t=e$, so $L_xP_t=L_x$ already. In general $P_kP_l=P_k$ for $k<l$, by this calculation with $x=s_k$ or by $P_l=1$. Also $U_N P_k=U_k$ by $K_N*s_k=K_k$ and $U_k U_N=U_k$. Cuts compose at the smaller index by distributivity. Applying $U_l$ to $U_N x=U_k x$ for $k<l$ gives $U_l x=U_k x$, hence $B_k\subseteq B_l$. These are nested subalgebras. Their inclusions stretch the endpoint. For $k<N$ we have $P_k^2=U_NP_k=U_k$ since $s_k*s_k=K_N$. Thus $P_k$ acts on its image $B_k$ as $U_N$, sending $K_N$ to $e$. In particular the inclusions are not sections of the projections.

In $B_i$ write the levels as $0,\ldots,i-1,N,\infty$, viewing $N$ as the endpoint at position $i$. A proper $x\in B_i$ with $d(x)<i$ kills input $i$ in the ambient table. Indeed, the outputs on $0,\ldots,i-1$ lie at levels of $B_i$, and if $x(i)$ were finite, those $i$ earlier outputs would all have to lie below $i$, impossible since one of them moves up. Thus $L_xP_i=L_x$ and its range lies in $B_i$. The projection from $B_i$ to $B_j$ for $j<i$ is $P_j$ restricted to $B_i$, while projection to the same stage always means the identity.

## 2. Arrows and the labels to be added

In each $B_i$ retain $e$, cuts, jumps $s_k$ to $N$ for $k<i$, and all remaining rows $x$ satisfying

$$
 b=x(d(x))<i,\qquad x(b)\in\{N,\infty\}.
$$

Call these the tight rows at $i$. Throughout the proof the exceptional single jumps refer only to jumps to $N$. For such a row, including the exceptional types, put

$$
 t=\#\{r<i:x(r)<i\}.
$$

Write $x:t\to i$. Its endpoint flag $\epsilon_x$ is 1 if the input at position $t$ goes to $N$, and 0 if it dies. When $t=i$ the input meant here is $N$. Only $e,K_N$ have $t=i$. For a nonexceptional row $a=d(x)<t\le b<i$. In every case the outputs on $r<t$ are strictly increasing and below $i$. All projections to earlier stages preserve tightness. A finite first move below the projected endpoint either persists with its second move lost, or the first move itself becomes terminal or disappears. This follows by transporting the two moves through $P_j$.

There is a homomorphism $\bar x:B_t\to B_i$ determined by

$$
 \bar x P_t=L_x\qquad(t<i).
$$

It exists by §1 and surjectivity onto $B_t$. At $t=i$ take the identity or $U_N$ on $B_i$ according as $x=e$ or $K_N$. This convention makes $\bar x P_t=L_x P_i$ valid in all cases. Its level action is exactly the arrow. Indeed, a preimage under $P_t$ of a label below the endpoint has that same level, and a preimage of the last cut has level $t$ when $t<N$. The case $t=N$ uses the identity projection. It takes tight rows to tight rows. Indeed, applying the homomorphism to the critical level and its two successive images shows that a first move below $t$ stays below $i$ and its second move is terminal or lost. A single jump becomes a single jump or a cut by uniqueness. In particular $\bar s_t$ is inclusion, and for $K_t$ with $t<i$ the map is inclusion after $U_N$.

For $r<t$, put $l=x(r)$. By strict increase $P_l x$ has source $r$ and takes its endpoint to $N$. We will repeatedly use the prefix law
$$
 P_l \bar x=\overline{P_l x}\,P_r \quad\text{on }B_t.
$$
Indeed, after precomposing with $P_t$, both sides are $L_{P_l x}P_l$, since $P_lP_i=P_l$, $P_rP_t=P_r$ and the projections are homomorphisms. This includes $r=l$, when $P_l x=e$.

The output stages $A_i$ use the [four-element base and doubled core][double] and the tags of [the generator argument, §1][gen]. Denote projections by $\pi_k$, stretches by $E_{k,i}:A_k\to A_i$ (successive $I_u$ with $u$ the old top cut), ordinary inclusions by $\iota_{k,i}$, and the last cut action on $A_k$ by $C_k=L_{K_{2^k}}$. A placement either stretches the endpoint or clips it and then includes. Equivalently it is

$$
 E_{k,i} C_k^{1-\epsilon},
$$

since on clipped labels stretch and inclusion agree. Also $C_i E_{k,i}=E_{k,i} C_k$. These facts follow directly from the $I$ identifications. The maps between completed stages are homomorphisms, and the maps into the current core are available before verification of the new rows as in [§3][gen].

Assign a label $R_i(x)$ to each tight row, using these rules.

1. Send $e$ to $e$ and the cut at position $a$ to $K_{2^a}$, including $a=i$.
2. For $s_t$ with $t<i$ use $E_{t+1,i}J(\ell_t)$, where $\ell_t$ is the bottom jump of $A_t$.
3. For any remaining $x\in B_{i-1}$ use $E_{i-1,i}R_{i-1}(x)$. This same formula holds for the special types in $B_{i-1}$ as well.
4. For all other tight rows $f$ use a new $R_i(f)=Y_{f,e}$. Call these rows active. Use
   $$
   q(f)=U_N f,\qquad b_f=R_{i-1}(P_{i-1} f).
   $$
   The first move of $q(f)$ remains below $i$. If $q(f)\in B_{i-1}$, then $U_N f=U_{i-1}f$ by §1, so $f$ itself belongs to $B_{i-1}$, a contradiction. Thus $q(f)$ is active, $q^2=q$ and $b_{q(f)}=b_f$, using $P_{i-1}U_N=P_{i-1}$. The levels of both indices and both predecessors correspond to the same $a=d(f)<t\le i-1$.

The labels $R_i(x)$ have level $2^{d(x)}$ with the endpoint and identity conventions of rule 1. For every tight row we have the label identities

$$
 \pi_k R_i(x)= R_k(P_k x)\quad (k<i),\qquad
 C_i R_i(x)=R_i(U_N x). \tag{1}
$$

For active labels this is the tag definition and projection formula. For a stretched label use $\pi_{i-1} E_{i-1,i}=C_{i-1}$, $P_{i-1}x=U_N x$ on $B_{i-1}$ and the clipping law one stage earlier. For the adjacent jump $J(\ell_{i-1})$ the projection is the old last cut and the clip is $J(K_0)$, as required. Cuts and identity follow directly. Iterate the adjacent projection equality using $P_kP_l=P_k$.

## 3. Maps on the output stages

For each arrow $x:t\to i$ we construct a map $H_x:A_t\to A_i$ with

$$
 L_{R_i(x)}=H_x\pi_t. \tag{2}
$$

For $e,K_N$ use $1,C_i$. For $s_t$ use $E_{t,i}$, and for $K_t$ with $t<i$ use $E_{t,i}C_t$. These have (2). For the adjacent jump this is $J(\ell_t)*z=I_u(\pi_t z)$ from the tag rules. A subsequent stretch uses the lower $I$ rule. The adjacent cut $J(K_0)$ gives $I_e(\pi_t z)$ in exactly the same way. For other inherited rows use $E_{i-1,i} H_x^{\rm old}$, with the same source $t<i-1$ as at the old stage. Again (2) follows by the lower rule.

If $t>0$ put $j=x(t-1)<i$. Then $x'=P_j x:t-1\to j$ hits its endpoint. Put $h=H_{x'}$ from the previous induction, with the identity allowed. On the doubled core of $A_t$ the formula is

$$
 H_x=E_{j+1,i} C_{j+1}^{1-\epsilon_x}\,\Delta h . \tag{3}
$$

This defines the core values for active $x$. For the other arrows it agrees with the preceding definitions. Indeed cuts and single jumps have $j=t-1$ and $h=1$, and stretching an inherited arrow composes the placements. The base $t=0$ requires only the special types.

Inductively $h$ is a homomorphism preserving cuts, 0 on levels, the last level and the bottom jump, and strictly increasing on ordinary levels. In the record notation of [§4][gen], $h=L_{R_j(x')}\iota_{t-1,j}$ by (2) at stage $j$. Thus the [doubling lemma][double] applies. The core level map sends $2^r$ to $2^{x(r)}$ for $r<t$ and takes $2^t$ to $2^i$ or infinity according to the flag. It fixes the initial interval below $2^{d(x)}$ for proper rows, by induction on (3) or directly for the special types. The two blocks in (3) give strict increase through all inputs below $2^t$. The bottom jump goes to the bottom jump if the flag is 1 and to $K_0$ otherwise. In these statements only cuts and core labels need to have been evaluated so far.

For an active $x$ and a source family $g$ active at $t$, set

$$
 y_g=R_i(\bar x g),\qquad
 H_x(Y_{g,p})=H_x(J(p))*y_g . \tag{4}
$$

Use (2) and its tagged version $L_{Y_{x,p}}=L_{J(p)}H_x\pi_t$ to define new left actions, initially on canonical representatives as in [§1][gen]. Equations (3)–(4) need only core and upper actions on the target. For nonactive $x$ we already have $H_x R_t(g)=R_i(\bar x g)$ on these same generators. This follows for single jumps and cuts by §2 and (1), and for inherited arrows by the previous stage and stretching. Thus (4) applies to every arrow once upper products are preserved.

## 4. Prefix and exceptional tags

We follow [§§3–4 of the generator proof][gen], in particular its order of verification. Call a map admissible if it preserves cleanliness and products with a clean left operand, in the sense there. The old stages are complete, and core and upper actions have the preliminary properties of that proof.

For any active source family $g$ at $t$, we have

$$
 \pi_j y_g=R_j(P_j\bar x g)=R_j(\overline{x'}\,P_{t-1} g)=h(b_g). \tag{5}
$$

The middle equality is the prefix law of §2 at $r=t-1$. The final equality uses the previous stage's equivariance, proved in §5 below. In particular $d(y_g)<2^j$, since $d(b_g)<2^{t-1}$ and $h$ takes the old endpoint to $2^j$.

For the three exceptional tags in (4) check the identifications as follows.

* The top cut tag maps under $H_x J$ to the current last cut or to $e$. It gives $R_i(\bar x U_N g)$ by (1), since $\bar x$ transports the top cut.
* The bottom jump tag maps to the single jump label of rule 2 at $j$, or to $K_{2^j}$ if the flag is 0. Its action on $y_g$ gives $E_{j,i} C_j^{1-\epsilon_x} h(b_g)$ by (5). This is exactly (3) on $I_u(b_g)$.
* The zero cut tag maps to $K_{2^j}$ and gives $E_{j,i} C_j h(b_g)$, which is (3) on $I_e(b_g)$.

Thus (4) respects all tag identifications by the upper composition argument of [§4][gen]. That argument now proves admissibility of $H_x$ and the prefix formula $\pi_j H_x=h\pi_{t-1}$. In detail, upper products are preserved by composing the tags, the prefix formula extends from (5) and the core to all tags by preservation of upper products, and the lower core rows use only this prefix. The level calculation from §3 therefore extends to the whole source. We have not used left distributivity of the unfinished target. All new left translations on canonical representatives are now admissible as well.

## 5. Equivariance, clipping and projection

For every tight $y\in B_t$ we claim

$$
 H_x R_t(y)=R_i(\bar x y). \tag{6}
$$

This has already been checked on active generators. For cuts and identity use cut transport. For $t>0$, restriction of (3) to the stretched copy of the preceding stage gives

$$
 H_x E_{t-1,t}=E_{j,i} C_j^{1-\epsilon_x} H_{P_jx}. \tag{7}
$$

On the exponent side, for $y\in B_{t-1}$ regarded as an element of $B_t$ the corresponding formula is

$$
 \bar x y= U_N^{1-\epsilon_x}\,\overline{P_j x}\,y
 \quad\text{in } B_j\subseteq B_i. \tag{8}
$$

To prove it, choose $Y$ with $P_{t-1}Y=y$ and choose $T$ with $P_t T=s_{t-1}$. Such a $T$ exists by nesting. Thus $y=P_t(T*Y)$. Now $\bar x(s_{t-1})$ is $s_j$ or $K_j$ by transport and uniqueness. Hence

$$
 \bar x y=(\bar x s_{t-1})*(\bar x P_tY)
   =U_N^{1-\epsilon_x}P_j L_x P_iY
   =U_N^{1-\epsilon_x}\,\overline{P_jx}\, P_{t-1}Y .
$$

Here $P_j L_x P_i=L_{P_jx}P_j$ since $j<i$. Therefore (7), (8), (1) and the previous stage prove (6) for inherited labels. For $y=s_{t-1}$ itself apply (3) to $J(\ell_{t-1})$, as for the bottom jump tag. This exhausts the cases.

We next prove the equalities of maps needed for projection and clipping. In each case it suffices to check the core and $R_t(g)$ for all active $g$, by admissibility and [the generation argument][gen]. For clipping, provided $d(x)<i$, we have

$$
 C_i H_x=H_{U_N x}. \tag{9}
$$

The source is unchanged and on the core this just sets the flag to 0. On generators use (6) and $\overline{U_N x}=U_N\bar x$, obtained by composing $L_xP_i$ with $U_N$ and applying left distributivity. In this calculation $(U_N x)*(U_N P_i Y)=(U_N x)*P_iY$ because $U_N x$ is proper and kills $N$.

For projection we need the following for active $x$:

$$
 \pi_{i-1}H_x=H_{P_{i-1}x}\pi_{t'},\qquad
 t'=\#\{r<i-1:(P_{i-1}x)(r)<i-1\}. \tag{10}
$$

If $j=i-1$, then $t'=t-1$ and this is the prefix formula. Otherwise $t'=t$, the lower target is still $j$, and the new flag is 0. On the core this follows from (3) since the last stretch projects to a clip and $P_jP_{i-1}=P_j$. On generators use (1), (6) and

$$
 P_{i-1}\bar x g=\overline{P_{i-1}x}\,g.
$$

As in (5) this follows by taking $P_tG=g$ and using the normalized maps. Thus (9)–(10) give both equations (6) of [the generator proof][gen] on its entire domain, by composing with the source projections. The proof there now gives (2) and its tagged version for **all** presentations, and makes the output projection a full homomorphism. This step precedes the mixed equation.

## 6. Composition on the core

Suppose $x:t\to i$, $y:u\to t$ and $z:u\to i$ are tight arrows satisfying

$$
 \bar x\bar y=\bar z. \tag{11}
$$

We prove

$$
 H_xH_y=H_z. \tag{12}
$$

Equation (11) includes the level maps, since all positions are represented by cuts. In particular $\epsilon_z=\epsilon_x\epsilon_y$. On the added generators (12) follows at once from (6). What remains is the doubled core. We give the details because a composition may skip many doubling stages.

For each $r<t$, set $l=x(r)$. Iterating (7) gives

$$
 H_x E_{r,t}= E_{l,i} C_l^{1-\epsilon_x} H_{P_l x}. \tag{13}
$$

In fact every subsequent normalized prefix $P_j x$ hits its endpoint and $P_lP_j=P_l$ for $l<j$. The clips commute with stretching. These identities only use (3) on the core and the base cases.

If $u=0$ then $A_0$ consists of identity, the two cuts and the bottom jump. On the last of these the composite gives the bottom jump exactly when both flags are 1, and $K_0$ otherwise, proving the formula. Suppose $u>0$ and put $k=y(u-1)$, $m=x(k)=z(u-1)$. On the core of $A_{k+1}$ we have

$$
 H_x E_{k+1,t} C_{k+1}^{1-\epsilon_y}
    = E_{m+1,i} C_{m+1}^{1-\epsilon_x\epsilon_y}\,\Delta H_{P_m x}. \tag{14}
$$

When $k+1=t$ this is (3), with the optional input clip passed through $\Delta$ by transport of the last cut. Otherwise apply (13) with $r=k+1$ and then (3) to $P_l x$, whose lower target is $m$ and whose flag is 1. Again clips pass through $\Delta$ and stretches. This proves (14).

The smaller arrows satisfy

$$
 \overline{P_m x}\,\overline{P_k y}=\overline{P_m z}.
$$

Indeed $P_m\bar x=\overline{P_m x}\,P_k$ on $B_t$ by the prefix law of §2. Apply this identity to (11) and use the two corresponding prefix equations at $u-1$, then surjectivity of $P_{u-1}:B_u\to B_{u-1}$. Surjectivity follows from $P_{u-1}P_u=P_{u-1}$. The induction at target $m<i$ gives

$$
 H_{P_m x} H_{P_k y}=H_{P_m z}.
$$

Composing (14) with $\Delta H_{P_k y}$ now gives (3) for $z$, since $\Delta$ acts index by index. This proves (12) on the core and hence everywhere by admissibility. We have proved composition only for triangles of tight arrows with (11). No equality of labels was inferred from equality of level actions.

## 7. The mixed equation and the new witnesses

Take active $f:t\to i$ and $g:u\to t$. Write $v=\bar f g\in B_i$. This is tight with its first move strictly below $i$, since $g$ has its first move strictly below $t$. Let $w$ be its source. Choose $G$ with $P_tG=g$ and put $D=P_iG$. In the exponent algebra take the [label composition][comp]

$$
 z=f\circ D=(f*D)\circ f=v\circ f.
$$

It belongs to $B_i$ by closure under the word reduction defining composition, and $f*D=\bar f g$ by §2. We check that $z:u\to i$ is tight. On inputs below $u$ its outputs are $f(g(r))<i$. At input $u$ and thereafter there is no output below $i$, since $P_t G=g$ implies $G(u)\ge t$. Thus $z$ has source $u$, and its critical level is the smaller of $d(f),d(g)$. If $d(f)<d(g)$ its first move is $f(d(f))\ge t$. Otherwise its first move is $f(g(d(g)))\ge g(d(g))\ge u$. In each case the first move is below $i$, so its second is terminal or lost as claimed.

Both factorizations of $z$ give triangles of the form (11):

$$
 \bar z=\bar f\bar g=\bar v\,\overline{P_w f}. \tag{15}
$$

For the first equality precompose with $P_u$ and use

$$
 L_zP_i=L_f L_D P_i
        =L_f P_i L_G
        =\bar f P_t L_G
        =\bar f L_g P_t.
$$

For the second use $L_z P_i=L_v L_f P_i=\bar v P_w L_f P_i=\bar v L_{P_w f}P_w$, since $w<i$. The source of $P_w f$ is $u$, because $v(f(r))<i$ exactly when $f(r)<w$, and $u\le w$ by strict increase. If $u=w$ this calculation uses the endpoint convention for an identity or a last cut at $w$.

By (12), (15), (1), (2) and the full projection law already proved,

$$
 \begin{aligned}
 H_f L_{R_t(g)}
 &=H_f H_g\pi_u=H_z\pi_u
   =H_v H_{P_w f}\pi_u \\
 &=H_v\pi_w H_f
   =L_{R_i(v)} H_f .
 \end{aligned}
$$

For the penultimate equality, project $H_f=L_{R_i(f)}\iota_{t,i}$ to $A_w$, where the projected multiplier is $R_w(P_w f)$. The composite $\pi_u\pi_w\iota_{t,i}$ is $\pi_u$ since $u\le t,w$. Thus the required mixed equation holds on the entire source with $y_g=R_i(v)$.

The [generator argument, §§5–6][gen] now extends the mixed equation to every tag and proves left distributivity and the table laws on $A_i$. Its first-image condition is $2^{f(a)}\ge 2^t$, already proved by tightness. Every $H_x$ is a homomorphism, completing the induction used in (3) and (12). The base has just the two exponent arrows $e,K_N$ in $B_0$, with maps $1,C_0$.

Finally, if $B$ has a witness $x:a\to b\to c$, project to $B_c$ by $P_c$. The resulting arrow has first move $b$ and second move $N$, hence is tight. Its output label in $A_c$ witnesses $2^a\to 2^b\to 2^c$. Ordinary inclusion keeps this witness at all later stages. The new triples $0\to 2^a\to 2^b$ for $a<b$ are supplied by $X_e$ at stage $a+1$ followed by endpoint stretches and ordinary inclusion. This proves the mark update $M\mapsto\{0\}\cup\{2^a:a\in M\}$.

[gen]: ../2026-12-26-huge-elementary-7/generators.md
[double]: ../2026-12-26-huge-elementary-5/README.md
[comp]: ../2026-12-26-huge-elementary-4/README.md
