> **Provenance.** Imported 2026-12-31. Source: branch cardinals/extendible-actions, commit 3adeee4ab89a, path jobs/2026-12-26-extendible-actions/README.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# Can a chain of jumps remember every earlier jump?

Extendible cardinals · 26 December 2026 · [Earlier cutoff experiment][earlier] · [Finite checker](check.py)

**Yes, with a sharp finite cost.** The construction below gives a finite left-distributive table in which a jump acts on earlier jumps, including their copies of other jumps. With $m$ successive steps the smallest table passing the memory test below has **$(m+1)(m+1)!$ elements**. For two steps, that is 18. For three, 96.

There are two results here, both offered as proofs for review.

- **The finite problem has an elementary solution.** Each step adds a copy of the whole previous table for each remaining label. This supplies all pairs of levels. No trajectory through three proper levels survives.
- **One extendible cardinal realizes the table by actual operations.** At each step we take the elementary image of the entire earlier algebra. The operation $F*G$ is computed by applying $F$ to a set coding $G$. A single coloring distinguishes all operators with every joint pattern. Even after passing to a finite Boolean algebra, we can retain the codes and the action on them.

The second result is the reason to study this example. The first rules out this particular finite test as a new consistency principle.

## 1. A finite question

Use just one binary operation and an element $e$. Require

$$
e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z).
$$

Require $x\le y$ iff $x*(x*y)=e$ to be a total preorder. Its equivalence classes are the levels. The last one consists of $e$ alone.

**Can we have $m+1$ proper levels $0,\ldots,m$ with the following memory property?** Put $x_i$ on level $i$ for $0\le i<m$. At each step, carry all the elements written so far to the next line by multiplying on the left by the newest one. Write $x_{i+1}$ alongside them if there is another step.

| Level | Entries for three steps |
| --- | --- |
| 0 | $x_0$ |
| 1 | $x_0*x_0,\quad x_1$ |
| 2 | $x_1*(x_0*x_0),\quad x_1*x_1,\quad x_2$ |
| 3 | $x_2*(x_1*(x_0*x_0)),\quad x_2*(x_1*x_1),\quad x_2*x_2$ |

Each entry must be on its stated level. For **every entry $t$ on a line and every $p$ strictly above that line**, require $p*t$ to lie on that line and to determine both $p$ and the original column of $t$. Include $p=e$. Formally the map $(p,j)\mapsto p*t_{ij}$ is injective on each line, where $t_{jj}=x_j$ and $t_{i+1,j}=x_i*t_{ij}$.

This asks for more than a list of critical positions. For instance the last line must remember $m$ different histories even though all $m$ elements there have the very same first motion, straight to the end.

**Lower bound.** The last proper line needs $m$ elements, in addition to $e$. At each earlier line $i$, every one of its $i+1$ columns needs a separate copy of all elements strictly above. Counting down multiplies the total so far by $i+2$. This gives $(m+1)(m+1)!$.

## 2. A sharp elementary construction

Use a second operation, composition $pq$, with identity $e$. It makes the construction short. Alongside left distributivity we have the usual LD-monoid laws

$$
(pq)*z=p*(q*z),\quad p*(yz)=(p*y)(p*z),\quad (p*y)p=py.
$$

Start with $P_0=\{e,H_1,\ldots,H_m\}$. For each $h$, set $H_h y=H_h$ and $H_h*y=e$. As always $e*y=y$.

For $r=1,\ldots,m$, from $P=P_{r-1}$ form $P_r$ with plain elements $p\in P$ and tagged elements $[p,h]$ for $r\le h\le m$. The projection $\pi$ sends plain elements to $e$ and $[p,h]$ to the old $H_h$. Here are all the rules. Two plain inputs use the old operations.

| Left | Right | Composition | Application |
| --- | --- | --- | --- |
| $p$ | $[q,h]$ | $[pq,h]$ | $[pq,h]$ |
| $[p,r]$ | any $y$ | $[p\pi(y),r]$ | $p*\pi(y)$, plain |
| $[p,h]$ with $h>r$ | any $y$ | $[p,h]$ | $e$ |

Set the new $H_h=[e,h]$ for $h>r$. These again absorb on the left under composition and act constantly by $e$ under application.

**Checking the laws.** The projection preserves both operations, by the table and the old $H_h$ laws. Associativity for a plain left factor follows from multiplication of the first coordinate. With left factor $[p,r]$ it follows from $\pi(yz)=\pi(y)\pi(z)$, and the remaining case is constant. For application, let $L_x(y)=x*y$.

- $L_p$ acts by the old $L_p$ on plain elements and by left multiplication by $p$ on tagged heads. This preserves both operations. The mixed cases use $(p*q)p=pq$ for a plain left input $q$, and $\pi L_p=\pi$ for a tagged left input.
- $L_{[p,r]}$ is $\pi$ followed by old $L_p$ and plain inclusion. The other tagged rows are constant $e$. These too preserve both operations, giving left distributivity.
- $L_{xy}=L_x L_y$ follows by the same descriptions. For $x=[p,r]$ use $\pi L_y=L_{\pi(y)}\pi$. For $(x*y)x=xy$, the only new nonconstant check with tagged $x=[p,r]$ reduces to $(p*\pi(y))p=p\pi(y)$.

**Checking the levels.** All tags form a new bottom level. A tagged left factor applied twice always gives $e$. A plain left factor applied twice to a tag still gives a tag. All comparisons of plain elements survive. Now take $x_{m-r}=[e,r]$ from stage $r$, retaining it as plain at later stages. The earlier columns on that line are exactly $[e,h]$ with $h>r$, since left multiplication by $[e,r]$ takes $[e,h]$ to the plain old $H_h$. On the last proper line the columns are the original $H_h$. Finally $p*[e,h]=[p,h]$ for every higher $p$. This proves the memory property and attains the bound. It also shows that application and the $m$ chosen elements generate the whole table, by descending through the levels.

**Pairs versus triples.** Each $H_h$ still available at a stage has images $p*H_h$ on every proper level. This follows by induction, using plain $e$ for the bottom and $[p,r]$ for all higher positions. Thus the new bottom has witnesses $x=[p,r]$ with $x*x=p*H_r$ on any higher proper level. All old pairs persist. But always $x*(x*x)=e$, so the [triple problem][huge] lies outside this construction.

## 3. What actual embeddings do

At a single cutoff $\theta$, jumps all crossing that cutoff have only a short action on each other. If $F,G$ have critical points $\gamma,\delta$ respectively, then a copy of $G$ by $F$ is the identity when $\gamma\le\delta$, and is just $FG$ when $\delta<\gamma$. The reason is that $G$ reads only below $\delta$. This obstruction is already visible in the [project notes][roots]. The construction above moves the cutoff whenever we copy the whole table.

Here are details of the realization, including why the application operation is legitimate. Write $U_\theta=\mathcal P(V_\theta)$ for limit $\theta$ and use restriction by intersection. Call a Boolean endomorphism $G$ of $U_\theta$ compatible if its output below each $\alpha<\theta$ depends only on its input below $\alpha$. Its code is the following set in $U_\theta$

$$
D_G=\{(\alpha,X,G(X)\cap V_\alpha):\alpha<\theta,\ X\subseteq V_\alpha\}.
$$

Limit height accommodates the tuples. The code determines $G$ and restricts to the code of the restricted operation at each smaller limit height. Whenever the result is a code, define

$$
D_{F*G}=F(D_G).
$$

**Elementary facts about codes.** For an elementary rank jump $j$ with sufficient source height, $J(X)=j(X)$ maps $U_\theta$ into $U_{j(\theta)}$ and $J(D_G)=D_{j(G)}$. Trimming to a smaller limit height trims the code too. Endomorphisms $X\mapsto j(X)\cap V_\theta$ are compatible since $j(\alpha)\ge\alpha$. They preserve Boolean operations.

We need one further fact to handle composite operators. Say that $F$ has the following property below $\gamma$. For every $\beta<\gamma$ and compatible $G$ determined entirely by the input in $V_\beta$,

$$
F(D_G)=D_{FG}.
\tag{1}
$$

A trimmed jump with critical point $\gamma$ has (1). Its image of $G$ still reads only up to $\beta$, and every subset of $V_\beta$ is fixed. Thus on any input $X$ the output is precisely $j(G(X\cap V_\beta))$ trimmed to the cutoff. This also explains the second case of the single-cutoff obstruction. In the first case the code agrees with the identity code below $\gamma$, so its image agrees past the cutoff.

Property (1) survives composition because $FG$ still reads only up to $\beta$. It also passes through a restriction followed by an operator on the smaller rank and a full elementary image back up, provided the smaller cutoff exceeds $\gamma$ and the jump fixes $\beta$ and its subsets. Indeed, restrict the code, apply (1) downstairs, then take its elementary image. At every step the encoded function is still determined by the same small input. This argument uses no general assumption that a composite Boolean operator is elementary.

### The ranks and the two kinds of tags

Fix one extendible $\kappa$ and $\theta_0=\kappa+\omega$. Choose $m$ successive elementary jumps $j_r$ at $\kappa$ with sources well above $\theta_{r-1}+\omega$ and with $j_r(\kappa)$ above their sources. Put $\theta_r=j_r(\theta_{r-1})$. All targets used here are full ranks. We specify extra choices to ensure distinctness in §4.

At height $\theta_0$ use the trimmed jumps $H_h(X)=j_h(X)\cap V_{\theta_0}$. They give the base rules, since every operation fixes the input below $\kappa$ and each $H_h$ reads only that part. At step $r$ write $J=j_r$ on $U_{\theta_{r-1}}$, let $R$ be restriction from $U_{\theta_r}$ to $U_{\theta_{r-1}}$, and represent the new elements by

$$
p\longmapsto j_r(p),\qquad
[p,r]\longmapsto JpR,\qquad
[p,h]\longmapsto j_r(p)H'_h\quad(h>r),
$$

where $H'_h(X)=j_h(X)\cap V_{\theta_r}$. Here $j_r(p)$ is the elementary image of the old operation **as a set**. Its rank before copying is bounded in terms of $\theta_{r-1}$, even when its definition involved later jumps.

Every operator is compatible, agrees with the input below $\kappa$, and has (1) below $\kappa$, by induction. For $JpR$, compatibility above the old cutoff uses dependence only on the old restriction, and below it uses compatibility of $p$ and monotonicity of $j_r$ on ordinals. A plain copy $j_r(p)$ has the stronger properties with $\kappa$ replaced by $j_r(\kappa)>\theta_{r-1}$.

**Composition.** We have $j_r(p)J=Jp$, $Rj_r(p)=R$, $RJ=H_r$ and $RH'_h=H_h R$, with $H_r,H_h$ on the old rank. Consequently $R y=\pi(y) R$ for all represented $y$. Since $H'_h$ reads only below $\kappa$, it absorbs every right factor. These are exactly the composition rules.

**Application.** For two plain copies use elementarity. Every tag reads at most the old cutoff, so (1) gives the plain-on-tag rule. Restricting $D_y$ gives $D_{\pi(y)}$ by the preceding restriction equation. Hence

$$
(JpR)(D_y)=J(D_{p*\pi(y)})=D_{j_r(p*\pi(y))}.
$$

Finally $H'_h(D_y)$ is the identity code since $D_y$ agrees with it below $\kappa$. Plain copies preserve the identity code by induction. This proves all the application formulas, including closure.

## 4. Why all these operators really are different

One still has to exclude accidental equalities. We prove the stronger statement that one set $X$ at the final height makes the family $(pX:p\in P_m)$ Boolean independent. That is, all $2^{|P_m|}$ assignments of membership bits occur at points of $V_{\theta_m}$.

Use the extendibility Laver function $\ell$ of [Tsaprounis, Definition 4.1 and Theorem 4.2][laver]. For each step $h$ we may prescribe a tuple $j_h(\ell)(\kappa)$ of previously constructed sets, choose a cardinal $\lambda$ large enough to contain the tuple hereditarily in $H_{\lambda^+}$ and above $\theta_{h-1}+\omega$, and obtain $j_h:V\to M$ with $j_h(\kappa)>\lambda$ and $V_{j_h(\lambda)}\subseteq M$. See [Definition 2.34][ss] for the full rank condition. Restrict to $V_\lambda$ so the jumps used here are set maps between true ranks.

The argument uses sections $Y_\alpha=\{z:(\alpha,z)\in Y\}$. They commute with every operator at every $\alpha<\kappa$. This holds for trimmed jumps by elementarity, for compositions and restrictions directly, and for plain copies up to $j_r(\kappa)$ by elementarity. In particular plain copies commute with the section at $\kappa$ too.

**Index sets.** At each stage use a finite list of tests $Y_{r,l}$, aiming for joint independence of $p(Y_{r,l})$ over all $p,l$. End with one index at stage $m$. Going backwards, replace each index $l$ of stage $r$ by $m-r+2$ distinct indices $(l,a)$ at stage $r-1$, where $a$ is either a plain symbol $-$ or one of $r,\dots,m$. These are just the blocks of the table.

**Predictions and tests.** The tuple predicted by jump $h$ consists of its label $h$ and entries $Z^{\rm pred}_{h,t,l}$ for $0\le t<h$ and all stage-$t$ indices $l$. Read $\ell(\alpha)$ in this same format, with empty defaults for missing entries or malformed values.

1. At height zero fix jointly independent subsets $Z_{h,l}$ of $V_{\theta_0}$ for $0\le h\le m$ and every initial index $l$. This needs only finitely many points. For $h>0$ set $Z^{\rm pred}_{h,0,l}=Z_{h,l}$. Give $Y_{0,l}$ section $Z_{0,l}$ at $\kappa$. For $\alpha<\kappa$ use the stage-zero entry for $l$ read from $\ell(\alpha)$. Leave other sections empty.
2. At step $r$, choose $j_r$ predicting label $r$ and its entries, all specified by earlier steps. For each $l$ give $Y_{r,l}$ section $J(Y_{r-1,(l,-)})$ at $\kappa$. At $\alpha<\kappa$ use $Y_{r-1,(l,r)}$ if the label read from $\ell(\alpha)$ is $r$. Otherwise use the stage-$r$ entry for $l$ read from $\ell(\alpha)$. Leave other sections empty.
3. For every future $h>r$, prescribe $Z^{\rm pred}_{h,r,l}=J(Y_{r-1,(l,h)})$.

Only earlier data enter each prediction. Although the algebras themselves use future jumps, the tests and predictions can all be chosen **before** verifying independence.

**Verification.** At stage zero, the sections at $\kappa$ of the tests and their images are exactly $Z_{h,l}$. At positive stage $r$ the section at $\kappa$ of the image of $Y_{r,l}$ always equals

$$
J\big(p(Y_{r-1,(l,a)})\big)
$$

for the corresponding old $p$ and block $a$.

- For the plain block use commutation with the section and $j_r(p)J=Jp$.
- For block $r$, the label-$r$ sections of $R Y_{r,l}$ below $\kappa$ equal $Y_{r-1,(l,r)}$. Applying $p$ commutes with those sections. Applying $J$ to that assertion makes it hold at $\kappa$ by the label prediction.
- For block $h>r$, the section of $H'_h(Y_{r,l})$ at $\kappa$ is the prescribed payload $Z^{\rm pred}_{h,r,l}$. The plain copy $j_r(p)$ again commutes with that section.

The displayed family is precisely the full elementary image of the old finite independent family. It is independent by elementarity. Points realizing these patterns on the section give points realizing them on the full new rank. This finishes the induction.

**What is actually finite?** Generate a Boolean algebra from the finitely many $pX$ **and** the finitely many codes $D_p$ at the final height. All operators preserve this finite algebra, by the composition and application formulas. They act faithfully already on $X$, and the codes are distinct since they determine the operators. Thus within the finite algebra itself we have an injective assignment $p\mapsto D_p$ with $q(D_p)=D_{q*p}$. The underlying point set of a rank is infinite. The finite atoms are its partition into cells.

## 5. Checks, prior work and limits

Run **python3 check.py** through $m=3$, or **python3 check.py --max 4** for the longer test. The program constructs both operations, checks all triples of elements, computes the intrinsic preorder, checks recovery of both indices for every line and counts the pairs.

| Steps | Table size | Proper level sizes, lowest first | Proper level pairs | Distinct application rows |
| --- | --- | --- | --- | --- |
| 1 | 4 | 2, 1 | 1 | 4 |
| 2 | 18 | 9, 6, 2 | 3 | 14 |
| 3 | 96 | 48, 32, 12, 3 | 6 | 70 |
| 4 | 600 | 300, 200, 75, 20, 4 | 10 | 432 |

Several distinct operators can have the same application row. This is why the proof tests the effects on sets too.

**Prior work.** See [Dougherty and Jech, §§5–9][dj] on embedding algebras and finite tables, and particularly [Van Name, §§2 and 9.2][vn]. Van Name already defines application by taking elementary images and trimming, and treats the elements whose square under application is the identity. I have not assumed that the composite operations constructed here extend to arbitrarily high rank jumps in the sense discussed just before his Proposition 9.16. The proof on codes above directly verifies closure on this particular family. I searched for finite LD-monoids, extendibility mappings, recursive or factorial Laver tables, and involutive elements. I did not locate the specific tagged construction, the memory test or this simultaneous realization in those sources. This does not establish novelty.

**A useful negative result.** Even the bare existence of a finite Boolean representation with independent images and distinct codes is elementary for any finite LD-monoid with these laws. Take pairs of bit strings $b,c:P\to\{0,1\}$. Represent $p$ by inverse image under the point map $(b,c)\mapsto(w\mapsto b(pw),z\mapsto c(p*z))$. The two action laws give the required composition. Testing $b(e)$ gives independent images and testing $c(z)$ gives the code of $z$. The special content of §§3–4 is realization by actual jumps and their own restriction codes.

**Next test.** The obstruction to triples is localized. A tag $[p,r]$ applies via $\pi$, which sends every tagged input to a single crossing jump. Its application output is always plain. Applying the tag again therefore gives the identity. Can one keep a restriction with a visible second step and still prove closure of the code action? Any positive proposal should be checked against the [fixed-hugeness problem][huge] and against the elementary recursion in §2.

[earlier]: ../candidates/README.md
[huge]: ../../huge/overlapping-triples/2026-12-26-fixed-huge-candidates/README.md
[roots]: ../../laver/root-descent/large-cardinals-and-root-descent.md
[laver]: https://diposit.ub.edu/dspace/bitstream/2445/42082/6/01.TSAPROUNIS_PhD_THESIS.pdf#page=87
[ss]: https://diposit.ub.edu/dspace/bitstream/2445/42082/6/01.TSAPROUNIS_PhD_THESIS.pdf#page=52
[dj]: https://arxiv.org/pdf/math/9209202
[vn]: https://arxiv.org/pdf/1812.02761
