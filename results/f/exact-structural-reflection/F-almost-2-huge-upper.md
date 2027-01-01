> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-exact-structural-reflection, commit 2b086f618514, path jobs/2026-12-27-f-exact-structural-reflection/F-almost-2-huge-upper.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for three claims. Statement (1), that ZFC with one almost 2-huge cardinal proves F, and the statement of §7.1, that ZFC + B proves F, are checked by a second reader (Claude, claude-opus-5-6 and claude-fable-5-2), assuming the tree construction in [U §U1 and U2][U], which is also checked by a second reader ([report](../../../reviews/2026-12-31-claude-f-tree-algebra-summary.md)). The order of the hypotheses in §§6.2 and 7.2 to 7.4 (2-huge above almost 2-huge above B above huge, in reflection strength) is checked by a second reader (two reports, both by Claude, claude-opus-5-6); strictness assumes that the stronger theory is consistent. Changes at import: 3 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-f-upper-almost-2-huge-summary.md](../../../reviews/2026-12-31-claude-f-upper-almost-2-huge-summary.md), for the first two claims only.
>
> Report: [reviews/2026-12-31-claude-f-upper-strength-order-summary.md](../../../reviews/2026-12-31-claude-f-upper-strength-order-summary.md), for the order of the hypotheses only.

# Full-domain triples from an almost 2-huge cardinal

27 December 2026 · Theoretical proof draft for independent review

**Proposed theorem.** For the unchanged principle F,

$$
 T_{\mathrm{a2}}=\mathrm{ZFC}+\text{“there is an almost 2-huge cardinal”}
 \quad\vdash\quad F .
 \tag{1}
$$

Here “almost 2-huge” means closure under sequences of length strictly less than the **second** image of the critical point. A set formulation appears in §6. It differs from the $A_2$ rank-embedding property in the lower-bound notes. This proof uses the paper argument for the tree construction in [U §U1][U]. It does not require the quadruple principle Q, an embedding whose graph on the whole second image belongs to its target, or any of the lower-bound drafts.

**Sharper bound.** Section 7 isolates a single rank-embedding hypothesis $B$ sufficient for F. Its theory proves there is a rank model of ZFC with a huge cardinal. Conversely $T_{\mathrm{a2}}$ proves there is a rank model of $\mathrm{ZFC}+B$. Thus the new sufficient hypothesis lies strictly between huge and almost 2-huge at the level of arithmetic reflection, under the relevant consistency assumptions. This comparison locates the hypothesis. The position of F relative to hugeness remains open.

The essential observation is that **the third mark is where we can separate the choices**. For each triple $a<b<c$ we first fix the entire row restricted to width $c$. This already determines its contribution to every level below $c$ of the eventual generated algebra. Once those finitely many levels are known, extend the row just far enough to handle them all. Choose extensions in order of increasing $c$. The arithmetic demand still covers every unmarked level.

There are two separate issues. Section 2 obtains enough elementary maps for **all** triples, including those that skip marks. Sections 3–5 construct and coordinate their rows. Section 6 shows that the former 2-huge theory proves the arithmetic soundness of the new upper theory. The new argument is on paper and awaits independent review.

## 1. Question and calibration

For every $k$ seek a finite set with element $e$ and multiplication satisfying

$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z).
$$

Write $L_x(y)=x*y$. Require $x\le y$ iff $L_x^3(y)=e$ to be a total preorder. Denote the quotient level by $\delta(x)$ and the induced action on levels by $x(i)$. Mark $k$ distinct levels strictly below $\delta(e)$. Each increasing marked triple $a<b<c$ must have a row with $\delta(x)=a$, $x(a)=b$, $x(b)=c$. For every marked $a<b<c<d$ some such row must satisfy $x(i)<d$ for **every** ordinary level $i<c$. The finite statement allows the row to depend on $d$.

In the size-32 classical Laver table on residues with identity 0, delete 1. For marks $0,1,2,4$ in valuation levels the triple witnesses in lexicographic order are $17,13,3,2$. Row 17 passes the extra interval test. See [U][U]. The [triple-only problem][P] has a direct elementary construction.

The older argument in U uses a 2-huge embedding to make a row with four consecutive trajectory points. The fourth image supplies the bound before the cut to order three. In (1) a row may already saturate at $c$. Its action must still be defined on every **realized** input below $c$. The width of an auxiliary ordinal algebra can be much larger than its set of realized levels. No new rule goes into the finite problem.

## 2. Rank embeddings for all triples

### 2.1. A property used only in the proof

Take inaccessibles $a<b<c$. Call the following assertion $E(a,b,c)$, with the option of a further strict upper bound $d$ on the target heights.

There is one function $h$ on $V_b$ such that for arbitrarily large inaccessible $\alpha<c$ with $b<\alpha$ there are an inaccessible $\beta$ and an elementary embedding

$$
 u:V_\alpha\longrightarrow V_\beta,\qquad
 \operatorname{crit}(u)=a,\quad u(a)=b,\quad u(b)=c,\quad
 u\mathord{\upharpoonright}V_b=h .
 \tag{2}
$$

With the further bound, require $\beta<d$ and write $E(a,b,c;d)$. We use set satisfaction for these rank embeddings. Witnesses may be collected in a set by Collection and Choice. In particular one can give a single set of triples $(\alpha,\beta,u)$ whose first coordinates are cofinal in $c$, together with $h$. Existence of the functions in (2) does not require coherence beyond the displayed common restriction.

Two useful absoluteness facts follow.

* A witness set for the unbounded version belongs to some rank. If its source and target heights are all below an inaccessible $d>c$, it can be taken in $V_d$. Indeed there are at most $c$ chosen maps, each of rank below $d$, and regularity bounds the ranks jointly. Include $h$ too.
* Verification of a given witness set in an inaccessible rank containing it is absolute to the universe. All ranks, maps testing inaccessibility, formula codes, finite assignments and satisfaction calculations for the indicated structures agree. Cofinality of the displayed set of indices is a bounded assertion about ordinals below $c$.

For $n\ge2$ define $W(n;s,t)$ by the existence of $n$ increasing inaccessible marks ending in $s,t$. For **each** triple of marks $a<b<c$ require $E(a,b,c;d)$ where $d$ is the immediate next mark after $c$, or $E(a,b,c)$ when $c$ is last. Write $W^+(n;s,t,v)$ for the version with a further inaccessible bound $v>t$ on all target heights for triples ending at $t$. Both are fixed first-order formulas.

### 2.2. The embedding and two supplies of maps

Take an almost 2-huge ultrapower $j:V\to M$. Write

$$
 \operatorname{crit}(j)=\kappa,\qquad
 j(\kappa)=\lambda,\qquad j(\lambda)=\nu,\qquad
 {}^{<\nu}M\subseteq M .
 \tag{3}
$$

We use the definable ultrapower supplied by the set formulation. The following observations specify where closure enters.

First $\kappa$ is measurable by the seed $\kappa$. Thus $\lambda$ is measurable in $M$, and in $V$ as well. A measure from $M$ measures all subsets of $\lambda$ and sees the short sequences testing completeness by (3). Now $\nu$ is measurable in $M$ by applying $j$ to measurability of $\lambda$ in $V$. In particular $M$ has unboundedly many inaccessibles below $\nu$, and $V$ has unboundedly many below $\lambda$. This last standard consequence of measurability follows by testing inaccessibility at the critical point in the normal ultrapower.

The ordinal $\nu$ is inaccessible in $V$. Short cofinal maps would be in $M$. Each subset of a smaller ordinal belongs to $M$, whose strong-limit bounds therefore still suffice in $V$. By induction $V_\nu\subseteq M$ since each individual lower rank has size $<\nu$. All these facts concern the open rank.

We obtain in $M$ the following two statements.

1. **$E(\kappa,\lambda,\nu;j(\nu))$.** For each inaccessible $\lambda<\alpha<\nu$, $j|V_\alpha$ is in $M$. Its graph has size $<\nu$ and consists of pairs in $M$. It embeds $V_\alpha^M=V_\alpha$ elementarily into $V_{j(\alpha)}^M$ by transfer of set satisfaction. The targets are inaccessible in $M$. All these maps have the same restriction to $V_\lambda$, itself in $M$. As these instances work for unboundedly many $\alpha$ and use one common parameter, $M$ satisfies the assertion. The bound on targets is $j(\nu)$ since $\alpha<\nu$. Internal Collection and Choice in $M$ give a witness set there. That set need not be the external sequence of all the restrictions.
2. **Maps fixing $\kappa$ and sending $\lambda$ to $\nu$.** In $V$, for every inaccessible $\gamma$ between $\kappa$ and $\lambda$, there is an elementary map $V_\gamma\to V_{\gamma'}$ with critical point $\kappa$, image $\lambda$ of $\kappa$, and $\gamma'$ inaccessible below $\nu$. Use $j|V_\gamma$ and $\gamma'=j(\gamma)<\nu$. The target is an actual rank by $V_\nu\subseteq M$, and its inaccessibility is absolute. Transfer this single assertion by $j$. In $M$, for **every** inaccessible $\lambda<\rho<\nu$, there is an elementary map
   $$
    k:V_\rho^M\longrightarrow V_\sigma^M,\qquad
    \operatorname{crit}(k)=\lambda,\quad k(\lambda)=\nu
    \tag{4}
   $$
   with $\sigma<j(\nu)$ inaccessible in $M$. Merely listing the maps at indices $j(\gamma)$ would not cover arbitrary required heights.

### 2.3. Induction with two final marks

Prove $W^+(n;\kappa,\lambda,\nu)$ by induction on $n\ge2$. The base case has no triples. Take old witnesses to this assertion in $V$. All the old witness sets can be taken in $V_\nu$ by the strict target bounds, including the extra bound on triples ending at $\lambda$. The desired extra bound after appending $\nu$ in $M$ is $j(\nu)$.

In $M$ keep the old marks and append $\nu$. Old triples retain their old witnesses. For the ones ending in $\lambda$ the old extra bound has become exactly the next mark. The new triples are exhausted by the following cases, with $p,q<\kappa$ old marks.

| Triple ending in $\nu$ | Witness in $M$ |
|---|---|
| $(\kappa,\lambda,\nu)$ | Use item 1 of §2.2. All heights $j(\alpha)$ used there are $<j(\nu)$. |
| $(p,q,\nu)$ | Apply $j$ to the old witnesses for $(p,q,\lambda)$, fixing $p,q$. |
| $(p,\lambda,\nu)$ | Apply $j$ to the old witnesses for $(p,\kappa,\lambda)$, fixing $p$ and sending $\kappa$ to $\lambda$. |
| $(p,\kappa,\nu)$ | Apply (4) to the old witnesses for $(p,\kappa,\lambda)$, fixing both $p$ and $\kappa$. |

For the last case work inside $M$. Choose $\rho$ inaccessible below $\nu$ high enough to contain the set of witnesses. This is possible by §2.2 and the rank bound in §2.1. In $V_\rho^M$ verify the witnesses for $E(p,\kappa,\lambda)$ with the upper bound omitted. Applying $k$ gives witnesses for $E(p,\kappa,\nu)$ inside $V_\sigma^M$. They are good in $M$ by absoluteness, with all target heights below $\sigma$. The transferred statement giving (4) includes $\sigma<j(\nu)$. We never ask $k$ to act on $\nu$.

Consequently $M\models W^+(n+1;\lambda,\nu,j(\nu))$. Elementarity, using the same $j$ and the same formula throughout, yields $W^+(n+1;\kappa,\lambda,\nu)$ in $V$. The use of (4) avoids any assertion that an interval bound survives translating a triple over a gap in a row's range.

## 3. Tree algebras used in the extraction

Here are the exact imports from [U §U1 and the size estimates in U2][U], based on [simultaneous filtering][D]. Write $\mathcal L_s$ for the family called $F_s$ there, to distinguish it from the principle F. Width $s$ has ordinary inputs $i<s$ and marker $s$. A label $x$ acts by increasing enumeration of its mask $A_x\subseteq s$ on inputs below $r=\operatorname{otp}(A_x)$, and takes every remaining input to $s$. Write $d(x)$ for its first moved point, defaulting to $s$. The identity $e$ has full mask. Proper labels have $r<s$ and must cross, meaning some finite iterate of $d(x)$ reaches $s$.

A proper label is a well-founded tree with a child rule $C_x:\mathcal L_r\to\mathcal L_s$. The trees carry no ambient width tag. Here are the tests used to admit a root with action $x$ and length $r$.

* For $y\in\mathcal L_r$, $z=C_x(y)$ must satisfy
  $$
      z(x(i))=x(y(i))\ (i\le r),\qquad
      d(z)=x(d(y)),\qquad A_z\cap A_x=x\,''A_y.
  $$
  Require $C_x(e)=e$ and, for an initial-segment mask, $C_x(y)=y$ as raw trees.
* At $v<s$ put $q=\operatorname{otp}(A_x\cap v)$. When the prefix is full, require $R_v C_x(y)=R_v y$ and set $R_v x=e$. Otherwise the induced rule $R_q y\mapsto R_v C_x(y)$ must be well defined and give a legal root at width $v$ with the truncated mask. This root is $R_v x$.
* Require the child rule to preserve products. Multiplication is $x*y=C_x(R_r y)$ for proper $x$, and $e*y=y$.

We use the following conclusions of the tree recursion.

1. Restriction composes and is a surjective homomorphism. It clips every value to the new marker and clips the first move likewise. Raw padding to a larger width is a homomorphism, preserves ordinary values of proper labels, and replaces their old saturated outputs by the new marker. Padding the identity gives the identity. There is a canonical cut $P_a$ of length $a$ at every width $s>a$, acting identically below $a$ and saturating from $a$ on.
2. The algebra is left distributive with $x*e=e$, and
   $$
      (x*y)\circ x=x\circ y,\qquad d(x*y)=x(d(y)).
      \tag{5}
   $$
3. Every finitely generated subalgebra is finite. Indeed for a proper left factor of length $r<s$ the possible right inputs after restriction belong to a finitely generated subalgebra at $r$. By induction that gives finitely many possible children. Starting at the generators and stopping at $e$, the resulting finitely branching trees have no infinite branch, by the original tree ranks. Every term value is reached this way.
4. For an inaccessible $\Delta$, the construction at every width $s<\Delta$ is in $V_\Delta$ and agrees with the absolute construction. The tree codes use finite paths over already bounded alphabets, hence are bounded using regularity and strong limit. The tests agree by induction on width and on child rank. Also $\mathcal L_\Delta\subset V_\Delta$ element by element. A proper root at $\Delta$ has bounded mask of length $r<\Delta$. By child induction its $<\Delta$ children are all raw trees from a common smaller width. At a sufficiently large smaller width the restriction thus has the same entire rule and mask as the root. The identity is common to all widths.

## 4. A fixed prefix with variable extensions

Fix one triple $a<b<c$ with $E(a,b,c;d)$ and common function $h$. For arbitrarily large $r$ with $b<r<c$ we will obtain a label $x_r$ of some width $s_r$ satisfying

$$
 c<s_r<d,\quad d(x_r)=a,\quad x_r(a)=b,\quad x_r(b)=c,\quad
 \operatorname{otp}(A_{x_r})=r,\quad R_c x_r=B_{abc}
 \tag{6}
$$

with the **same raw label** $B_{abc}$ each time. Here $d$ denotes a bound ordinal, and $d(x)$ denotes first move. For the last mark use the extra bound from $W^+$.

Choose $u:V_\alpha\to V_\beta$ as in (2) and $b<r<\alpha<c$. We may choose $r$ cofinally by choosing $\alpha$ cofinally. Put $s_r=u(r)$. Then $c=u(b)<s_r<\beta<d$. At full width take the root with mask $u\,''r$ and child rule $y\mapsto u(y)$ on $\mathcal L_r$. These data exist in the surrounding ZFC universe. Both ends of the rank map compute their relevant smaller tree algebras absolutely by §3.4.

Here is the prefix proof to check that root. For $t\le s_r$ put $X_t=u\,''r\cap t$ and $q_t=\operatorname{otp}(X_t)$. Then $X_t=u\,''q_t$ and $t\le u(q_t)$, using $u(r)=s_r$ if no point is omitted. Use the identity at $t\le a$. At $t>a$ take the rule

$$
             C_t(y)=R_t u(y)\qquad (y\in\mathcal L_{q_t}).
 \tag{7}
$$

The first move is $a$ and $q_t<t$. Indeed if $q_t=t$, the image of every ordinal below $t$ would be below $t$. Successively $b,c<t$ would follow, contrary to $q_t\le r<c$. The orbit follows $a,b,c$ until clipped, then saturates since $c>r$. Thus the mask crosses. Each proposed child is already a well-founded legal tree. The root over these children is well founded by a bound on their ranks.

Elementarity and restriction give the product equation for the rule and its identity value. For $i<q_t$, evaluating $R_t u(y)$ at $u(i)$ gives $u(y(i))$ clipped at $t$, exactly the mask action on $y(i)$. At $i=q_t$ both sides saturate. The first-move assertion follows by the same clipping of $u(d(y))$. An image point $u(i)$ in $X_t$ belongs to the child mask precisely when $i\in A_y$, giving exact intersection. For $a<t\le b$ the mask is $[0,a)$ and all inputs in $\mathcal L_a$ are fixed individually. This is the required raw padding. For $t>b$ the mask contains $b$ but omits $a$.

For a shorter prefix $v<t$, put $p=q_v$. Then

$$
 R_v C_t(y)=R_v u(y)=R_v R_{u(p)}u(y)=R_v u(R_p y).
 \tag{8}
$$

Here $v\le u(p)$ and the last equality uses elementarity for the restriction operation. For a proper prefix this is the earlier rule on its entire domain by surjectivity. For $v\le a$ we have $p=v$ and $R_v y$ is fixed as a raw tree, including at $v=a$ by §3.4. These are the full-prefix tests. Induction on $t$ proves legality.

Finally $q_c=b$, since $u(b)=c$ is the first omitted point. The mask at width $c$ is $h\,''b$ and its children are exactly $y\mapsto R_c h(y)$ for $y\in\mathcal L_b\subset V_b$. This proves the common-prefix assertion in (6) with equality of actual trees. Agreement just on the mask would not have sufficed.

## 5. Choosing the rows without circularity

Take $n\ge\max(k,3)$ marks from §2 and use the extra bound $\nu$ as the final ambient width. Every row chosen in §4 can be padded to that width. Include $e$ and all cuts at marked ordinals as generators, so every mark will occur as a first move. For each triple choose one family from (6), fixing its common prefix. We will use **one** member of that family in the final generating list.

Process the distinct third marks $c$ in increasing order. At the step for $c$ form the following finite list at width $c$.

* Restrict the identity, all cuts and all previously chosen generators to $c$.
* For each remaining triple $(p,q,t)$, with $t\ge c$, use $R_c B_{pqt}$, including $B_{pqc}$ itself when $t=c$.

Let $H_c$ be the algebra generated by this list. It is finite by §3.3. For **any** completion of the remaining choices, the final generated algebra $G$ satisfies

$$
                       R_c[G]=H_c.
 \tag{9}
$$

Indeed the restrictions of its generators are exactly this list by (6) and composition of restrictions. The image of a generated algebra under a homomorphism is generated by the images. Thus the set

$$
                 D_c=\{d(y):y\in H_c,\ d(y)<c\}
$$

is exactly the set of first moves below $c$ that will ever occur in $G$. This includes arbitrary nested products involving future choices.

For each triple ending at $c$, choose a member of its family with $r$ strictly above every element of $D_c$. This is possible by finiteness and cofinality, since $c$ is a limit. Pad it to $\nu$. For every $i\in D_c$,

$$
                         x_r(i)=u(i)<u(r)=s_r<d,
 \tag{10}
$$

where $d$ is the next mark or the extra bound. Padding preserves that ordinary output. All choices made at this step preserve (9) for this and all earlier steps. This finishes the construction.

It remains to identify the actual preorder of $G$. All generators satisfy $x^3(d(x))=\nu$ since the chosen triple rows saturate at their third mark, and the cuts saturate immediately. By (5),

$$
             (x*y)^3(d(x*y))=x\big(y^3(d(y))\big).
$$

The same bound holds throughout $G$. Therefore

$$
 L_x^3(y)=e\ \Longleftrightarrow\ x^3(d(y))=\nu
                 \ \Longleftrightarrow\ d(x)\le d(y).
$$

The first equivalence uses (5) and uniqueness of the label with first move $\nu$. The second uses monotonicity and fixation below $d(x)$. Hence the levels really are the realized first moves, and (5) gives their induced actions. By (9)–(10) the full-domain test holds on every such level below $c$. A later fourth mark only weakens the bound. The algebra is finite by §3.3. Thin to $k$ marks if necessary. This proves (1).

### Why the earlier 2-huge construction could not just be truncated once

The 2-huge proof uses the full graph through width $\nu+1$ to retain a fourth ordinary value. Closure below $\nu$ need not give that graph. A single premature choice of truncation could miss an unmarked input produced by later products. Equation (9) resolves this by computing **all** such inputs before choosing the truncation. The two-map argument of §2 independently removes the need to propagate an interval bound through a discontinuous row. Transport of the three marked values alone would leave the gaps untreated.

## 6. A recursive theory and strict comparison

Here are details so the use of the embedding in (3) and the strength comparison can both be read as ordinary first-order ZFC arguments. For terminology see [Tsaprounis][T]. The direct-limit argument is the two-image version of the usual almost huge tower calculation, compare [Cox and Zeman §5][CZ].

### 6.1. Coding the two images

Take inaccessible $\kappa<\lambda<\nu$ and coherent fine normal $\kappa$-complete ultrafilters $U_\rho$ on the **full** power sets $\mathcal P(\rho)$, for $\kappa\le\rho<\nu$. Coherence uses $x\mapsto x\cap\rho$. Normality means that functions selecting an element of $x$ almost everywhere are constant almost everywhere. Full power sets are important because a seed of order type at least $\lambda$ would be too large for the usual $P_\kappa$ index set.

For each $(\tau,\zeta)=(\kappa,\lambda),(\lambda,\nu)$ impose both requirements below.

* For each $\delta<\zeta$, at some stage $\rho>\delta$ the function $x\mapsto\operatorname{otp}(x\cap\delta)$ is below $\tau$ almost everywhere.
* For every stage $\rho$ and $f:\mathcal P(\rho)\to\tau$ there exist $\delta<\zeta$ and a stage $\eta\ge\rho$, $\eta>\delta$, such that
  $$
    \{x\subseteq\eta:f(x\cap\rho)=\operatorname{otp}(x\cap\delta)\}\in U_\eta.
    \tag{11}
  $$

All stage indices here are $<\nu$. These are set assertions. Take the direct limit of the ultrapowers using the projections. It is well founded since a countable descending sequence would have representatives and all its comparisons at one common bounded stage, contradicting countable completeness. It is set-like since predecessors of each representative are covered by the sets of predecessors at later stages. For the resulting $j$, the seed $[\mathrm{id}]_\rho$ equals $j\,''\rho$ by fineness and normality. Thus the first condition gives $j(\tau)\ge\zeta$, and (11) gives the reverse inequality by representing ordinals below $j(\tau)$ with $\tau$-valued functions. Completeness fixes all ordinals below $\kappa$.

A sequence of $\mu<\nu$ target elements can be represented at one common $\rho>\mu$ by functions $f_i$ for $i<\mu$, by regularity and Choice. At stage $\rho$ use the function taking $x$ to the list of $f_i(x)$ for $i\in x\cap\mu$ in increasing order. Evaluation at the seed gives the desired sequence. This proves (3). Conversely a witnessing embedding yields exactly these measures from $j\,''\rho$ for $\rho<\nu$, with (11) obtained by evaluating $f$ at that seed and going to a stage above the result. As usual the embedding notation refers to embeddings with the required set restrictions. The tower presentation suffices as the axiom of $T_{\mathrm{a2}}$.

### 6.2. A 2-huge cardinal gives a rank model of the new upper theory

Let $T_2=\mathrm{ZFC}+H(2)$ with the convention of U. Its 2-huge embedding has (3) and closure through length $\nu$ inclusive. In particular $M$ and $V$ agree on all subsets of $\nu$. The ordinal $\nu$ is Mahlo in $V$. Indeed $M$ sees it measurable as in §2.2, every club in $\nu$ belongs to $M$, and inaccessibility below $\nu$ is absolute.

Derive the tower in §6.1 from this embedding. For each $\rho<\nu$ in the tower, select witnesses to (11) for all functions at $\rho$ and both pairs. There are $<\nu$ such functions by inaccessibility. Bound all selected indices and ordinals strictly below $\nu$. Also choose and bound stages for the first condition with $\delta=\rho$ whenever applicable, including separately the small ordinals below $\kappa$. These choices give a function on $\nu$. Choose an inaccessible $\chi$ above $\lambda$ in the club of closure points of that function.

The tower restricted to indices below $\chi$ satisfies §6.1 for $(\kappa,\lambda,\chi)$. For the second pair all selected ordinals and witnessing stages now fall below $\chi$ by closure, and the first condition holds for every $\delta<\chi$. For the first pair its desired image stays $\lambda$. The tower and all tests are in $V_\nu$, with the same answers. Hence

$$
                  T_2\vdash V_\nu\models T_{\mathrm{a2}} .
$$

Write $R(T)$ for uniform arithmetic $\Sigma^0_1$ reflection. Thus $T_2$ proves $R(T_{\mathrm{a2}})$. By proof translation over PA, $R(T_2)$ implies $R(T_{\mathrm{a2}})$. If $T_2$ is consistent the converse cannot be provable in PA, by the second incompleteness theorem applied inside $T_2$.

Since F is a $\Pi^0_2$ assertion with a primitive recursive finite test, (1) yields $\mathrm{PA}\vdash R(T_{\mathrm{a2}})\to F$ by instantiating the fixed proof at each numeral. Also, assuming consistency of $T_{\mathrm{a2}}$, PA cannot prove $F\to R(T_{\mathrm{a2}})$, since $T_{\mathrm{a2}}$ proves F. Thus the decrease in the upper reflection bound is strict and F itself lies strictly below the new upper reflection bound under the indicated consistency hypotheses.

## 7. A smaller sufficient hypothesis, strictly below almost 2-huge in reflection

The direct proof was given first to keep (1) independent of this refinement. Write $B$ for the following single set-theoretic assertion. The letter is local to this note.

There are inaccessibles $\kappa<\lambda<\alpha<\nu<\beta$ and an elementary map
$$
  u:V_\alpha\longrightarrow V_\beta,\qquad
  \operatorname{crit}(u)=\kappa,\quad u(\kappa)=\lambda,\quad
  u(\lambda)=\nu,\quad \sup u\,''\lambda<\alpha,
  \tag{12}
$$
such that
$$
                     V_\beta\models E(\kappa,\lambda,\nu).
  \tag{13}
$$

In words, the target sees elementary maps with these same two images, on inaccessible source ranks cofinal below the second image, agreeing with one another on $V_\lambda$. They need not agree there with $u$. Expanding $E$ by (2) gives a condition on rank embeddings alone. It mentions no finite tables, lengths of requested chains, or arithmetic truth.

### 7.1. Why $B$ suffices

Work with the two actual ranks in (12). We prove
$$
                 V_\alpha\models W(n;\kappa,\lambda)
                 \qquad(n\ge2).
 \tag{14}
$$

Here $W$ has **no extra bound** on the last mark. All of its witnesses in $V_\alpha$ automatically have heights below $\alpha<\nu$.

We need the counterpart of (4). For each inaccessible $\kappa<\gamma<\lambda$, $u|V_\gamma$ and its target rank $V_{u(\gamma)}$ belong to $V_\alpha$ by the supremum condition. The target height is inaccessible there. Consequently $V_\alpha$ satisfies the assertion that for each such $\gamma$ there is an elementary map from $V_\gamma$ to an inaccessible rank with critical point $\kappa$ and image $\lambda$. Apply $u$ to the assertion, with **no parameter naming $\nu$**. In $V_\beta$, for every inaccessible $\lambda<\rho<\nu$ there is an elementary map from $V_\rho$ to an inaccessible rank with critical point $\lambda$ and image $\nu$ of $\lambda$. Its target height is automatically below $\beta$.

The base of (14) is vacuous. For the step take old witnesses in $V_\alpha$. Keep the old marks and append $\nu$ in $V_\beta$. All old triples meet their required bounds, including the new bound $\nu$ on those formerly ending at $\lambda$. For new triples apply the table in §2.3 with the following substitutions.

* For $(\kappa,\lambda,\nu)$ use (13).
* For $(p,q,\nu)$ and $(p,\lambda,\nu)$ use $u$ on the old witness sets.
* For $(p,\kappa,\nu)$ the map in the preceding paragraph can be taken with **$\rho=\alpha$**, since $\lambda<\alpha<\nu$. It fixes $p,\kappa$ and sends $\lambda$ to $\nu$. Its target rank computes the resulting witness set correctly by §2.1.

This proves $V_\beta\models W(n+1;\lambda,\nu)$, which transfers by (12) to the desired instance of (14). For the finite extraction, all final witness sets from (14) have the strict external height bound $\alpha$. Use $\alpha$ in place of the extra bound of §5. This gives
$$
                      \mathrm{ZFC}+B\ \vdash\ F.
$$

### 7.2. Why almost 2-huge gives a rank model of $B$

Use the tower embedding of §6.1. It has the important continuity property
$$
                   \sup j\,''\nu=j(\nu).
 \tag{15}
$$

Indeed every ordinal below $j(\nu)$ has a representative at one stage $\rho<\nu$ by a function $\mathcal P(\rho)\to\nu$. Its range is bounded by the inaccessibility of $\nu$. Thus that ordinal is below some $j(\delta)$ with $\delta<\nu$. An arbitrary stronger embedding need not have this continuity, which is why we specified the tower.

By §2.2 item 1, $M$ has witnesses for $E(\kappa,\lambda,\nu;j(\nu))$. In $M$ choose a set of at most $\nu$ such witnesses covering cofinally many source heights, with the common restriction. Since $j(\nu)$ is inaccessible there, the entire set of witnesses and the restriction have rank below some $\tau<j(\nu)$. This bound is taken for a single **internally chosen** set. The original sequence of restrictions from outside $M$ need not be bounded there.

In $V$ choose an inaccessible $\lambda<\alpha<\nu$ with
$$
                \sup j\,''\lambda<\alpha,\qquad \tau<j(\alpha).
$$
The first supremum is bounded by regularity of $\nu$. For the other inequality use (15) and then increase the source height to an inaccessible below $\nu$. These inaccessibles are unbounded by §2.2 and $V_\nu\subseteq M$.

In $M$ put $\beta=j(\alpha)$ and take $u=j|V_\alpha$, available by closure. The entire chosen set of witnesses is in $V_\beta^M$. It verifies (13) by §2.1, and (12) holds by construction. All objects witnessing $B$ have rank below $j(\nu)$ in $M$. Thus
$$
       M\models V_{j(\nu)}\models B,\qquad
       V\models V_\nu\ \models B
$$
by elementarity, using the relativization of one fixed sentence. In particular
$$
       T_{\mathrm{a2}}\vdash V_\nu\models\mathrm{ZFC}+B.
 \tag{16}
$$

### 7.3. Why $B$ gives a rank model with a huge cardinal

From (12) alone derive in the ambient universe the measure on $\mathcal P(\lambda)$ given by
$$
     U=\{Y\subseteq\mathcal P(\lambda):u\,''\lambda\in u(Y)\}.
$$
The seed is a subset of $\nu=u(\lambda)$ of order type $\lambda=u(\kappa)$. Thus $U$ concentrates on sets of order type $\kappa$. It is fine, normal and $\kappa$-complete by applying $u$ to the individual indices, regressive choices and short intersection sequences respectively. All source tests are in $V_\alpha$. The measure itself has rank below $\alpha$, so $V_\alpha$ verifies Hu's $H(1)$, the usual set formulation of hugeness. Hence
$$
        \mathrm{ZFC}+B\vdash V_\alpha\models\mathrm{ZFC}+H(1).
 \tag{17}
$$

Neither (16) nor (17) is a lower bound on F. They locate the sufficient assumption $B$ independently of the finite principle.

### 7.4. Precise comparison over PA

Let $T_B=\mathrm{ZFC}+B$ and $T_1=\mathrm{ZFC}+H(1)$, where $T_1$ here denotes **hugeness**, not the notation for one extra measurable in the separate lower-bound review. The proposed upper comparisons are

$$
 R(T_2)\ \Longrightarrow\ R(T_{\mathrm{a2}})
       \ \Longrightarrow\ R(T_B)\ \Longrightarrow\ F,
 \qquad R(T_B)\ \Longrightarrow\ R(T_1).
$$

For each arrow from reflection to reflection the theory on the left proves the reflection statement on the right by a rank model. A reversal over PA would give the left theory its own consistency. For the arrow to F use §7.1 and the finite proof translation of §6.2, with the same non-reversal argument. Each strictness claim assumes consistency of the corresponding left theory.

Separately, [the proposed lower bound][AH] and [its review][review] give $F\Rightarrow R(T_{\rm fin})$ over PA, where $T_{\rm fin}$ has one axiom per numeral $r$ asserting an almost huge tower with at least $r$ measurables above its target. That argument has independent prerequisites. None were used for the upper proof. In particular these results do **not** settle either direction of comparison between F and $R(T_1)$.

## 8. Review priorities and decision

* For the named bound check §2.3, especially the triple $(p,\kappa,\nu)$ with its genuinely different second map. A cofinal list of image heights below $\nu$ was never assumed for (4).
* For the finite extraction check (8) at $v=a$ and the equality of actual prefix trees at $c$. Then test (9) against products in which arbitrarily late generators appear several times.
* For the sharper comparison check that (15) is proved for the chosen tower embedding. The internal bound $\tau$ in §7.2 is for a set chosen in the target and can be smaller than the supremum of the original external target heights.

The nearest prior work here is [the project's earlier upper proof][U], the [distributive hierarchy][D], the rank-embedding and tower formulations of large cardinals, and [Hu's][H] finite reflection benchmark. The crucial change from the earlier upper proof is to replace the fourth trajectory point by choices of extensions indexed by the realized levels. Neither the search for related embedding principles nor the project archive check establishes priority for F or for the sufficient hypothesis in §7. This note makes no claim about Q from the weaker hypothesis.

**Decision — continue with F.** The next test is whether the common restriction on $V_b$ can be replaced by agreement only on the trees used in §4, and whether such agreement can be obtained from hugeness alone. The obstruction in the present argument is the supply of extensions of arbitrarily large length below $c$. Ordinary huge closure supplies the graph up to the first image and does not directly supply those extensions.

[U]: ../full-domain-triples/reports/F-upper-bound-audit.md
[D]: ../../delayed-deletion/upper-bound-attempts/DD-generated-filters.md
[H]: https://hexagonmath.org/pdf/2612.03816v1#page=2
[P]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[T]: https://myria.math.aegean.gr/~ktsap/ultrahuge_cardinals.pdf#page=2
[CZ]: https://www.math.uci.edu/~mzeman/RESEARCH/StatCatch-130727-rev.pdf#page=18
[AH]: F-almost-huge.md
[review]: F-almost-huge-review.md

