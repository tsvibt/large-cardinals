> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-columns-and-reflection, commit 8a0b2425228a, path jobs/2026-12-27-f-columns-and-reflection/C-endpoint-upper.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 7 links remapped; one sentence written as a reply restated. Not peer reviewed.

# How much embedding is needed for one column?

27 December 2026 · Paper proof and correction to F-one-column.md

**Correction to the proposed reversal.** The suggestion at the end of [F-one-column.md](F-one-column.md) targeted the wrong implication. If the earlier fixed-degree lower bounds hold and $E_{\rm sch}$ is consistent, then $E_{\rm sch}\nvdash C$. The open calibration is whether $\mathrm{PA}+R(E_{\rm sch})\vdash C$.

**Positive result.** I get a smaller sufficient hypothesis $J$ for $C$. In the [old upper proof for F][U], a row had to work on a whole interval in the eventual algebra. For a single column we can postpone choosing the main row until we know two inputs. Different choices of inputs can use unrelated embeddings. The other essential step is to reflect existence of a competing row, allowing its third point to change.

Write $T_X=\mathrm{ZFC}+X$ for a single assertion and $R$ for uniform arithmetic $\Sigma^0_1$ reflection. My upper comparison is

$$
\mathrm{PA}\vdash
 R(T_B)\ \Longrightarrow\ R(T_{B^-})\ \Longrightarrow\
 R(T_{B_0})\ \Longrightarrow\ R(T_J)\ \Longrightarrow\ C.
$$

Here $B$ is the earlier sufficient hypothesis for F. Each adjacent implication is strict assuming consistency of the theory on its left. Also $T_J$ proves $R(T_{\rm huge})$. This locates the **sufficient hypothesis**. Neither a lower bound of hugeness for $C$ nor a separation of F from $C$ follows. The new upper proof uses the tree lemmas in [U §§3–4][U] and [the hierarchy audit][A]. It is independent of the lower-bound interpretation and forcing arguments.

## 1. The obstruction to a proof in the scheme

For $m\ge1$ let $E_m$ be ZFC plus the assertion $e(m)$ that there are inaccessible $p<q<d$, an ordinal $q<t<d$, and an elementary embedding

$$
 i:V_q\longrightarrow V_t,\qquad
 \operatorname{crit}(i)=p,\qquad i(p)=q,\qquad \sup i\,''q=t,
 \qquad V_p\prec V_q\prec V_t\prec_{\Sigma_m} V_d.
$$

Use all parameters from the smaller rank in the last comparison. The scheme $E_{\rm sch}$ takes the separate axioms $e(1),e(2),\ldots$. The witnesses can change with the degree.

The conditional obstruction uses only the following claim for each fixed standard $m$.

$$
                 \mathrm{ZFC}+C\vdash\operatorname{Con}(E_m).
                 \tag{1}
$$

The [two-copy step][L] uses the next row to carry all earlier coordinates twice and to supply a competing row at each position. The reduction in F-one-column.md gives precisely these data from $C$. The [interpretation][I], [forcing argument][D] and [fixed-degree proof][T] are then intended to give arithmetic reflection for the degree-$m$ diagram theory. That theory proves $e(m)$ by taking the empty predicate, so its arithmetic reflection gives (1). This part retains the status of the earlier drafts. In particular the present argument does not certify the inherited interpretation, the singular limit of the forcing iteration, or the uniform proof transformation in F-uniform-reflection.md.

Suppose there were one proof of $C$ in the scheme. Take the maximum degree it uses, or 1 if there is none. The higher correctness test implies each lower one, so $E_m\vdash C$ for this specific $m$. Now (1) gives $E_m\vdash\operatorname{Con}(E_m)$. Gödel's second incompleteness theorem contradicts consistency of $E_m$, which follows from consistency of the scheme. This reasoning requires no uniformity in (1).

The surviving target has a different quantifier order. It would suffice to produce a PA-verifiable procedure which, on input $n$, gives an $E_{\rm sch}$ proof of the individual existential assertion $C(\bar n)$. The degree can depend on $n$. Arithmetic reflection then supplies the finite witness. Showing externally that each true instance has a proof would give no such procedure with PA-verified correctness.

## 2. The finite question

A nonempty finite table with distinguished $e$ satisfies

$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z).
$$

Write $L_x(y)=x*y$. Require $x\le y$ iff $L_x^3(y)=e$ to define a total preorder. Let $\delta(x)$ be the level of $x$ in its chain of classes, with top $\infty=\delta(e)$. A row $x$ acts on levels by $P(\delta(y))=\delta(x*y)$ and starts at $\delta(x)$. Left distributivity and $x*e=e$ make the action well defined and monotone.

**One column, $C$.** For every $n\ge1$, ask for such a table and one fixed list $S_0<\cdots<S_n<\infty$ allowing $n$ successive moves. Start at $w=S_n$.

1. Choose a row $P$ starting at $S_0$ with $P(S_0)>w$ and $P^2(w)<\infty$.
2. For each $1\le i\le n$ there is a row $Q_i$ starting at $S_0$ with
   $$
    Q_i(S_j)=P(S_j)\quad(j<i),\qquad Q_i(P(S_{i-1}))\le P(S_i).
   $$
3. Update $w$ to $P^2(w)$.

The square is composition of actions. This is a $\Pi^0_2$ question with an elementary finite certificate. No embeddings, trees or correctness tests enter the certificate.

**Control.** In the size-64 classical residue table retain the rows with $L_x^3(x)=0$. In valuation levels, with 6 the top, the previously computed row 3 takes $0,1,2,3,4,5$ to $2,3,4,5,6,6$. For $(S_0,S_1)=(0,1)$ it clears the first test, with $P^2(1)=5$. The prefix would require $Q(0)=2$ and $Q(2)\le3$, impossible by strict increase before saturation. Removing the prefix test loses the position witnesses in the [edge calculation][L]. The example concerns that particular row.

## 3. A sufficient rank hypothesis

Use full cumulative ranks and ordinary set satisfaction throughout. The assertion $J$ consists of the following data.

* There are inaccessible $\kappa,\lambda,\nu$ and ordinals $R,D$ with
  $$
    \kappa<\lambda<R<\nu<D,\qquad V_R\prec V_\nu.
  $$
* There is an elementary $U:V_R\to V_D$ with critical point $\kappa$, $U(\kappa)=\lambda$, and $U(\lambda)=\nu$.
* For each $w<\lambda$ and $z<R$ there is an elementary $H:V_r\to V_s$ with the same critical point and the same two images, where
  $$
    \lambda<r<\nu<s<D,\qquad V_r\models\mathrm{ZFC},
    \qquad H(w)<r,\qquad z<r.                                  \tag{2}
  $$

No agreement of maps on a common domain is required. Since $V_\nu$ satisfies ZFC, so do $V_R,V_D$ and the individual $V_s$. Here $V_a\models\mathrm{ZFC}$ uses set satisfaction on all axiom codes. One can transfer it between elementary set structures by checking the axiom codes, which are fixed.

**Theorem.** $\mathrm{ZFC}+J\vdash C$.

The two inequalities in (2) are where the finite operations enter. To apply a row twice to $w$ it is enough that its first image is still an input. The competing rows will supply a finite list of other inputs, and only the largest one has to fit under $r$.

## 4. From a short map to a row

I use the raw well-founded trees $\mathcal L_l$ of [U §3][U] with the construction checked in [A, U1–U2][A]. At width $l$ the ordinary inputs are the ordinals below $l$ and $l$ itself is the marker. A mask acts by increasing enumeration and then constantly by the marker. Its first moved point is $d(x)$, with the marker as default. A proper tree has mask of order type $q<l$, a finite iterate taking $d(x)$ to the marker, and a legal child rule $C_x$ on $\mathcal L_q$. Multiplication is $x*y=C_x(R_q y)$ where $R_q$ is restriction. The full mask has the unique identity label $e$.

Here are the facts used below. Restriction clips actions and is a surjective homomorphism. Padding a proper label to a larger width preserves ordinary outputs and changes the old marker to the new one. It is a homomorphism with the identity padded to the identity. Cuts at $a<l$ act identically below $a$ and saturate from $a$ on. The algebra is left distributive, has $x*e=e$, is locally finite, and satisfies

$$
        (x*y)\circ x=x\circ y,\qquad d(x*y)=x(d(y)).             \tag{3}
$$

**Absoluteness.** The construction at every $l<a$ is absolute to a full $V_a\models\mathrm{ZFC}$, including a singular height. Indeed, carry out the set recursion there. Induct on width. With all smaller alphabets fixed, the carrier for coding trees by finite paths, node data and masks is the same set by the inductive hypothesis. The rank has all subsets of each of its sets. Hence candidate codes agree, as do tests of well-foundedness by subsets of the node set. The child recursion computing legality, restriction and products then agrees by well-founded induction. The extra assertion $\mathcal L_\kappa\subset V_\kappa$ element by element uses inaccessibility as in [U §3.4][U]. Each proper mask there is bounded, there are fewer than $\kappa$ children, and child induction bounds all their raw codes at one smaller width.

Take $H$ from (2). Choose
$$
       \max\{\lambda,H(w),z\}<l<r,\qquad m=H(l)<s.
$$
In particular $l<\nu<m$. At width $m$ use mask $H\,''l$ with child rule $y\mapsto H(y)$ on $\mathcal L_l$. Both relevant tree constructions are absolute. The graph on these children lies in $V_s$ since it is a subset of $\mathcal L_l\times\mathcal L_m$ there.

For clarity, here is the prefix verification from [U §4][U] in these ranks. At $t\le m$ let $q_t=\operatorname{otp}(H\,''l\cap t)$. Then $t\le H(q_t)$. At $t\le\kappa$ the prefix is the identity. For $t>\kappa$ we have $q_t<t$, since otherwise the images of all ordinals below $t$ would be below $t$, forcing first $\lambda<t$ and then $\nu<t$, impossible as $q_t\le l<\nu$. The trajectory follows $\kappa,\lambda,\nu$ until clipped, then saturates. Use the child rule

$$
                  y\longmapsto R_t H(y)\quad (y\in\mathcal L_{q_t}).
$$

Elementarity and restriction give the product equation and preserve the identity. Evaluation at $H(i)$ for $i<q_t$ gives $H(y(i))$ clipped at $t$, and the endpoint equation has both sides saturated. First moves clip in the same fashion. An image point $H(i)$ is in the child mask exactly when $i$ is in the original mask. For a shorter prefix $v<t$ use

$$
                 R_v H(y)=R_v H(R_{q_v}y),
$$

by $v\le H(q_v)$ and elementarity of restriction. Surjectivity gives the whole shorter rule. At $v\le\kappa$ the restricted raw tree is fixed individually, including width $\kappa$. That observation also gives the required unchanged children when the proper mask is an initial segment. These are the legality tests by induction on $t$. Attaching a root over well-founded children preserves well-foundedness.

The resulting $x$ in $V_D$ has

$$
 d(x)=\kappa,\quad x(\kappa)=\lambda,\quad x(\lambda)=\nu,\quad
 x(\nu)=m,\quad x^2(w)=H(H(w))<m,\quad x(z)=H(z)<m.             \tag{4}
$$

This proof uses a different $x$ for each requested pair if necessary.

## 5. Constructing arbitrarily many marks

Let $W(n;a_*,b_*)$ say that there are $n\ge2$ increasing inaccessible marks ending in $a_*,b_*$. For each marked triple $a<b<c$ require a single $\eta$ with

$$
                   b<\eta<c,\qquad V_\eta\prec V_c.
$$

For each $w<b$ and $z<\eta$ require some $x\in\mathcal L_m$ with $c<m$ and, when there is a next mark above $c$, with $m$ strictly below that mark. Require

$$
 d(x)=a,\quad x(a)=b,\quad x(b)=c,\quad x(c)=m,\qquad
                    x^2(w)<m,\quad x(z)<m.                      \tag{5}
$$

All parameters in the universal tests are bounded by marks. Actual witnesses in a full ZFC rank remain valid in a larger such rank by §4. The assertion for a triple with no next mark does not impose an external bound on the widths.

I claim $V_R\models W(n;\kappa,\lambda)$ for every $n\ge2$. This is induction in the ambient ZFC with a single first-order definition of $W$. The two-mark base is empty of tests.

First obtain an auxiliary map in $V_D$. In $V_\nu$, for every $\kappa<\gamma<\lambda$ with $V_\gamma\models\mathrm{ZFC}$, there is an elementary embedding of $V_\gamma$ into a ZFC rank with critical point $\kappa$ and image $\lambda$ of $\kappa$. Indeed $U|V_\gamma$ has target $V_{U(\gamma)}$ with $U(\gamma)<\nu$ and its graph lies in $V_\nu$. The assertion uses only $\kappa,\lambda$ as parameters. It transfers to $V_R$ by inclusion and then to $V_D$ by $U$. In $V_D$ take the new source height to be $R$ itself, since $\lambda<R<\nu$ and $V_R\models\mathrm{ZFC}$. We obtain

$$
 k:V_R\longrightarrow V_\tau,\qquad
 \operatorname{crit}(k)=\lambda,\qquad k(\lambda)=\nu,\qquad
             \tau<D,\quad V_\tau\models\mathrm{ZFC}.             \tag{6}
$$

For the step, keep the old list from $V_R$ and append $\nu$ in $V_D$. The old widths are below $R<\nu$. The new triples are exhausted by four cases, with $p,q$ old marks below $\kappa$.

| New triple | Witness |
|---|---|
| $(\kappa,\lambda,\nu)$ | Take $\eta=R$ and apply (4) separately for each $w,z$. |
| $(p,q,\nu)$ | Apply $U$ to the old assertion at $(p,q,\lambda)$. |
| $(p,\lambda,\nu)$ | Apply $U$ to the old assertion at $(p,\kappa,\lambda)$. |
| $(p,\kappa,\nu)$ | Apply $k$ to the old assertion at $(p,\kappa,\lambda)$. |

In the last line, the assertion is true first in $V_\tau$. This rank has all the required $w,z$ once the triple and $\eta$ are fixed. Its witnesses work in $V_D$. Thus $V_D\models W(n+1;\lambda,\nu)$. Transfer the existential assertion back by $U$. This completes the induction without fixing any particular old list under the pullback.

## 6. Constructing the finite table

For $C(n)$ take $(n+1)+n(2n+4)$ marks by §5. The first $n+1$ give $S$. Work at common width $R$, padding all labels. All original widths are below $R$. For each of the $n$ moves use one successive fresh block, with the old bound $w$ shown on the left.

$$
        S_n\le w<b<t<c<d<M_n<N_n<\cdots<M_1<N_1.
$$

**Choose the auxiliary trees for the competitors first.** For $(S_0,b,c)$ take the $\eta$ of §5. For $1\le i\le n$ the triple $(S_i,b,t)$ has a witness of width below $c$. Consequently in $V_c$ there exists a tree starting at $S_i$ with trajectory $S_i,b,t_i,\text{marker}$ for *some* $t_i>b$. Only $S_i,b$ are parameters. By $V_\eta\prec V_c$ we obtain such a tree $Z_i$ with $b<t_i<\eta$ and width below $\eta$. Elementarity back up with the chosen parameters verifies the witness in $V_c$.

Now choose the main tree $A$ for $(S_0,b,c)$ in (5) at $w$ and $z=\max_i t_i$. Its width is below $d$. Monotonicity yields

$$
      A^2(S_i)\le A^2(w)<d,\qquad c<A(t_i)<d\quad(1\le i\le n).
$$

This addresses a specific failure of the direct choice. Had we fixed $A$ before arranging the $t_i$, the fact $t<c$ alone would not ensure $A(t)$ ordinary.

**Build the actual rows.** For each $i$ take any $Y_i$ for $(c,M_i,N_i)$. Set $R_i=Y_i*(A*Z_i)$. Equation (3) gives

$$
 d(R_i)=A(S_i)\in(b,c),\qquad
 R_i(A(S_i))=M_i,\qquad R_i(M_i)=Y_i(A(t_i))<N_i.               \tag{7}
$$

Indeed $A*Z_i$ sends $A(S_i)$ to $A(b)=c$, then $c$ to $A(t_i)$. The action $Y_i$ fixes $A(S_i)$ and sends $c$ to $M_i$. The last inequality uses $A(t_i)<d<M_i$.

Let $D_i=R_1\circ\cdots\circ R_i$ with rightmost action first and $D_0$ the identity. Put $P_0=A$ and let $P_i=R_1*(\cdots*(R_i*A)\cdots)$. Each $P_i$ is one row. Repeated use of (3) gives

$$
                P_iD_i=D_i A,\qquad d(P_i)=S_0.
$$

Each $D_i$ fixes all inputs through $b$. For $i\ge1$ it is strictly increasing and ordinary through $M_i$, taking $M_i$ below $N_1$ by (7) and $N_j<M_{j-1}$ for $j>1$. A factor $R_j$ fixes $A(S_l)$ when $j>l$.

Take $P=P_n$ and $Q_i=P_{i-1}$. The fixation just proved gives $P(S_0)=b$ and $Q_i(S_l)=P(S_l)$ for $l<i$. For the last agreed point,

$$
 \begin{aligned}
 Q_i(P(S_{i-1}))&=D_{i-1}A^2(S_{i-1})\\
                &<D_{i-1}(M_i)=P(S_i).
 \end{aligned}
$$

The equality at the right uses $R_i(A(S_i))=M_i$. Also
$$
                  P^2(w)=D_n A^2(w)<N_1
$$
since $D_n$ fixes $w$. The new bound exceeds $w$ and the next block starts above it.

**One algebra for every move.** Include $e$, cuts at $S_0,\ldots,S_n$, and the finitely many selected $A,Z_i,Y_i$ across the blocks. Take the subalgebra generated by these labels. It is finite by local finiteness. All generators satisfy $x^3(d(x))=R$ and the condition propagates by (3) since

$$
                (x*y)^3(d(x*y))=x\big(y^3(d(y))\big).
$$

As $e$ is the unique label with first move $R$, we get

$$
          L_x^3(y)=e
        \quad\Longleftrightarrow\quad x^3(d(y))=R
        \quad\Longleftrightarrow\quad d(y)\ge d(x).
$$

The last step uses monotonicity and fixation below the first move. Thus the chain of levels is exactly the realized first moves, with the required row actions. The cuts realize the initial list and (3) realizes all subsequent coordinates, including every updated bound. This proves $C$.

## 7. Strict improvement of the sufficient hypothesis

Use these three assertions in addition to $J$.

* $B^-$ says there are inaccessibles $\kappa<\lambda<\alpha<\nu<\beta$ and an elementary $v:V_\alpha\to V_\beta$ with critical point $\kappa$, $v(\kappa)=\lambda$, $v(\lambda)=\nu$ and $\sup v\,''\lambda<\alpha$.
* $B$ adds the condition from [U (13)][U]. The rank $V_\beta$ sees elementary maps with the same critical point and two images, on inaccessible source heights cofinal below $\nu$ and above $\lambda$, with inaccessible targets and one common restriction to $V_\lambda$.
* $B_0$ says there are inaccessibles $\kappa,\lambda,\nu$ and ordinals $\kappa<\lambda<\theta<\nu<\sigma$ with $V_\theta,V_\sigma$ models of ZFC and an elementary $u:V_\theta\to V_\sigma$ with critical point $\kappa$, $u(\kappa)=\lambda$, $u(\lambda)=\nu$ and $\theta=\sup u\,''\lambda$.

**From $B$ to a model of $B^-$.** In $V_\beta$ the common restriction $h$ has $\sup h\,''\lambda<\nu$ by regularity. Choose a source height above that supremum. Its map witnesses $B^-$ in $V_\beta$.

**From $B^-$ to a model of $B_0$.** Put $\theta=\sup v\,''\lambda<\alpha$. There are cofinally many $\gamma<\lambda$ with $V_\gamma\prec V_\lambda$. Close any given starting ordinal under witness-rank bounds for all formulas over the set $V_\lambda$ in countably many steps, using regularity and $|V_\xi|<\lambda$ below $\lambda$. Transfer gives $V_{v(\gamma)}\prec V_\nu$. Their union is $V_\theta\prec V_\nu$. Also $\theta>\lambda$ by evaluating at $\kappa+1$. The restriction $v|V_\theta:V_\theta\to V_{v(\theta)}$ is elementary and the target satisfies ZFC. Its graph has rank below $\beta$. This is $B_0$ in $V_\beta$.

**From $B_0$ to a model of $J$.** Repeat the source argument with $u$. We have $V_\theta\prec V_\nu$ and a cofinal family $r=u(\gamma)<\theta$ with $V_r\prec V_\nu$ and $V_r\prec V_\theta$. Use only $r>\lambda$. For every such $r$, $V_{u(r)}\prec V_\sigma$. To justify the last comparison apply elementarity of $u$ to each formula expressing agreement with its relativization to the rank $V_r$, with parameters there. This works on formula codes since both structures are sets. It uses no truth predicate for $V_\theta$ inside itself.

Put $S=\sup u\,''\theta$. The union gives $V_S\prec V_\sigma$, allowing equality. Work inside $V_S$. For every $w<\lambda$ and $z<\theta$ there is a map as in (2) with $s<S$ in place of $s<D$. Indeed, externally take one of the displayed $r$ above $\max\{u(w),z,\lambda\}$ and use $u|V_r$ with target height $u(r)$. Each individual graph lies in $V_S$. These are absolute set tests.

Apply Collection **inside $V_S$** to the statement just proved for all pairs $(w,z)$. There is a set of witnesses there whose target heights are bounded by some $\xi<S$. The original family of restrictions need not be a set in $V_S$. Externally choose one more of the displayed heights $R=u(\gamma)$ high enough that $D=u(R)>\xi$. Then $V_R\prec V_\nu$ and $U=u|V_R$ has graph in $V_S$. The collected witnesses cover, in particular, all $w<\lambda,z<R$ since $R<\theta$. This proves $V_S\models T_J$.

**A model of hugeness from $J$.** Use $U$ from §3 and define

$$
        \mathcal U=\{Y\subseteq\mathcal P(\lambda):
                           U\,''\lambda\in U(Y)\}.
$$

The seed belongs to $V_D$ and has order type $\lambda=U(\kappa)$ in $\nu$. Thus the ultrafilter concentrates on sets of order type $\kappa$. It is fine since every $U(\xi)$ for $\xi<\lambda$ is in the seed. A regressive choice at the seed equals one of those $U(\xi)$, giving normality. The critical point gives $\kappa$-completeness by transfer of short intersection sequences. All the relevant tests and the resulting measure are of rank below $R$ since $V_R$ is a full ZFC rank above $\lambda$. Therefore $V_R$ satisfies the measure formulation of hugeness used in [U §7.3][U].

**Arithmetic comparison.** Each rank model above gives a fixed proof of the uniform arithmetic reflection assertion for the indicated theory by soundness in the rank and arithmetic absoluteness. Over PA, transform a proof of a halting assertion by the weaker theory into a proof of that assertion by the stronger theory, using this fixed derivation. For $R(T_J)\Rightarrow C$ instantiate the proof in §§3–6 at each numeral and apply reflection to the existential finite test. These are PA-verifiable proof transformations. A reverse implication over PA for any adjacent arrow at the start of this note would give the left theory its own consistency, since it proves the right-hand statement. The same reasoning separates $R(T_J)$ from $R(T_{\rm huge})$ under consistency of $T_J$.

### A separate obstruction even if the earlier lower bound fails

Strip $J$ down to the single embedding $U:V_R\to V_D$ with the same critical point, images and ordinal inequalities. Retain inaccessibility of $\kappa,\lambda,\nu$ and $V_R,V_D\models\mathrm{ZFC}$. Delete $V_R\prec V_\nu$ and the entire family (2). Call the resulting condition $K$.

Even $T_K$ proves that $V_D$ satisfies the single assertion $\forall m\ge1\,e(m)$. Indeed $U$ fixes $V_\kappa$ pointwise. Restricting there gives $V_\kappa\prec V_\lambda$. Transfer this set-satisfaction assertion by $U$ to get $V_\lambda\prec V_\nu$. In $V_D$ take $h=U|V_\lambda$ and $t=\sup h\,''\lambda$. The graph belongs to $V_D$ since it is a subset of $V_\lambda\times V_\nu$ there. We have $\lambda<t<\nu$ by $h(\kappa+1)=\lambda+1$ and regularity of $\nu$. The same witness-bound calculation used above gives $V_t\prec V_\nu$, hence $V_\lambda\prec V_t$ by the common elementary inclusion in $V_\nu$. The restriction $h:V_\lambda\to V_t$ is elementary since its range lies there and it is elementary into $V_\nu$. Thus $(p,q,t,d,i)=(\kappa,\lambda,t,\nu,h)$ works simultaneously for every internal degree.

It follows that $T_K\vdash R(E_{\rm sch})$. Consequently $E_{\rm sch}\nvdash K$ if the scheme is consistent. Also $\mathrm{PA}+R(E_{\rm sch})\nvdash R(T_K)$ if $T_K$ is consistent. These are independent checks on a limitation of the method. They do not rule out a construction of $C$ avoiding $K$.

## 8. Scope and next decision

**Review.** F-one-column-referee.md considers the obstruction, the reduction to the older interpretation, and the first improvement $B^-$. C-endpoint-referee.md checks the cut at $B_0$ and develops an intermediate version with a common restriction, called $\mathrm{Frag}_{\rm top}$ there. The final $J$ above dispenses with that agreement. In the intermediate version take $R=r_*$ and $U=H_*$. Then $V_R\prec V_\theta\prec V_\nu$ and a fragment with $r>\max\{h(w),z\}$ supplies (2). The weaker formulation (2) was checked separately in the adversarial review. The use of (6) at the whole source rank adapts the second review's argument. These are paper checks relying on the cited tree lemmas.

**Prior work and limits.** The closest finite constructions are the columns and trials in [Hu §§5 and 12][Hu] and the [fresh-edge and two-copy proof][L]. The pertinent background on LD systems and the one-generator comparison is in the [project literature review][lit]. I make no priority claim. The existing implication F $\Rightarrow C$ uses the fresh-edge lemma. The new proof cannot simply be used for F. The inputs covered by (5) are selected before forming the finite algebra, and its other realized levels need not be covered by that same row. The unmarked inputs needed by $C$ can all be anticipated by §6.

**Decision — continue.** Keep the finite question unchanged. For a matching upper bound, the first open implication is $\mathrm{PA}+R(E_{\rm sch})\vdash C$. A route using the current $J$ in every instance runs into a concrete obstacle. Its single map crossing the first image already yields a huge measure. Try to construct only the actions used by a fixed finite sequence of moves from degree-dependent hypotheses. On the lower side, a stronger lower bound for $C$ could instead rule out the proposed calibration. No proof here resolves either issue.

[I]: ../exact-structural-reflection/F-bounded-embedding.md
[D]: ../exact-structural-reflection/F-super-A2.md
[T]: ../exact-structural-reflection/F-exact-structural-reflection.md
[U]: ../exact-structural-reflection/F-almost-2-huge-upper.md
[lit]: ../../../literature/f-hugeness/F-hugeness-literature-review.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[L]: ../full-domain-triples/drafts/F-two-copies-Mahlo.md
[A]: ../full-domain-triples/reports/F-upper-bound-audit.md

