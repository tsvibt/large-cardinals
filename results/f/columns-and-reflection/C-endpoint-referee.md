> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-columns-and-reflection, commit 8a0b2425228a, path jobs/2026-12-27-f-columns-and-reflection/C-endpoint-referee.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Referee notes on the endpoint and shorter embeddings for C

27 December 2026 · Paper argument

**Conclusion.** The endpoint argument survives the checks below. A smaller sufficient assumption uses a family of short maps and one additional map whose target contains that family. The short maps may disagree above their common restriction. Their targets need no correctness relative to the universe. All of the new conditions are assumptions in the proof. The finite question is unchanged.

Write $T_X=\mathrm{ZFC}+X$. The main comparisons are
$$
 T_{B^-}\vdash\exists\beta\ (V_\beta\models T_{B_0}),\qquad
 T_{B_0}\vdash\exists S\ (V_S\models T_{\mathrm{Frag}_{\rm top}}),
 \qquad T_{\mathrm{Frag}_{\rm top}}\vdash C .
$$
In fact $T_{\mathrm{Frag}_{\rm top}}$ also proves there is a rank model of ZFC with a huge cardinal. The argument uses the tree algebra from [the upper audit, U1–U2][U] and its rank-embedding construction from [the F upper note, §§3–4][B]. I checked the changes needed at possibly singular ranks and for the competing rows. I have not independently reconstructed the entire tree algebra. No lower-bound interpretation, ESR equivalence or forcing argument is needed here.

## 1. Endpoint normalization

Write $B^-$ for (12) alone in [the F upper note][B]. It gives inaccessible
$\kappa<\lambda<\alpha<\nu<\beta$ and an elementary $U:V_\alpha\to V_\beta$ with critical point $\kappa$, $U(\kappa)=\lambda$, $U(\lambda)=\nu$ and $\theta=\sup U\,''\lambda<\alpha$.

The assertion $B_0$ requires inaccessibles $\kappa,\lambda,\nu$, ordinals $\kappa<\lambda<\theta<\nu<\sigma$, and an elementary
$$
 u:V_\theta\longrightarrow V_\sigma,\qquad
 \operatorname{crit}(u)=\kappa,\quad u(\kappa)=\lambda,\quad
 u(\lambda)=\nu,\quad\theta=\sup u\,''\lambda,
$$
where $V_\theta,V_\sigma$ both satisfy ZFC. All ranks in this note are actual ranks. All uses of elementarity between sets use set satisfaction.

**Source cut.** For any inaccessible $\lambda$ there are cofinally many $\gamma<\lambda$ with $V_\gamma\prec V_\lambda$. Given a starting rank, close under witnesses to all formulas over the set $V_\lambda$ by countably many successive bounds. Each bound exists by regularity and $|V_\xi|<\lambda$ below $\lambda$. For such $\gamma$, transfer gives $V_{U(\gamma)}\prec V_\nu$. Their union is $V_\theta\prec V_\nu$. In particular $V_\theta\models\mathrm{ZFC}$ and $V_{U(\gamma)}\prec V_\theta$. Also $\theta>\lambda$ since $\kappa+1<\lambda$.

**Target cut.** Under $B^-$ put $\sigma=\sup U\,''\theta$. For cofinally many $r=U(\gamma)<\theta$ as above, $V_r\prec V_\theta$. Transfer gives $V_{U(r)}\prec V_{U(\theta)}$. Their union gives $V_\sigma\prec V_{U(\theta)}$. Relativizing formulas to $V_\theta$ first shows that $U|V_\theta$ is elementary into $V_{U(\theta)}$, so it is elementary into $V_\sigma$ as well. In particular $V_\sigma\models\mathrm{ZFC}$. The graph has rank below $\beta$ because $\sigma\le U(\theta)<\beta$. Thus $V_\beta\models T_{B_0}$.

**A second normalization.** Starting with $B_0$ alone, repeat the source cut to obtain $V_\theta\prec V_\nu$. For cofinally many $r=u(\gamma)<\theta$ we again have $V_r\prec V_\theta$. Now $V_{u(r)}\prec V_\sigma$ follows by applying $u$ separately to every formula relativized to $V_r$. This step does not require $V_\theta\in V_\theta$. With $S=\sup u\,''\theta$, the union gives $V_S\prec V_\sigma$, allowing equality. We can use $u$ with target $V_S$, and $V_{u(r)}\prec V_S$ for the displayed $r$.

## 2. A bounded family and one additional map

Use inaccessibles $\kappa<\lambda<\nu$, $\lambda<\theta<\nu$, $V_\theta\models\mathrm{ZFC}$ and an elementary
$$
 h:V_\lambda\longrightarrow V_\theta,\quad
 \operatorname{crit}(h)=\kappa,\quad h(\kappa)=\lambda,\quad
 \sup h\,''\lambda=\theta .
$$
A **fragment** is a triple $(r,s,H)$ with $\lambda<r<\theta$, $s>\nu$, $V_r\prec V_\theta$, $V_s\models\mathrm{ZFC}$ and an elementary $H:V_r\to V_s$ extending $h$ with $H(\lambda)=\nu$.

Let $\mathrm{Frag}_{\rm top}$ require these parameters together with

* a fragment $(r_*,D,H_*)$,
* for arbitrarily high $r<\theta$, a fragment $(r,s,H)$ with $s<D$.

There is no requirement $r<r_*$ in the second clause. The top map serves to transfer one conclusion back. The other maps supply the individual trees.

**Rank model from $B_0$.** Use the normalized $S$ of §1 and $h=u|V_\lambda$. Relativization gives elementarity into $V_\nu$, hence into $V_\theta$ by the source cut. This $h$ belongs to $V_S$ since its values have rank below $\theta<\nu$. For the cofinal $r=u(\gamma)$ above, the triples
$$
                   (r,u(r),u|V_r)
$$
are fragments with $u(r)<S$ and $V_{u(r)}\prec V_S$. Each individual graph lies in $V_S$ since its rank is bounded by $u(r)$ plus a fixed finite margin. Consequently $V_S$ satisfies the single statement that for every $\xi<\theta$ there is a fragment with $r>\xi$.

Apply Collection **inside $V_S$** to this statement. It gives a set of fragments there whose source heights are cofinal in $\theta$, with target heights bounded by a common $\tau<S$. Choose $r_*$ from the original cofinal family with $D=u(r_*)>\tau$. Its fragment lies in $V_S$ and supplies the first clause. Thus $V_S\models T_{\mathrm{Frag}_{\rm top}}$. This proof never collects the original sequence of restrictions of $u$ inside $V_S$. That sequence could be cofinal in rank.

## 3. From fragments to all finite lists of marks

For a list of increasing inaccessible marks impose the following test on each triple $a<b<c$. Require one $b<\delta<c$ with $V_\delta\prec V_c$. For every $w<b$ and $z<\delta$ require a proper tree $x$ at some width $s>c$, below the next mark if there is one, with
$$
 d(x)=a,\qquad x(a)=b,\qquad x(b)=c,\qquad x(c)=s,\qquad
 x^2(w)<s,\qquad x(z)<s.
$$
The tree and width may depend on both inputs. Write $W'(n;p,q)$ for existence of such a list of $n$ marks ending at $p,q$. This is one set-theoretic formula, including the tree construction and satisfaction predicates.

**Absoluteness check.** At widths strictly below a full ZFC rank $V_\eta$, the hierarchy of legal trees, restriction and product agrees with the surrounding universe. One way to check this is to carry out the recursion of [U1][U] internally. At a fixed width the earlier alphabets are already sets there, by induction on width and internal Replacement. The candidate well-founded trees are coded on finite paths over these alphabets with set labels. The products of the relevant sets, the finite paths, all their subsets and all graphs between the indicated sets are the same inside and outside. Well-foundedness is absolute here, since all subsets testing it belong to the rank. The recursion on children and each legality test therefore agree. This argument uses internal ZFC and fullness, without any regularity assumption on $\eta$. At a width equal to an inaccessible critical point $\kappa$ one also uses [U2][U] for the separate fact that each raw tree at width $\kappa$ lies in $V_\kappa$.

The triple test passes upward from any such rank containing its witnesses. Merely counting the indices $b\times\delta$ need not bound the ranks of arbitrary external choices when the larger rank has singular external height. For downward transfer the proof below uses elementary inclusion on the assertion of existence itself.

**Central triple.** The same source cut as in §1, using any fragment and its action on $\lambda$, gives $V_\theta\prec V_\nu$. Use $\delta=\theta$ for $(\kappa,\lambda,\nu)$. For given $w<\lambda$, $z<\theta$ take a small fragment with
$$
                  r>\max\{\lambda,z,h(w)\}+1 .
$$
Choose $\max\{\lambda,z,h(w)\}<t<r$. The tree of width $H(t)$ with mask $H\,''t$ and children $y\mapsto H(y)$ on the width-$t$ algebra is legal by the prefix calculation of [§4][B]. Both ranks compute the smaller widths absolutely as just checked. At a prefix width $v$ the mask length $p$ satisfies $v\le H(p)$, so clipping gives $R_v H(y)=R_v H(R_p y)$ for a child input of sufficient width. For $v\le\kappa$ the clipped raw tree is fixed, including the endpoint by U2. These are the prefix checks where restricting the domain could have caused a problem. The trajectory is $\kappa,\lambda,\nu,H(t)$ since $t<\nu$, and
$$
              x(z)=H(z)<H(t),\qquad x^2(w)=H(h(w))<H(t).
$$
The width lies strictly between $\nu$ and $s<D$. Hence the tree is available in $V_D$. This proves the entire central triple test in $V_D$ with a single $\delta$.

**A second supply of maps.** For every $\kappa<\gamma<\lambda$ such that $V_\gamma\models\mathrm{ZFC}$, the map $h|V_\gamma:V_\gamma\to V_{h(\gamma)}$ is elementary with critical point $\kappa$ and image $\lambda$ of $\kappa$. Its graph lies in $V_\theta$, since $h(\gamma)<\theta$. The target satisfies ZFC by transfer of set satisfaction. Thus $V_\theta$ satisfies the statement that such a map to some full ZFC rank exists for every indicated $\gamma$. This statement uses only $\kappa,\lambda$. Pass it down to $V_{r_*}$, then by $H_*$ to $V_D$. For every $\lambda<\rho<\nu$ with $V_\rho\models\mathrm{ZFC}$, there is in $V_D$ an elementary
$$
             k:V_\rho\to V_\tau,\quad
             \operatorname{crit}(k)=\lambda,\quad k(\lambda)=\nu,
             \quad V_\tau\models\mathrm{ZFC},\quad \tau<D.
$$
In particular $\rho=\theta$ works. This avoids choosing an inaccessible above a specified bound in a possibly singular interval.

**Induction.** Prove $V_\theta\models W'(n;\kappa,\lambda)$ for $n\ge2$. The base has no triples. Keep the old list in $V_D$ and append $\nu$. All old witnesses have widths below $\theta<\nu$. The new triples, with $p,q$ old marks below $\kappa$, are covered as follows.

| Triple | Reason |
|---|---|
| $(\kappa,\lambda,\nu)$ | The central construction above. |
| $(p,q,\nu)$ | Transfer the test for $(p,q,\lambda)$ by $H_*$. |
| $(p,\lambda,\nu)$ | Transfer the test for $(p,\kappa,\lambda)$ by $H_*$. |
| $(p,\kappa,\nu)$ | Apply $k$ at $\rho=\theta$ to the test for $(p,\kappa,\lambda)$ and use upward absoluteness from $V_\tau$. |

For the two $H_*$ rows, first use $V_{r_*}\prec V_\theta$ on the assertion that the indicated triple passes the test without a next-mark bound. Its parameters are just the three marks. The old witness family itself need not belong to $V_{r_*}$. The conclusion is $V_D\models W'(n+1;\lambda,\nu)$. Transfer by $H_*$ to $V_{r_*}$ and then by inclusion to $V_\theta$. This proves the induction with no uniformity in the choice of fragments beyond the two clauses of §2.

## 4. Finite extraction and the order of choices

For $C(n)$ the same list $S_0<\cdots<S_n$ must support $n$ moves. Initially $w=S_n$. A row $P$ starting at $S_0$ must satisfy $w<P(S_0)$ and $P^2(w)<\infty$. For each $i<n$ a competing row at $S_0$ must agree through $S_i$ on this list and take $P(S_i)$ at most to $P(S_{i+1})$. Update $w$ to $P^2(w)$. Here levels are the classes of the total preorder $L_x^3(y)=e$ in a finite left-distributive algebra with left identity and right zero $e$.

Choose the first $n+1$ marks as the list and then $n$ consecutive blocks of $2n+4$ marks. At each step write the fresh block in the following order.
$$
 w<b<t<c<d<M_n<N_n<\cdots<M_1<N_1 .
$$
The old bound $w$ need not be a mark. Take the $\delta$ for $(S_0,b,c)$ **before** choosing its tree $A$. In $V_c$ the trees for $(S_i,b,t)$ witness, for $1\le i\le n$, existence of trees with trajectory $S_i,b,t_i,\infty$ for *some* $t_i>b$. Indeed the old widths are below $c$. Only $S_i,b$ are parameters. Reflect this existence to $V_\delta\prec V_c$ to get $t_i<\delta$ and corresponding trees $Z_i$. With the chosen tuples as parameters, elementarity upward verifies the witnesses in $V_c$.

Now take $A$ for $(S_0,b,c)$ at the two inputs $w$ and $z=\max_i t_i$. Its width is below $d$. After raw padding to a common larger width, monotonicity gives
$$
                   A^2(S_i)\le A^2(w)<d,\qquad A(t_i)<d .
$$
Here $S_n\le w$ persists through all moves. A tree chosen before reflecting the $t_i$ would have had no reason to preserve these unmarked inputs.

For $1\le i\le n$ take any tree $Y_i$ for $(c,M_i,N_i)$ and put $R_i=Y_i*(A*Z_i)$. The tree identities $(x*y)\circ x=x\circ y$ and $d(x*y)=x(d(y))$ give
$$
 d(R_i)=A(S_i)>b,\quad R_i(A(S_i))=M_i,\quad
 R_i(M_i)=Y_i(A(t_i))<N_i .
$$
The last inequality uses $A(t_i)<d<M_i$ and $Y_i(M_i)=N_i$. Set $D_i=R_1\circ\cdots\circ R_i$, with $D_0$ the identity. Apply these left multiplications in the same nested order to $A$ to obtain one row $P_i$ with $P_iD_i=D_i A$. Each $D_i$ fixes through $b$ and each $P_i$ starts at $S_0$. The inequalities $N_i<M_{i-1}$ for $i>1$ show that $D_i$ is ordinary and strictly increasing through $M_i$ and takes $M_i$ below $N_1$.

Take $P=P_n$. Rows $R_j$ with $j>i$ fix all $A(S_\ell)$ for $\ell\le i$. Thus $P_i$ agrees with $P$ through $S_i$ and, for $i<n$,
$$
 P_i(P(S_i))=D_i A^2(S_i)<D_i(M_{i+1})=P(S_{i+1}).
$$
Also $P(S_0)=b$ and $P^2(w)=D_n A^2(w)<N_1$. This supplies the next block's hypothesis.

All these computations can be made at one common width, for example $\theta$ since the original list and witnesses come from $V_\theta$. Include $e$, cuts at the initial levels and the chosen trees as generators. Finiteness of the generated algebra is [U1][U]. The bound $x^3(d(x))=\infty$ holds on the generators and propagates by
$$
             (x*y)^3(d(x*y))=x\big(y^3(d(y))\big).
$$
Consequently $L_x^3(y)=e$ exactly when $d(y)\ge d(x)$, by the first-move transport identity and uniqueness of the label with first move at the marker. Thus the computations concern precisely the realized levels of the required finite preorder, proving $C$. No test of every realized level below the third mark was used.

## 5. Two other formulations

**Fixed correctness degree.** Keep $h,\theta$ as in §2. In place of the two clauses of $\mathrm{Frag}_{\rm top}$, require cofinally many source heights of fragments with $V_s\prec_{\Sigma_m}V$ at their targets. Here $m$ is any one fixed standard degree sufficient for the single formula $W'(n;p,q)$, allowing all its parameters. Denote this assertion by $\mathrm{Frag}_m$. No claim about the minimal degree is needed.

By §1, $B_0$ gives $V_S\models T_{\mathrm{Frag}_m}$, using $V_{u(r)}\prec V_S$ at the original cofinal restrictions. Conversely $T_{\mathrm{Frag}_m}\vdash C$ by performing the enlargement of §3 in the ambient universe. Use any one fragment for the two transferred triples and to obtain $k$ at $\theta$. Use high enough fragments separately for the central tree at each pair of inputs. The resulting $W'(n+1;\lambda,\nu)$ descends to the chosen target $V_s$ by the fixed correctness degree, and then to the source by elementarity. The argument only needs correctness for this conclusion. The bounded family of §2 avoids that requirement altogether.

**Cofinal elementary targets.** Let $G_{\rm elem}$ require the same $h,\theta$ and a full ZFC rank $V_D$ with fragments having source heights cofinal in $\theta$, target heights cofinal in $D$, and $V_s\prec V_D$ at each such target. One may require the two cofinalities jointly. By the normalization of §1, $B_0$ gives this assertion in the universe, with $D=S$. Also $G_{\rm elem}$ gives $V_D\models T_{\mathrm{Frag}_{\rm top}}$ by the same internal Collection argument as §2, so it suffices for $C$.

The rank-model conclusion from $B_0$ established here is for $\mathrm{Frag}_{\rm top}$ or fixed $\mathrm{Frag}_m$. The choice $D=S$ can give $D=\sigma$. To infer $V_S\models G_{\rm elem}$ by that argument would require a further cut with the full elementarity comparisons retained. Collection inside $V_S$ applies to the fragment predicate. It does not supply a truth predicate for full correctness relative to $V_S$. I have no proof here of $T_{B_0}\vdash R(T_{G_{\rm elem}})$ and no separation result for that question.

## 6. Calibration and limits of the conclusions

For any fragment $(r,s,H)$ of §2 define
$$
 U_H=\{Y\subseteq\mathcal P(\lambda):H\,''\lambda\in H(Y)\}.
$$
The seed is a subset of $\nu$ of order type $\lambda=H(\kappa)$ and belongs to $V_s$. All the source subsets, functions and sequences testing the measure are in $V_r$. The seed includes $H(\xi)$ for every $\xi<\lambda$, giving fineness. For a regressive choice the value at the seed belongs to the seed and equals some $H(\xi)$, giving normality. Intersections of fewer than $\kappa$ measure-one sets work by fixation of their index ordinal. Thus $U_H$ is a fine normal $\kappa$-complete ultrafilter concentrating on sets of order type $\kappa$, the usual measure formulation of hugeness. It has rank bounded by $\lambda$ plus a finite margin, so $V_\theta$ contains and verifies it. The same proof works directly with $u$ under $B_0$.

For uniform arithmetic $\Sigma^0_1$ reflection $R$, the rank models give, over PA,
$$
 R(T_{B^-})\ \Longrightarrow\ R(T_{B_0})
 \Longrightarrow\ R(T_{\mathrm{Frag}_{\rm top}})
 \Longrightarrow\ C,\qquad
 R(T_{\mathrm{Frag}_{\rm top}})\ \Longrightarrow\ R(T_{\rm huge}) .
$$
For the reflection arrows use proof translation via the fixed rank-model argument and arithmetic absoluteness. For $C$ instantiate the fixed proof at each numeral and use the finite witness test. Reversing any displayed arrow over PA would give the corresponding theory on the left its own consistency, assuming that theory is consistent. This calibrates sufficient assumptions. It leaves open the comparison between $C$ and huge reflection as well as the implication from $R(E_{\rm sch})$ to $C$.

**Decision — continue with the same finite question.** Choosing the main tree after the finitely many auxiliary inputs are known is the feature permitting the endpoint cut. The shorter embeddings occur only in the upper proof. No new rule, model code or correctness test enters a finite table.

[U]: ../full-domain-triples/reports/F-upper-bound-audit.md
[B]: ../exact-structural-reflection/F-almost-2-huge-upper.md
