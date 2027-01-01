> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-columns-and-reflection, commit 8a0b2425228a, path jobs/2026-12-27-f-columns-and-reflection/F-truth-above-the-image.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# F and truth above the first image after recovering Choice

27 December 2026 · Continuation of [the endpoint argument][K] · [Project criteria](../../../method/criteria.md)

## Result

Write $R(T)$ for uniform arithmetic $\Sigma^0_1$ reflection. The proposed new ZFC lower bound is
$$
                         \mathrm{PA}+F\vdash R(T_s).
$$
Its maps preserve truth in higher ranks of the **final ZFC universe**, including quantification over the subsets added by the problematic successor collapse. Section 4 gives a stronger version with a specified family of predicate parameters. The maps still lack an action on arbitrary new subsets as free parameters. I have no proof of reflection for ZFC plus a huge cardinal.

The ordinary ZFC comparisons in §§5–6 give the following chain. Each theory proves $R$ of the next.
$$
 T_s\quad\longrightarrow\quad T_i\quad\longrightarrow\quad
 T_\omega^{\rm rank}\quad\longrightarrow\quad T_1^{\rm rank}
       \quad\longrightarrow\quad T_{\rm deep}.
$$
The last is the strongest ZFC theory in [K §1][K]. All four comparisons are strict for the corresponding reflection principles assuming consistency of the stronger theory at each step. A huge cardinal suffices for reflection for $T_1^{\rm rank}$. An almost 2-huge cardinal suffices for reflection for $T_s$. These upper comparisons concern the theories extracted from F.

**Status.** This is an informal proof draft. The new arguments have had adversarial review. The implication from F depends on [F §§1–6][F], [K §§2–4,6][K] and the iteration and homogeneity in [D §§2–3,8.1,10.3][D], including their earlier imports. The signed interpretation, graph record, proof-code transformation and upper master have not been reverified end to end here. No Lean check is claimed.

## 1. The statement and the new comparison

In a finite left-distributive algebra with $e*x=x$ and $x*e=e$, put $L_x(y)=x*y$ and require $x\le y\iff L_x^3(y)=e$ to be a total preorder. Write $\delta$ for the quotient level and $x(\delta(y))=\delta(x*y)$. **F** asks for arbitrarily many marked levels below $\delta(e)$. Each marked $a<b<c$ needs some $x$ with $\delta(x)=a$ and $x(a)=b,x(b)=c$. For each further mark $d>c$ one such $x$ must send every level below $c$ below $d$. Delete 1 from the size-32 classical table and mark valuation levels $0,1,2,4$. The triple witnesses in lexicographic order are $17,13,3,2$, with 17 handling the fourth-mark test. See [F §1][F] and [the elementary construction without the interval test][triple].

The two independently chosen rows in [F §2][F] allow fixation on a longer interval at position one than at the other positions. That is what allowed the comparison with both heights moving in [K (1)][K]. We apply it to a new formula comparing what a condition forces about a higher rank. Symmetry of the later forcing allows the deciding condition to be taken from an early stage, even when the formula quantifies over all subsets in the later extension. The finite problem is unchanged.

For an inaccessible $t$ use four heights, requiring existence whenever used.
$$
 \ell_1(t)=t+1,\qquad \ell_\omega(t)=t+\omega,\qquad
 i(t)=\min\{d>t:d\text{ inaccessible}\},
$$
$$
 s(t)=\min\{d>t:d\text{ inaccessible and }V_t\prec V_d\}.
$$

For such a height function $L$ let $P_L(a,b)$ require inaccessible $a<b$ and, for every $x\in V_b$, an elementary map
$$
 h:V_a\to V_b,\qquad h(r)=a,\quad r=\operatorname{crit}(h),\qquad
 x\in\operatorname{ran}(h)
$$
such that, for every formula and every finite tuple $\vec z$ from $V_a$,
$$
 V_{L(a)}\models\varphi(a,\vec z)
       \quad\Longleftrightarrow\quad
 V_{L(b)}\models\varphi(b,h\vec z).                              \tag{1}
$$
The notation $h\vec z$ means entrywise application. The two structures in (1) are sets, so this is a single first-order requirement using satisfaction. For instance at $\ell_1$ we can ask whether **there exists** a subset of $V_a$ with a specified property. We have no image term $h(A)$ for an arbitrary $A\subseteq V_a$.

Use $T_L=T(P_L)$ in the notation of [K §1][K], with the extra superscript above distinguishing the ordinal subscripts from former iteration theories. Here $T_s$ refers to the height $s$, independently of the notation for the earlier scheme in [D][D]. This is ZFC plus
$$
 \forall\alpha\ \exists a>\alpha\ \forall\beta\ \exists b>\beta\
                        [\Phi(a,b)\land P_L(a,b)].
$$
Here $\Phi(a,b)$ requires a **single** graph elementary from $V_b$ to $V_d$ for arbitrarily high extendible $d$, with critical point $a$ going to $b$. This graph may depend on $a,b$. It is distinct in role from the covering maps $h$.

## 2. Recovering the same iteration in the two tests

### 2.1. Inputs

Use the Zermelo interpretation $W$, the ZF envelope $N$ with subset agreement, the forcing universe $X_*$ and the ranks in [F §§3–5][F]. In the ground universe we have
$$
 V_\kappa\prec V_\lambda\prec V_\mu\prec V_{\lambda'}\prec V_{\theta'},
 \qquad u^+:V_{\lambda+1}\longrightarrow V_{\mu+1},
 \qquad u^+(\kappa)=\lambda,\quad u^+(\lambda)=\mu .
$$
The last map is the endpoint graph of [K §3][K], with restriction $u$ to $V_\lambda$ and critical point $\kappa$. The upper pair has critical point $\mu$, first image $\lambda'$ and cofinal target $\theta'$. Write $C=V_{\theta'}$. The endpoints through $\lambda'$ are ground rank-inaccessibles, in the sense of excluding cofinal maps from lower ranks.

The ambient comparison of [K (1), §3][K] for fixed tests is
$$
 W\models\psi(\kappa,\lambda,x,z)
 \quad\Longleftrightarrow\quad
 W\models\psi(\lambda,\mu,u^+(x),z)                              \tag{2}
$$
for $x\in V_{\lambda+1}$ and $z\in V_\kappa$, allowing omissions and finite tuples. The formula may describe the heights using their distinguished cells. It may not name $X_*,N,C$ or the graph as common parameters. In particular (2) is stronger than ordinary elementarity of $u^+$ between its two ranks.

Use the parameter-free iteration of [Hu §§15–16][Hu] as justified in [D §§2–3,10.3][D]. In that argument take $g(t)$ to be the least rank-inaccessible above $t+\omega$ with the required hierarchy, and $X_*=V_{g(\theta')}$. The iteration in $C$ agrees with the one in $X_*$ below $\theta'$, including the least successor choices. It gives the direct limits at $\kappa,\lambda,\mu,\lambda'$ and the inverse limit at $\theta'$. We keep the master from [F §5][F]. In the resulting extension write $M_t=V_t^{X_*[G_{\theta'}]}$, $M=M_{\theta'}$. Then $M$ satisfies ZFC,
$$
 M_\kappa\prec M_\lambda\prec M_\mu\prec M_{\lambda'}\prec M,
                  \qquad M\models\Phi(\kappa,\lambda).
$$

### 2.2. Lowering the parameter for the first failure

Let $Y^{V_v}$ denote the successor pairs $(Q_\xi,d_\xi)$ of the iteration in $V_v$. For $y=(Q,d)$ use the fixed ambient test from [D §3][D]
$$
 D_1(y,t)\iff g(t)\text{ exists and a condition in }Q
 \text{ forces failure of }\mathrm{DC}_\nu(\check V_{g(t)})
                         \text{ for some }\nu<d .
$$
Use its bounded formulation, including new rules. We import the following precise facts. No pair in $Y^C$ passes at any $t\le\theta'$. If some pair in $Y^C$ passes anywhere in $W$, the first passing ordinal for the entire family is attained by some $y_0\in Y^{V_\mu}$. The proof is the minimum argument of [D §2][D] on the upper pair. The smaller families at $\kappa,\lambda,\mu$ are nested in $Y^C$ by iteration agreement.

For (2) even $y_0$ can be too high. In the success case apply (2), first omitting the first height and then the second, to
$$
             \exists y\in Y^{V_v}\ \exists t\ D_1(y,t).
$$
This takes existence from $\mu$ to $\lambda$ and then to $\kappa$. Take a minimizing attainer $y_*\in Y^{V_\kappa}$ there, using Separation below a first supplied success bound. The assertion
$$
 \forall y\in Y^{V_v}\ \forall t\
   \bigl(D_1(y,t)\ \Rightarrow\ \exists w\le t\ D_1(y_*,w)\bigr)
$$
now transfers upwards from $\kappa$ through $\lambda$ to $\mu$ with $y_*$ fixed. Apply it to $y_0$. Thus $y_*$ attains the same global minimum. Use $I$ consisting of ordinals before this first success for $y_*$. In the no-success case use all ordinals. In both cases $\theta'\in I$, and **the formula defining $I$ uses only a flag and at most one member of $V_\kappa$**.

### 2.3. A certified stopping rank

For $b=\kappa,\lambda,\mu$ let $\rho_b$ be the least ground rank-inaccessible $\rho>b$ with the following properties in $W$.

1. The hierarchy exists, $V_\rho\models\mathrm{ZF}$ and $V_b\prec V_\rho$.
2. The parameter-free iteration runs through all ordinals of $V_\rho$ there, and every one of its successor pairs fails $D_1(y,t)$ for **all** $t\in I$.

These are set tests with the extra ambient quantifier bounded by the formula for $I$. The witness $\lambda'$ works for each choice of $b$. Every candidate up to $\lambda'$ computes the actual iteration below its height. Indeed for any successful candidate all its successor pairs have nonfailure at every $t<\theta'$. The ranks $V_{g(t)}$ there are cofinal in $C$. The bounded test agrees for any such pair in $C$ by [D §3][D]. Pull a rule on a set in a forcing extension of $C$ back to a sufficiently high ground set of member names, as in [D §5][D]. This gives the full dependent choice bounds over $C$ for the candidate's chosen successors. Now [D §3.1][D] gives agreement, including rejections of earlier candidates. Hence $Q_{\rho_b}$ is the actual direct limit. All the rank, hierarchy and iteration witnesses used here below or at $\lambda'$ lie in the larger envelope. Only the test for $I$ uses ambient information.

In the $Q_{\rho_b}$ extension the two ranks at $b,\rho_b$ have stabilized, and
$$
                         M_b\prec M_{\rho_b}.                    \tag{3}
$$
For (3) apply the regular-stage formula translation of [F §5][F] to the **inclusion** $V_b\prec V_{\rho_b}$. The bounded name and condition tags go to themselves, with canonical padding, and a deciding condition in $G_b$ belongs to the larger generic. The two open ranks remain unchanged. Both heights are inaccessible in the final $M$ by [Hu §§16.2–16.3][Hu] and the later tail closure. In particular the smaller direct limits have regular height, and individual lower ranks are well orderable with size below their endpoint. Regularity and these bounds already hold at $Q_{\rho_b}$.

It follows that $s(b)$ in the final model can be computed at $Q_{\rho_b}$ by searching the interval $(b,\rho_b]$. The test allows $\rho_b$ **itself**. At all smaller candidates, inaccessibility and satisfaction of the ranks are determined by the stabilized open rank at $\rho_b$. At the endpoint use its known inaccessibility and (3). We evaluate satisfaction from above the tested rank.

## 3. The ground tables and their lifts

The following argument also keeps predicate parameters, including some of rank exactly $b$. For the basic $P_s$ conclusion it suffices to use names for elements of the open rank.

### 3.1. A forcing table described by one ambient formula

Write
$$
                  B_b=\mathcal P(M_b)\cap X_*[G_b].
$$
This is the old power set at the direct limit, viewed as a set in the final model. Use the name codes from [K §6][K]. A predicate name is a relation $R\subseteq V_b$ of tagged pairs $(q,\sigma)$ where $q\in Q_b$ and $\sigma$ is a bounded stage name for a member of $M_b$. Its value is the set of $\sigma^G$ with $q\in G_b$ in such pairs. Interpret every relation, ignoring malformed entries. All members of $B_b$ occur. The set of all these names gives a $Q_b$-name for $B_b$ itself. A finite list is coded by a single subset of $V_b$ with tagged fibers and length. All tags use only finite tuples below $b$.

Form the table $F_b(p,e,\vec R)$ for $p\in Q_b$, a formula code $e$ and that list of codes. Its meaning is that the padding of $p$ to $Q_{\rho_b}$ forces
$$
        V_{s(b)}\models\varphi_e(b,B_b,\vec R^{\,G_b}).            \tag{4}
$$
Use the capped search of §2.3 and translations along the prefix inclusion. This is forcing of a **fixed** formula for set satisfaction with variable $e$. It does not require a forcing theorem indexed externally by formulas of arbitrary depth.

Here are details on the ambient definition. After finding $\rho_b$ and the data of §2.3, in $W$ take the least $\eta>\rho_b+\omega$ with the hierarchy, $V_\eta\models\mathrm{ZF}$, containing the forcing and its stage, restriction, name-code and padding data. Require the relevant sequences and sets of codes as members. Such a witness exists by $\theta'$ since the data are in $C$, including all subsets of $V_b$ and the set of coded names. Evaluate the one forcing assertion inside that set rank using set satisfaction. For any such chosen $V_\eta$, the bounded-name induction of [D §3.1][D] gives $V_\eta[H]=V_\eta^{X_*[H]}$ for the indicated forcing. The capped test uses only full ranks strictly below $\eta$, with witnesses and tables of bounded additional rank. Thus its decision agrees with forcing in $X_*$. Subset agreement gives the same satisfaction checks in $W$. This use of a larger ZF rank avoids treating the possibly long hierarchy of forcing names as a member of $V_{\rho_b+\omega}$.

For these three actual $b$ the tables are sets in $X_*$, defined there from the actual stopping ranks and bounded data. We only use the ambient selection of the stopping ranks to identify those tables. **No absoluteness of $I$ is being assumed.**

### 3.2. Moving the table

Apply (2) with one endpoint, the fixed interval parameters, and a tagged tuple coding $p,e,\vec R$. The open-rank part of $u^+$ sends $p$ to the corresponding condition $u(p)$ by the agreed recursion. The tag and fiber comparisons of [K §3][K] send the name codes entrywise. Therefore
$$
       F_\lambda(p,e,\vec R)\iff
               F_\mu(u(p),e,u^+\vec R).                          \tag{5}
$$
Crucially this is a comparison of answers. It makes no pointwise map of $Q_{\lambda+1}$, much less one of $Q_{\rho_\lambda}$.

Now for an arbitrary tagged $x\in V_{\lambda+1}$ apply (2) with **both** endpoints to the following fixed assertion about the supplied pair $(a,b)$ and input.

* There is an elementary $h^+:V_{a+1}\to V_{b+1}$, sending $a$ to $b$ and its critical point to $a$, with the input in its range. It preserves the two forcing tables in the sense of (5) on every allowed tuple.

Use the definition of the tables with the same allowed old parameters inside the assertion. On the upper side, at $(\lambda,\mu,u^+(x))$, the graph $u^+$ witnesses it by (5). Hence it holds at $(\kappa,\lambda,x)$. This statement for the lower pair can now be read with the **two actual tables** as sets. All candidate graphs, codes and tests on these tables are bounded in $X_*$, with subset agreement through $N$ and $W$. We obtain the entire ground assertion there, dropping the ambient quantifier about $I$. No choice of a uniform function of $x$ is needed.

### 3.3. Density first, decisions later

Fix a target predicate code $R$ at $\lambda$ and an arbitrary $q\in Q_\lambda$. Cover the single code for $(q,R)$ by §3.2. With $h=h^+|V_\kappa$ we have $h(q_0)=q$ and $h^+(R_0)=R$. Here the test that $q_0$ belongs to the direct limit is the recursion relativized to $V_\kappa$, transferred using the coded tuple. Use bounded-stage tags for the condition if needed.

Use the regular master for $h$ at $\kappa,\lambda$ as in [K §4][K]. The critical restriction is the identity, the three relevant open ranks agree on the iteration, and the direct-limit support and coordinate bounds are those of [F §5][F]. Splice $q_0$ before the master. This forces $h\,''G_\kappa\subseteq G_\lambda$ and hence $q\in G_\lambda$. Take a common refinement with $q$. This is density for capture of a **ground map preserving the tables** and hitting the code. At this point there is no assertion that $G_\lambda$ alone determines the higher rank at the target.

In the full extension the projection at $\lambda$ meets these dense sets. For each captured map start with the relation
$$
       \{(S^{G_\kappa},h^+(S)^{G_\lambda}):S\subseteq V_\kappa
                          \text{ is a ground code}\}.
$$

We check (4) on any source tuple of codes. Take a decision of the asserted sign in $G_{\rho_\kappa}$. By the homogeneity with a prescribed prefix in [D §8.1][D], its restriction $p$ to $\kappa$ already forces this sign when padded back. Indeed an opposing decision below that prefix could be made compatible by a symmetry fixing all prefix names. The height search, the formula code and the parameters in (4) are invariant under that symmetry. Apply this to the **unrestricted** forcing before passing to any master cone. This is the reason for including $B_\kappa$ by a prefix name.

The table comparison transfers the sign to the padding of $h(p)$, and $h(p)\in G_\lambda$ by capture. Hence that sign holds in the extension at $\rho_\lambda$, and the capped searches and ranks agree with $M$. Apply this also to the negated formula.

First use this on equality of any two codes' values. The relation above is therefore a function $H:B_\kappa\to B_\lambda$, with $H(R_0^{G_\kappa})=R^{G_\lambda}$. It extends the open-rank lift of $h$. Indeed each bounded tagged name $\tau$ has a predicate code of all $(q,\sigma)$ with $q$ forcing $\sigma\in\tau$ by the common-stage atomic comparison of [F §5][F]. This code evaluates to $\tau^{G_\kappa}$ by bounded-name coverage and the truth lemma. Its definition over the open rank takes it under $h^+$ to the corresponding code for the image name. In particular $H$ retains the ordinal action on the open rank. This also follows from the mixed equality translation of [K §6][K].

Using the comparison for all codes we have proved in $M$, for every tuple from $B_\kappa$,
$$
 V_{s(\kappa)}\models\varphi(\kappa,B_\kappa,\vec z)
 \quad\Longleftrightarrow\quad
 V_{s(\lambda)}\models\varphi(\lambda,B_\lambda,H\vec z).        \tag{6}
$$
The graph belongs to $M$ by its rank. Every target member of $B_\lambda$ is hit by some such map, by the density argument. A target in $M_\lambda$ has its preimage in $M_\kappa$ by (6) applied to membership in the open rank. This proves $P_s(\kappa,\lambda)$.

## 4. A version with predicate parameters

For inaccessible $t$ consider a family $B_t$ with
$$
                 V_t\subseteq B_t\subseteq\mathcal P(V_t),
                    \qquad |B_t|=t .
$$
Require closure under coding sequences of length $\xi<t$ by the predicate of tagged pairs $(j,x)$ with $j<\xi$ and $x$ in the $j$th member. Also require that every subset of $V_t$ defined over $V_{s(t)}$ from $t,B_t$ and finitely many members of $B_t$ belong to $B_t$. Require a member coding a well-order of $V_t$.

Let $P_*(a,b)$ require $P_s(a,b)$ with two such families, fixed before the input is chosen. Require each $x\in B_b$ to be hit by some $H:B_a\to B_b$ satisfying (6) with $a,b$ substituted for $\kappa,\lambda$ and with restriction a covering map in the sense of §1, except that hitting $x$ is demanded of $H$. For an unbounded predicate the open restriction need not hit the predicate. Write $T_*=T(P_*)$.

The previous section gives these maps for the same two families. Here are the family checks at $t=\kappa,\lambda$ in the full extension.

* The collapse at $t$ injects the old $V_{t+1}$ into $t$ using column $t+1$, since $\gamma_{t+1}>t+1$. The family contains all ordinals below $t$. Thus it has size precisely $t$. It misses some subsets by Cantor's theorem.
* The tail beyond the direct limit is $<t$-closed with the requisite dependent choice, so adds no shorter sequences of old members. Form the tagged union in the prefix extension. This is closure under codes, as literal sequences of subsets can have too high a rank.
* For a definable subset use the homogeneity argument of §3.3 on its membership test for each bounded name. In the prefix extension collect the evaluations paired with prefix conditions in the generic that force membership on padding. The ground forcing relation on this set of names is available by Separation, and both signs descend to the prefix. Thus the subset belongs to $B_t$. This even works with $B_t$ itself as a parameter.
* One can well-order the open rank already at the direct limit. To check this in the absence of a simultaneous choice of well-orders, induct that the extended rank of height $\alpha$ stabilizes by stage $\alpha$ for $\alpha<t$. At limits take unions. At coordinate $\alpha$ the collapse injects this old rank into $d_\alpha$ using least occurrence in column $\alpha$. The next tail preserves all its subsets since $d_\alpha<d_{\alpha+1}$. This is the successor step. The evaluations of the individual columns are obtained from the projected generic by the fixed iteration data. Assign each element to its least containing rank and order within that rank by its least occurrence. The relation on ordered pairs belongs to $B_t$.

The families and graphs have rank below $\mu$. Their properties in (6) are evaluated in the full $M$. It follows that $M\models\Phi(\kappa,\lambda)\land P_*(\kappa,\lambda)$. For each $\beta<\lambda$ reflect existence of such a target above $\beta$ with $\kappa$ fixed to $M_\lambda$, then transfer unboundedness back. For each $\alpha<\kappa$ reflect existence of such a first coordinate above $\alpha$ to $M_\kappa$ and transfer the universal assertion back. This proves $M\models T_*$. No single family is required to work across all pairs of cardinals.

We have used fixed auxiliary formulas with code variables, a fixed number of additional parameters and the set-model operations above. The uniform proof interpretation and arithmetic absoluteness of [F §6][F] and [K §4][K] yield the proposed
$$
                        \mathrm{PA}+F\vdash R(T_*)\ \Longrightarrow\ R(T_s).
$$
The last implication is by forgetting the families. There is no strictness claim between these two versions.

**Why the distinction matters for hugeness.** From a map in (6) one can decide membership in a measure for predicates in the source family on $[a]^r$, using the seed $H\,''a$ and $r=\operatorname{crit}(H|V_a)$. The seed is bounded in $b$, has order type $a$ and is in $V_b$. The usual proof gives fineness and normality for selectors with graphs in the family. Short sequences of predicates have tagged codes there. But even though the transfer quantifies over the *full* power set, the seed recipe needs the image of the particular predicate being tested. The example in [K §6][K] still applies to the direct-limit families. The collapse at $\lambda$ adds new predicates even on the sets of order type $\kappa$ in $[\lambda]^\kappa$. Indeed the disjoint intervals $[\kappa\cdot\xi,\kappa\cdot(\xi+1))$ for $\xi<\lambda$ have that order type. Use the new binary column to select a subfamily. If the predicate on these intervals were old, so would be the subset of $\lambda$ recovered by the same indexing. The present proof does not give decisions on all such predicates.

## 5. Strictness over the previous lower bound

This section is in ordinary ZFC. Use the operator $\mathcal L$ and $C_\delta,D,E$ from [K §1][K]. Thus $\mathcal L(P)(a,b)$ asks for ordinary coverage at $(a,b)$ with $P(r,a)$ required of each chosen critical point $r$.

**Rank-model criterion.** For the properties used here, if $\mathcal L(P)(a,b)$ holds and $V_b$ computes the relevant $P(c,a)$ correctly, then $V_a\models T(P)$. This is [K §5][K]. Briefly, the critical points of the covering maps meet every club in $a$ by covering the club. Each such point is extendible in $V_a$ by restricting its map and reflecting to $V_a\prec V_b$. The stationary set meets the external club of $d<a$ with $V_d\prec V_a$ unboundedly.

Choose one covering graph $f_0$ with critical point $c$ and $P(c,a)$. The graph lies in $V_b$ by regularity, since $|V_a|=a$. Cover it by another $f_1$ with critical point $r$, writing $f_1(g)=f_0$. Then $c<r$ since $c<a$ is in the range of $f_1$. We have $g:V_r\to V_a$ with critical point $c$ going to $r$, elementary by $f_1\circ g=f_0\circ(f_1|V_r)$. The property $P(c,a)$ in $V_b$ pulls back to $P(c,r)$ in $V_a$. The same bounded graph $g$ works into every sufficiently high rank in the club intersection. Thus $V_a$ sees $\Phi(c,r)\land P(c,r)$. The two reflections through $V_r$ and $V_c$ give the criterion. Here $V_c\prec V_r\prec V_a$ follows by the critical restriction and transfer as in [F §4][F].

**From one height to the preceding one.** Suppose $P_L(a,b)$ and $K$ is the preceding height on the list $\ell_1,\ell_\omega,i,s$. Inside $V_{L(b)}$ the assertion $P_K(a,b)$ holds by restriction of the higher comparison. To justify this, relativize each formula to the rank at $K$ of the distinguished height. The definition of the smaller height agrees at both ends, and both smaller ranks and their satisfaction tables fit. Graphs between the open ranks fit as well.

For the only delicate case $K=i,L=s$, the existence of $s(t)$ implies unboundedly many inaccessibles below $t$. For each lower bound use $t$ itself in $V_{s(t)}$ and reflect existence to $V_t$. Transfer unboundedness back to see $i(t)<s(t)$. Also $V_a\prec V_b$ by any covering map, so $i(a)<b$ by the same argument. The finite and $\omega$ cases have the required margins by inaccessibility.

For every covering map at height $L$, transfer this **single assertion** by (1) with $r$ mapping to $a$ and the distinguished height moving from $a$ to $b$. We get $P_K(r,a)$ in $V_{L(a)}$, and hence externally, by the same bounds. Therefore $\mathcal L(P_K)(a,b)$ holds. Since $K(a)<b$ with room for the tests, the criterion gives $V_a\models T_K$.

**The first successor height already suffices for the old recursion.** In $V_{t+1}$ all quantifiers over subsets of $V_t$ are available. The ordinary coverage recursion at $(c,t)$ for $c<t$ is expressible there. Individual graphs use pairs in $V_t$. The truth table of $V_t$ uses codes and finite assignments lying in $V_t$, so is coded by a subset of $V_t$. For the recursion table on triples of ordinals through $t$, use a special tag for the value $t$ and tag the lower ordinals separately. Thus no pair containing $t$ itself has to lie in $V_t$. A fixed formula checks all local clauses on the coded table. Induction in the surrounding universe proves agreement with the ordinary recursion. The same applies to $D,E$ using the same table of all needed depths.

Assume $P_{\ell_1}(a,b)$. Induct to $C_a(a,b)$ as in [K §2][K]. Given $\beta<a$ with $C_\beta(a,b)$ and arbitrary $x\in V_b$, cover $(x,\beta)$. Since $\beta$ is in range below $a$, it lies below the critical point and is fixed. Transfer the coded assertion to $C_\beta(r,a)$. This gives the induction step, with ordinary coverage as base. We have $D(a,b)$. Now each such map transfers $D(a,b)$ to $D(r,a)$, yielding $E(a,b)$. Repeat with $E$ to get $\mathcal L(E)(a,b)$. The criterion gives $V_a\models T_{\rm deep}$.

The rank models prove all the advertised reflection comparisons. For each adjacent $A,B$ we have $A\vdash R(B)$, hence $\mathrm{PA}\vdash R(A)\Rightarrow R(B)$ by the fixed proof transformation. If $\mathrm{PA}+R(B)$ proved $R(A)$, theory $A$ would prove its own consistency. This gives strictness assuming consistency of $A$.

## 6. Comparisons with large cardinals

These are upper bounds on the **extracted theories**. The arrows go from large cardinal hypotheses to reflection for those theories. Use the usual set-derived embeddings in class notation as in [Tsaprounis §2.1][Ts]. Write $J:V\to U$ with transitive target, $\kappa=\operatorname{crit}(J)$, $\lambda=J(\kappa)$ and $\mu=J(\lambda)$.

### 6.1. A huge cardinal proves reflection for the first successor theory

Suppose $U$ is closed under $\lambda$-sequences. Then $V_{\lambda+1}^U=V_{\lambda+1}$. Indeed $\lambda$ is inaccessible in $U$. Induct up to $\lambda$ using the enumerations in $U$ of its smaller ranks and closure to include every subset. At $\lambda$ itself use a $\lambda$-enumeration. Closure also preserves regularity of $\lambda$ to the outside, so $\lambda$ is inaccessible in $V$. The graph
$$
                 f=J|V_\lambda: V_\lambda\to V_\mu^U
$$
belongs to $U$ by the same enumeration and closure. It is elementary by applying $J$ to set satisfaction. Its critical point goes to $\lambda$. In $U$ this graph satisfies the comparison (1) at $(\lambda,\mu)$ for $\ell_1$, since the source successor rank is correct and $J$ carries it to the indicated target successor rank in $U$.

For each $x\in V_\lambda$, the graph covers $J(x)$. Reflect the existence of a suitable graph with this one input back by $J$. As $x$ was arbitrary we have $P_{\ell_1}(\kappa,\lambda)$ in $V$. The same property holds in $U$. All candidate graphs are coded by subsets of $V_\lambda$ and the two structures whose satisfaction is tested are the same. Satisfaction for each code agrees, without needing every higher rank to agree.

Repeat the pointwise reflection, this time requiring of the graph at $(\lambda,\mu)$ that its critical point satisfy $P_{\ell_1}(\kappa,\lambda)$. The same $f$ works. This yields $\mathcal L(P_{\ell_1})(\kappa,\lambda)$ in $V$. Since $\kappa+1<\lambda$ with room for the tables, §5 gives $V_\kappa\models T_1^{\rm rank}$.

### 6.2. An almost 2-huge cardinal proves reflection for the elementary height theory

Assume closure under sequences of lengths below $\mu$. Now $V_\mu^U=V_\mu$ and $\mu$ is inaccessible outside, by the preceding induction below $\mu$. As before $f\in U$. We have $V_\kappa\prec V_\lambda\prec V_\mu$. For the first inclusion use the critical restriction of $f$. Transfer by $J$ for the second.

The cardinal $\lambda$ is measurable in $U$ by elementarity and hence in $V$ by rank agreement. Thus $\mu$ is measurable in $U$ as well. In $U$, the club of $d<\mu$ with $V_d\prec V_\mu$ meets the inaccessibles above $\lambda$ by Mahloness. Each such $d$ has $V_\lambda\prec V_d$ by the two inclusions into $V_\mu$. It follows that $s(\lambda)<\mu$ and is computed correctly. Likewise $s(\kappa)<\lambda$ by measurability of $\lambda$.

Now $f$ satisfies (1) for $s$ in $U$ since $J(s(\lambda))=s(\mu)^U$. Repeat the two pointwise reflections of §6.1. The intermediate assertion $P_s(\kappa,\lambda)$ agrees between $V$ and $U$ by $s(\lambda)<\mu$. This gives $\mathcal L(P_s)(\kappa,\lambda)$. The criterion applies since $s(\kappa)<\lambda$, giving $V_\kappa\models T_s$.

### 6.3. A comparison with exact structural reflection

ZFC with a pair for unrestricted $\Pi_2$-ESR proves $R(T_s)$. Here is a separate argument. By [Bagaria–Lücke, corrected Theorem 1.7(ii),(v) and Definition 1.6][BL] the least lower cardinal $a$ is weakly parametrically 2-exact for some $b$. Both are inaccessible. For every $x\in V_b$ we can take a transitive $\Pi_2(V_{a+1})$-upwards correct $K$ with $V_a\cup\{a\}\subseteq K$ and
$$
 j:K\to H_\tau=V_\tau,\qquad \tau\in C^{(1)},\quad \tau>\beth_b,
 \quad j(r)=a,\quad r=\operatorname{crit}(j),\quad j(a)=b,\quad
 x\in\operatorname{ran}(j).
$$
We only need inputs in $V_b$ here. The preimage of the hierarchy through $b$ gives the actual $V_a$ inside $K$ by transitivity and inclusion of every element. Consequently $j|V_a$ is elementary into $V_b$ and covers $x$. In particular $V_a\prec V_b$ by critical restriction and transfer, so $s(a)\le b$.

For each sign use the test saying that the first inaccessible $d>t$ with $V_t\prec V_d$ exists and that $V_d$ satisfies the given signed formula on $(t,\vec z)$. This test is $\Sigma_2$. Existentially supply the hierarchy through $d+\omega$ and satisfaction tables for all the ranks tested. One universal block verifies completeness of the power sets. All other checks can be bounded, including regularity, strong limit, satisfaction recursion and the failure of all smaller candidates, using the supplied ranks for functions and finite codes. This also works with a variable formula code and separate parameters encoded below $a$ for the finite tuple. Keep $a$ itself as a separate parameter.

At $t=a$, for each tuple from $V_a$ the true sign passes down to $K$ by the stated correctness, then forward to $V_\tau$ by $j$. Every positive witness in $V_\tau$ is correct externally because it includes the hierarchy and $V_\tau$ is an actual limit rank. Thus $s(b)<\tau$ exists and we have (1) for $s$ with this $j|V_a$. Varying $x$ gives $P_s(a,b)$. Also $s(a)<b$, since $V_{s(b)}$ sees $b$ qualifying above $a$ and this existence reflects to $V_b$.

For each original $j$, the target $V_\tau$ now sees $P_s(a,b)$ by the rank bounds, so $K$ sees $P_s(r,a)$. This last assertion is true externally. All inputs in $V_a$ are in $K$, its lower ranks through $a$ are correct, and each witness graph is genuine. For the higher truth comparisons apply the same signed test downwards at both $r$ and $a$ using $s(r)\le a$ and $s(a)<b$. The former bound follows from $V_r\prec V_a$. Each true sign holds inside $K$, where uniqueness of the signed answer follows by elementarity into $V_\tau$. This argument needs no external identification of the higher ranks computed by $K$. Thus $\mathcal L(P_s)(a,b)$ holds, and §5 gives $V_a\models T_s$.

These comparisons do not place $T_s$ on either side of a huge cardinal. I have no matching upper comparison here for the extra families of §4.

## Assessment

**Continue on F.** The simultaneous choices in the same finite algebra give (2). The new use is to compare the answers to tests about a later forcing while the conditions and names being moved still belong to the earlier segment. It gives a strict increase in the proposed lower bound. The serious remaining issue is to transport individual predicates from the successor collapse or to recover a full measure by a different argument. Simply increasing the height of (1) does not by itself provide an image for a newly added predicate.

The most important review targets are the low parameter in §2.2, agreement of the stopping iterations in §2.3, and the use of homogeneity before the master in §3.3. The earlier imports remain part of the proof obligation. For related work see [Hu][Hu], [the project literature review][Lit], [Bagaria–Lücke][BL] and [Friedman, Definition 7.5][Fr] for second-order embeddings between ranks. The present test also specifies a critical image and demands coverage for each input. No priority claim, unrestricted ESR lower bound or separation from LT is intended.

[F]: F-full-rank.md
[K]: F-coverage-and-endpoint.md
[D]: ../exact-structural-reflection/F-super-A2.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[BL]: https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf
[Ts]: https://myria.math.aegean.gr/~ktsap/ultrahuge_cardinals.pdf
[triple]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[Lit]: ../../../literature/f-hugeness/F-hugeness-literature-review.md
[Fr]: https://cpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/CocCalc-univ100212-vuau9g.pdf
