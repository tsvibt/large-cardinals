> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-columns-and-reflection, commit 8a0b2425228a, path jobs/2026-12-27-f-columns-and-reflection/F-coverage-and-endpoint.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# F, iterated coverage and the measure at the endpoint

27 December 2026 · Continuation of [the full-rank argument][F] · [Project criteria](../../../method/criteria.md)

## Results

Write $R(T)$ for uniform arithmetic $\Sigma^0_1$ reflection. The two proposed lower bounds are
$$
 \mathrm{PA}+F\vdash R(T_{\rm deep}),\qquad
 \mathrm{PA}+F\vdash R(T_{\rm measure}).
$$

* $T_{\rm deep}$ uses ZFC. Elementary maps cover whole ranks, with a recursion on their critical points. This theory proves reflection for the previous one **including** the optional coverage clause of [F §6.1][F]. Section 5 separates the bounds and locates the new one below reflection for unrestricted $\Pi_1$ exact structural reflection (ESR).
* $T_{\rm measure}$ uses ZF. It has arbitrarily high cardinals with huge ultrafilters at arbitrarily high targets, together with coverage at successor ranks. Section 6 explains the obstruction to recovering the measure in the model of Choice.

This proof draft has had informal adversarial review of the arguments. It depends on [F §§1–6.1][F] and its imports, including the signed interpretation, graph record, collapse iteration and PA soundness transformation. There is no Lean verification. Section 5 is independent of that interpretation.

**The finite question is unchanged.** In a finite left-distributive algebra with $e*x=x$, $x*e=e$, put $L_x(y)=x*y$ and require $x\le y\iff L_x^3(y)=e$ to be a total preorder. Write $\delta(x)$ for its quotient level and $x(\delta(y))=\delta(x*y)$. Ask for arbitrarily many marked levels below $\delta(e)$. Each marked $a<b<c$ needs some $x$ with $\delta(x)=a,\ x(a)=b,\ x(b)=c$. For each further mark $d>c$ one such $x$ must send every level below $c$ below $d$. In the 32-element classical table delete 1 and mark $0,1,2,4$ by valuation. The triple witnesses in order are $17,13,3,2$, with 17 for the fourth-mark test. [Dropping the interval clause][triple] admits an elementary construction.

The extra information comes from the two independent rows used in [F §2][F]. They restore the first-position witness on an otherwise weakened edge. The resulting threshold lies **above all six coordinates of the image cell**. This gives both the simultaneous comparison of two heights and room for the cell itself.

## 1. Covering maps and their depth

Use inaccessible $a<b$. In ZF we mean limit ordinals above $\omega$ receiving no cofinal map from a lower rank. A covering map for $x$ at $(a,b)$ is an elementary
$$
 h:V_a\longrightarrow V_b,\qquad h(r)=a,\quad r=\operatorname{crit}(h),
 \qquad x\in\operatorname{ran}(h).
$$
Write $\operatorname{Cov}(a,b)$ if every $x\in V_b$ has such a map. The map and $r$ can depend on $x$. For a property $P$ of two ordinals let $\mathcal L(P)(a,b)$ mean that every $x\in V_b$ has a covering map with $P(r,a)$. Require inaccessibility of the two endpoints throughout. Define
$$
 C_\delta(a,b)\iff \operatorname{Cov}(a,b)\ \land\
            \forall\beta<\delta\ \mathcal L(C_\beta)(a,b).
$$
The map may depend on $\beta$ as well. Thus $C_0$ is ordinary coverage. These $C_\delta$ are unrelated to the earlier finite one-column problem $C$. Use the two properties
$$
 D(a,b)=C_a(a,b),\qquad E(a,b)=D(a,b)\land\mathcal L(D)(a,b).
$$

**This recursion has a sharp ceiling.** If $C_\delta(a,b)$ then $\delta\le a$. Induct on $\delta$. Each $\beta<\delta$ gives some $r<a$ with $C_\beta(r,a)$, so $\beta\le r<a$. The extra clause of $E$ asks that a child attain its own ceiling. Asking for the parent's depth in that child would be impossible.

For a second version put a superscript $+$ on all these predicates. Replace the map by an elementary $h:V_{a+1}\to V_{b+1}$ taking $a$ to $b$, with $h(r)=a$ as before, and require coverage of every $x\in V_{b+1}$. Restriction gives the ordinary version by induction.

Write $T(P)$ for ZFC plus
$$
 \forall\alpha\ \exists a>\alpha\ \forall\beta\ \exists b>\beta\
                  [\Phi(a,b)\land P(a,b)].
$$
Here $\Phi$ is [F (13)][F]. At inaccessible $a<b$ there is one graph $f$ that is elementary $V_b\to V_d$ for arbitrarily high extendible $d$, with critical point $a$ and $f(a)=b$. Only the codomain varies after $f$ is chosen. Put
$$
 T_{\rm deep}=T(E),\qquad T_{\rm old}=T(\operatorname{Cov}).
$$
The earlier $T^+$ drops $P$ entirely.

For $T_{\rm measure}$ use ZF with the same unbounded quantifiers on $a,b$ and require $E^+(a,b)$ and a fine normal $a$-complete ultrafilter on $[b]^a$ concentrating on sets of order type $a$. Completeness refers to sequences of length $<a$. Normality means that a function into $b$ selecting an element of its argument on a measure-one set is constant on a measure-one set. We use these tests directly, without invoking Łoś's theorem in ZF.

## 2. The two moving heights give the recursion

Use the ambient Zermelo interpretation $W$, its ZF envelope $N$, and
$$
 V_\kappa\prec V_\lambda\prec V_\mu,\qquad
 u:V_\lambda\to V_\mu,\quad \operatorname{crit}(u)=\kappa,\quad u(\kappa)=\lambda
$$
from [F §§3–4][F]. The three endpoints are rank-inaccessible. We need a specific extra fact from that proof. For the fixed tests below the ambient comparison identifies
$$
  \psi(\kappa,\lambda,x,z)
       \quad\longleftrightarrow\quad
  \psi(\lambda,\mu,u(x),z)                                      \tag{1}
$$
for $x\in V_\lambda$ and fixed old arguments $z\in V_\kappa$. The heights are defined from the two distinguished cells. The graph $u$ is never a named old parameter.

For absoluteness use one recursion table on $(\delta+1)\times(b+1)^2$ for all smaller endpoint pairs. At each depth test the displayed recurrence, using set satisfaction for the ranks and quantifying over graphs between them. For $\delta\le\mu$, $b\le\mu$, the required hierarchies, candidate graphs, assignment sets, satisfaction tables, cofinality tests and recursion tables are bounded by $V_{\mu+\omega}$, including the finite overhead for the successor version. This bound lies inside the later envelope and the forcing universe of [F §5][F]. In $W$ ask for the hierarchy and tables satisfying the recursion. The witnesses constructed in $N$ work in $W$ by agreement on all subsets of each set of $N$. Conversely the candidate relations on these domains in $W$ belong to $N$, where uniqueness and correctness hold. No recursion theorem for arbitrary classes of $W$ is needed.

Fix $\beta<\kappa$. If $C_\beta(\kappa,\lambda)$ holds, for any $x\in V_\lambda$ the right side of (1) can assert
$$
 \exists h\ [h\text{ covers }u(x)\text{ at }(\lambda,\mu)
         \ \land\ C_\beta(\operatorname{crit}(h),\lambda)] .
$$
Use $u$ itself. Reflect by (1), keeping $\beta$ fixed. This yields $\mathcal L(C_\beta)(\kappa,\lambda)$. Omitting the last conjunct gives ordinary coverage without a premise. One formula with the table and the variable $\beta$ gives the entire implication for every $\beta<\kappa$ inside $N$. Transfinite induction there yields $D(\kappa,\lambda)$. Apply (1) once more with $D$ as the child condition. Again $u$ witnesses the upper assertion. Hence
$$
                            E(\kappa,\lambda).                   \tag{2}
$$
The proof uses the separate ambient comparison from F. A map between the two open ranks alone would not justify (1).

## 3. Including the cell itself

This section gives the ZF result. The ZFC argument can skip it.

**Endpoint graph.** In [F §3][F] and [the graph proof §§2–4][B], change the source range to
$$
   \operatorname{cell}(x)<\mathfrak d
          \quad\text{or}\quad\operatorname{cell}(x)=\mathfrak d
$$
and do the same with $\mathfrak b$ on the target. Use this explicit disjunction because the strict relation on cells need not be total. Both tests persist and reflect on visible images. The proof changes in the following places.

* In late pairing the chosen position-seven action fixes the whole cell $\mathfrak d$, since its last coordinate is strictly below $\ell$. Thus the argument using the old label at the new past column still applies. At the endpoint the image cell is exactly $\mathfrak b$.
* In [F (9)][F] the high action still fixes the cell of every source input. The genuine first-position witness still passes the two bits, and eligibility of the middle label comes from the other label at that same cell. The high action need not fix $\mathfrak b$. The prohibition on both tuples, and the old-argument check, are unchanged.
* Keep the same stored functions on the two past times. In the graph search use the new two range tests, schedule a pair on this enlarged domain and take a record cell **strictly above** $\mathfrak b$. The comparison just proved applies to two pairings of a common representative. This is the needed complementarity check in [B §3][B]. Both input cells are still strictly below the recording cell. No reading of a label on itself has been introduced.

Every well-founded label exactly at $\mathfrak d$ represents a subset of $V_\lambda$, since its members lie below the cell. Conversely, for any such subset $A$, comprehension at $\mathfrak d$ records precisely the lower well-founded representatives whose classes belong to $A$. That row is well-founded and represents $A$. The identical argument applies at $\mathfrak b$. Separate the graph using the bisimilarity record on $\mathcal P(V_\lambda)\times\mathcal P(V_\mu)$ and use subset agreement to put it in $N$. Use this one selection throughout, defining $u$ as the restriction to the open rank. The earlier proof applies to this restriction. No comparison of graphs from different selections is needed. We have
$$
              u^+:V_{\lambda+1}\to V_{\mu+1},
        \qquad u^+(\lambda)=\mu,\quad u^+|V_\lambda=u .           \tag{3}
$$

**All formula codes.** A finite assignment of subsets need not itself belong to $V_{\lambda+1}$. Encode $(A_i:i<n)$ by the one subset
$$
             Z=\{\langle i,y\rangle:i<n,\ y\in A_i\}
                    \subseteq V_\lambda .
$$
Keep $n$ separately. The fixed formula for the $i$th fiber on $Z,i,A_i$ identifies the corresponding image fiber, since every index is fixed. Use the fixed assertion of set satisfaction on the power set of the indicated rank with assignment decoded from $Z,n$. The simultaneous comparison transfers it to the other rank. The tables exist and agree by the bounded checks in §2. This proves elementarity in (3) for all internal codes, and the same comparison gives (1) on the enlarged range with $u^+$ in place of $u$. Section 2 now gives $E^+(\kappa,\lambda)$.

**The measure.** In $N$ put $I=[\lambda]^\kappa$. Each member of $I$ is bounded in $\lambda$ by regularity, so $I\subseteq V_\lambda$. Likewise $u^+(I)=[\mu]^\lambda$ by the definition using bijections, which are themselves bounded for individual members. The seed $s=u\,''\lambda$ has order type $\lambda$ and is bounded in $\mu$. Define
$$
          \mathcal U=\{A\subseteq I:s\in u^+(A)\}.
$$
The Boolean operations give an ultrafilter, fineness follows from $u(\xi)\in s$ for $\xi<\lambda$, and the seed's order type gives concentration on order type $\kappa$. To see completeness, code a sequence of length $\eta<\kappa$ of measure-one sets by the same fiber construction. The code and the intersection transfer with every index fixed. For normality the graph of a regressive selector on a measure-one set is a subset of $V_\lambda$. Its image at $s$ is some $u(\xi)$ with $\xi<\lambda$, so the corresponding constant fiber has measure one.

The ultrafilter and all tests on it have rank below $\mu$, as do the tables for $E^+(\kappa,\lambda)$. Thus $V_\mu$ sees both conclusions at the same pair. It need not contain $u^+$. For every $\beta<\lambda$ reflect the existence of a target above $\beta$ with both properties and fixed $\kappa$ to $V_\lambda$. This gives unbounded targets there. For every $\alpha<\kappa$ reflect the existence of such a cardinal above $\alpha$ to $V_\kappa$ and transfer the universal assertion back. Hence
$$
                         V_\lambda\models T_{\rm measure}.
$$

## 4. Passing through the collapse iteration

Work in the forcing universe $X_*$ of [F §5][F]. Use the same parameter-free iteration, upper master, two regular endpoints for the lower master and rank model $M=M_{\theta'}$ of ZFC. Write $M_a$ for the full rank of height $a$ in this extension. Keep (2) in the ground universe. We show that $M$ satisfies $E(\kappa,\lambda)$.

**Eligible endpoints.** Use the ground set of rank-inaccessible $b\le\lambda$ with $V_b\prec V_\lambda$, allowing equality. It contains both $\kappa,\lambda$. Along any ground covering map $h:V_a\to V_b$ under consideration we have
$$
 V_r\prec V_a\prec V_b,\qquad r=\operatorname{crit}(h).
$$
Indeed the restriction at $r$ is the identity and takes the rank as a set to $V_a$. Transfer the resulting agreement formula by formula for the second inclusion. A cofinal map from a lower rank to $r$ would transfer to a cofinal map to $a$ with unchanged values. Thus $r$ is rank-inaccessible. This keeps every child inside the ground set of endpoints. At each of these endpoints the iteration agrees with the larger one by elementarity and the agreement proof imported in [F §5][F]. The stages are cofinal, the limit is direct, the endpoint remains inaccessible and all later tails preserve its open rank. These are exactly the hypotheses used for [F §6.1][F].

**Density with a prescribed ground property.** Fix $a<b$ among these endpoints. Suppose every ground $x\in V_b$ has a covering $h$ with a specified ground condition $P(r,a)$. We use $P$ equal to truth, $C_\beta$ or $D$. At $Q_b$ take any condition $q$ and any bounded name for an element of $M_b$. Bring both to one stage $\xi<b$ by padding and canonical name translation. Cover the single tuple there, obtaining
$$
      h(\eta,q_0,\sigma)=(\xi,q,\tau),\qquad P(r,a).
$$
The tuple convention uses the bounded representatives. By the defining recursions the preimages are also a stage, a condition and a name.

The two regular endpoint calculation of [F §§5,6.1][F] applies at $a,b$. In particular $h(q_1)\restriction a=q_1\restriction r$ for $q_1\in Q_a$ with padding understood. At each later direct limit the individual bounds on image supports are jointly bounded by rank-inaccessibility, since $Q_a\subseteq V_a$. Below $\sup h\,''a$ the possible values at one image coordinate depend only on a bounded source stage made small below $a$. From that supremum on the image tails are empty. Thus [Hu Lemma 16.1][Hu] gives the master with empty prefix at $a$. Splice $q_0$ padded to $a$ before it. This forces $h\,''G_a\subseteq G_b$, hence $q\in G_b$. Take a common refinement with $q$. The regular-stage forcing translation of [F §5][F] lifts $h$ to a map on the two open ranks taking $\sigma^{G_a}$ to $\tau^{G_b}$ with the same ordinal action. This proves density. Bounded names locally exhaust $M_b$ by stabilization.

All these statements concern ground sets of pairs, tests and names. The final generic projects to a generic for each $Q_b$, even under the masters used to construct $M$. Each graph remains elementary between the stabilized ranks and belongs to $M$ by its rank. No generic has to contain the images under all ground maps. For each demand it suffices that **one** suitable map lifts.

**Induct in the extension.** Simultaneously for the eligible ground pairs and $\delta\le\kappa$ prove
$$
             C_\delta^{\rm ground}(a,b)\ \Longrightarrow\
                          M\models C_\delta(a,b).
$$
Use the density conclusion first without the extra condition, then separately for each $\beta<\delta$ with ground condition $C_\beta(r,a)$. The induction hypothesis on the child pair supplies exactly the required assertion in $M$. Ordinal indices do not change. This yields $D$ at $(\kappa,\lambda)$ and at every relevant child having ground $D$. A last density argument with ground $D$ gives $\mathcal L(D)$ there as well.

In $M$ the original $\Phi(\kappa,\lambda)$ holds by [F §6][F]. The two reflections through $M_\lambda$ and $M_\kappa$ apply to the conjunction with $E$ and give $M\models T_{\rm deep}$. The predicates are single first-order assertions using bounded tables. The transfinite inductions are carried out inside ZF set universes. No externally indexed family of extra histories or proof assumptions is used. The proof-line verification and arithmetic absoluteness in [F §6][F] apply to this set model and, separately, to the ground rank of §3. This is where the two proposed PA implications use the old uniformity argument.

## 5. Strict comparisons in ZFC

Let $T_{\rm ESR}$ be ZFC plus the existence of a pair for unrestricted $\Pi_1$-ESR as in [Bagaria–Lücke, corrected Theorem 1.7][BL]. Each theory in the following display proves $R$ of the next.
$$
 \mathrm{ZFC}+\text{a huge cardinal}
 \quad\longrightarrow\quad T_{\rm ESR}
 \quad\longrightarrow\quad T(E)
 \quad\longrightarrow\quad T(D)
 \quad\longrightarrow\quad T(\operatorname{Cov}) .
$$
Only the first arrow is taken directly from [BL, Corollary 8.5][BL]. These comparisons locate the **lower theories**. None gives an upper bound on F.

**A rank-model lemma.** Assume $\operatorname{Cov}(a,b)$ and $\mathcal L(P)(a,b)$ where $P$ is $\operatorname{Cov},D$ or $E$. Then $V_a\models T(P)$.

First there are stationarily many $r<a$ extendible in $V_a$. For a club $B\subseteq a$ cover $B$ by $f:V_a\to V_b$ with critical point $r$ going to $a$. The preimage is club in $r$ and $f$ fixes the ordinals below $r$, so $r\in B$. For $r<\xi<a$ the restriction $f|V_\xi$ is in $V_b$ and witnesses the extendibility requirement for this $\xi$ there. Reflect its existence into $V_a\prec V_b$. This holds for every $\xi$, giving the assertion. Intersect that stationary set with the external club of $d<a$ such that $V_d\prec V_a$. The club exists by closing under bounds on least witness ranks for all formulas and parameters in each lower rank, using regularity and the sizes of those ranks. This uses truth for the set $V_a$ in the surrounding universe only.

Choose a covering $f_0:V_a\to V_b$ with critical point $c$ satisfying $P(c,a)$. The graph lies in $V_b$ by regularity, since $|V_a|=a<b$. Cover that graph by another $f_1:V_a\to V_b$, say $f_1(g)=f_0$ and $f_1(r)=a$ at its critical point. Then $f_1$ takes the critical point of $g$ to $c<a$, so that point is below $r$ and equals $c$. The domain of $g$ is $V_r$ and $g(c)=r$. Its values are in $V_a$. To see full elementarity into $V_a$ use
$$
                   f_1\circ g=f_0\circ(f_1|V_r).
$$
Here the restriction on the right is elementary into $V_a$, and $f_1$ is elementary into $V_b$. This avoids requiring $V_a$ to express its own satisfaction relation.

$V_b$ computes $P(c,a)$ correctly since all the relevant tables lie below $b$. Reflect through $f_1$ to get $P(c,r)$ in $V_a$. The graph $g$ has bounded rank in $V_a$. Every sufficiently high $d$ from the club intersection above contains its range and $V_d\prec V_a$. Thus the very same $g$ is elementary from $V_r$ to $V_d$ for unboundedly many $d$ extendible in $V_a$. The assertion $\Phi(c,r)\land P(c,r)$ holds in $V_a$. For each bound below $r$ reflect target existence to $V_r$, then transfer unboundedness back to $V_a$. Do the same for the first coordinate at $V_c$, using $V_c\prec V_r\prec V_a$. This proves the lemma.

$E$ includes $\mathcal L(D)$, and $D$ includes $\mathcal L(C_0)$ since $0<a$. The lemma gives the two rightmost arrows. In fact even one pair satisfying $C_1$ suffices for reflection for the old theory.

**Upper comparison for the new target.** By [corrected Theorem 1.7(ii),(v) and Definition 1.6][BL], take the least lower cardinal for unrestricted $\Pi_1$-ESR. We get a weakly parametrically 1-exact $a$ for some $b$, both inaccessible. For every $x\in V_b$ there is a transitive set $K$ and an elementary
$$
 j:K\to H_\tau,\qquad V_a\cup\{a\}\subseteq K,\quad
 j(r)=a,\quad r=\operatorname{crit}(j),\quad j(a)=b,\quad
 x\in\operatorname{ran}(j),\quad \tau>\beth_b .
$$
The rank $V_b$ and its hierarchy and set-satisfaction data are in $H_\tau$. Their preimages give the actual $V_a$ as an element of $K$, by transitivity and agreement on the lower ranks. Therefore $j|V_a:V_a\to V_b$ is elementary and hits $x$. In particular $\operatorname{Cov}(a,b)$ holds.

For transfer of positive coverage assertions, $H_\tau$ has all individual candidates and the recursion tables for the pair $(a,b)$ by hereditary size. Express the recurrence by checking, for each input, existence of a graph with the indicated properties. No set of all subsets of $V_b$ is needed. On reflecting to $K$ at $(r,a)$, every intended input belongs to $K$, and graphs witnessed there are genuine by transitivity and correctness of the ranks and satisfaction tables. For the smaller endpoints all the needed tests below $a$ agree. Equivalently one may induct through the reflected table to get each positive assertion externally. This argument requires no closure of $K$ under arbitrary subsets of $V_a$.

Induct on $\delta\le a$ to get $C_\delta(a,b)$. For $\beta<\delta$ and $x\in V_b$ choose $j$ hitting $(x,\beta)$. Since $\beta<a$ is in its range, $\beta<r$ and $j(\beta)=\beta$. Reflect $C_\beta(a,b)$ through $j$ to obtain $C_\beta(r,a)$. Its restriction supplies the required covering map. This gives $D(a,b)$. For arbitrary $x$ reflect $D(a,b)$ through its $j$ to obtain $D(r,a)$, hence $E(a,b)$. Reflect $E(a,b)$ once more in exactly this way to get $\mathcal L(E)(a,b)$. The rank-model lemma gives $V_a\models T(E)$, proving the remaining arrow.

**Strictness.** Whenever $A\vdash R(B)$ in the display, PA proves $R(A)\Rightarrow R(B)$ by the fixed proof transformation. If PA plus $R(B)$ proved $R(A)$, then $A$ would prove its own consistency. Thus the reverse implication is excluded assuming consistency of $A$. The new proposed bound strictly exceeds the old one under that qualification. These comparisons do not decide whether F itself reaches ESR or hugeness.

## 6. Why the huge ultrafilter stops at the forcing step

**What the direct limits give.** Write $B_a=\mathcal P(M_a)\cap X_*[G_a]$ for $a=\lambda,\mu$. These are the successor ranks computed at their own direct limits. The argument below uses no names from the successor collapse at $a$. Under the same lower master as in [F §5][F], (3) induces an elementary map
$$
                    U^+:B_\lambda\to B_\mu
$$
extending the open-rank lift $U$. The graph is formed in the later extension. Here is the translation.

Represent a top name over $Q_a$ by a ground relation $R\subseteq V_a$ coding pairs $(s,\sigma)$ of conditions and bounded tagged names. Its value is the set of $\sigma^G$ for those pairs with $s\in G$. Every member of $B_a$ occurs. Given a name for such a member, use Separation in $X_*$ to include all pairs for which $s$ forces $\sigma$ to belong to that name. This works by the truth lemma and local bounded-name coverage. Use all relations as codes, ignoring ill-formed entries.

The forcing tests on these codes are first-order in the ground $V_{a+1}$ with $a$ named. The stage recursion is relativized to $V_a$ inside $V_{a+1}$, with bounded names compared at common stages as in [F §5][F]. For a bounded name $\tau$, membership in the value of $R$ is forced at $p$ exactly when densely below $p$ there are conditions extending some $s$ from a pair $(s,\sigma)\in R$ and forcing $\tau=\sigma$. Equality of two top values is forced exactly when every stronger condition and every bounded name give identical forced membership verdicts for the two values. Indeed a forced difference could be witnessed locally by a bounded name. The same test handles equality of a top and a bounded value, using bounded membership on the other side. Membership of one top value in another requires, densely, a bounded name forced equal to the first value and belonging to the second. Negation and conjunction use the ordinary forcing clauses, and existence uses density over all top codes. Each quantifier over a relation is available in $V_{a+1}$. Induction on codes via satisfaction for the two set structures verifies the translation.

Transfer decisions in $G_\lambda$ through (3). Conditions belong to the open rank, so the earlier master already puts their images into $G_\mu$. Equality makes the relation of pairs of evaluations a function. Mixed equality shows that it extends $U$, and both signs transfer. In particular the seed proof works on the predicates in $B_\lambda$. The seed belongs to $M_\mu$ by boundedness, and $[\lambda]^\kappa$ has the same elements at the direct limit and later by regularity and stability of $M_\lambda$. Completeness and normality here concern sequences and functions in the source extension. This gives decisions in the later extension for each old predicate, with no assertion that the deciding family belongs to the earlier one.

**A specific missing subset.** The collapse at coordinate $\lambda$ in [Hu §§15–16][Hu] has a binary column at index $1$, with values in $V_2$. Conditions have size $<\lambda$. Given a condition and a proposed old subset of $\lambda$, choose a fresh input and put the opposite bit there. Density gives a new subset $B\subseteq\lambda$. It codes a new subset of $[\lambda]^\kappa$ via the injection
$$
                   \xi\longmapsto[\kappa\cdot\xi,\kappa\cdot(\xi+1)).
$$
These disjoint intervals have order type $\kappa$ and lie below $\lambda$. Pulling back along the injection would recover the new subset. Thus the old predicates miss some tests even on the order-type-$\kappa$ domain. This does not rule out extending the measure.

There is a second difficulty even for an inner-model approach. Measure the $Q_\lambda$ predicates using $U^+$ and the seed $U\,''\lambda$. If $B_0\subseteq\kappa$ has $U(B_0)$ new over the $Q_\lambda$ extension, then for the old family
$$
           A_i=\{x\in[\lambda]^\kappa:\operatorname{otp}(x\cap i)\in B_0\},
                  \qquad i<\lambda ,
$$
the set of $i$ for which $A_i$ has measure one is $U(B_0)$. Indeed the defining formula of $A_i$ transfers with parameters $U(i),U(B_0)$, and the seed intersected with $U(i)$ has order type $i$. Take $B_0$ given by the canonical $Q_{\kappa+1}$-name for the bits of column $1$ at coordinate $\kappa$. The parameter-free recursion takes this bounded name to the corresponding $Q_{\lambda+1}$-name at $\lambda$. The projected generic still meets the dense sets above, even under the master. Thus even this family of old queries can define a new subset. Merely adjoining the partial measure to a model containing the old family leaves a closure problem.

**What would suffice.** A useful stronger ground input would carry the actual successor forcing $Q_{\lambda+1}$, its restriction maps and the requisite name levels to their counterparts at $\mu+1$, by an elementary extension $t$ of (3) on sufficiently large ranks with graph in $X_*$. The existing iteration goes beyond both of these stages. Below $\mu$ the images of conditions restrict to the images of their $Q_\lambda$ prefixes, so the support and coordinate estimates are unchanged. For $q\in G_{\lambda+1}$ the lower master gives $t(q)\restriction\mu=u(q\restriction\lambda)\in G_\mu$. Common strengthenings in this source filter witness directedness of the image tails. At the extra coordinate $\mu$ there are fewer than $\mu$ possible values because $Q_{\lambda+1}\in V_\mu$ was made small by a later collapse below $\mu$. There is no new direct limit above $\mu$ through $\mu+1$. This gives the extra master estimate of [Hu Lemma 16.1][Hu], with the lower master as prefix.

After the successor collapse at $\lambda$ the dependent choice bound exceeds $\lambda$, so one can collect the $\lambda$ many injections of lower ranks into $\lambda$. Then $|M_\lambda|=\lambda$, and the remaining tail preserves its entire power set. The same argument at $\mu$ stabilizes the target power set. A lift on the indicated names with the usual forcing and equality translations would then allow the seed proof of §3 in the ZFC rank. The missing assertion is that F supplies such a ground map or another way to measure the additional subsets. The whole successor forcing can have rank much greater than $\lambda+\omega$.

## Decision

**Continue on F.** The finite operation and marked interval test remain unchanged. The closest precedents here are [Hu's label interpretation and collapse][Hu], [Bagaria–Lücke on exact structural reflection][BL] and [the earlier coverage argument][F]. See also the [project literature review][Lit] on finite algebras and the one-generator comparison. No priority claim or strict comparison with LT is made. The recursion in §1 gives a genuine increase in the proposed ZFC lower bound. Section 5 also shows why deriving unrestricted ESR solely from that new theory would fail under the indicated consistency assumption. For a further increase I would focus on the first successor collapse in §6.

[F]: F-full-rank.md
[B]: ../exact-structural-reflection/F-bounded-embedding.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[BL]: https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf
[triple]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[Lit]: ../../../literature/f-hugeness/F-hugeness-literature-review.md
