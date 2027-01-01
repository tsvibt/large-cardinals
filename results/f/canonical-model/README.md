> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-goldberg-n, commit 424c6f37cb75, path jobs/2026-12-27-f-goldberg-n/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 7 links remapped. Not peer reviewed.

# F and the canonical model of the Berkeley Inner Model Theory Group

27 December 2026 · Paper argument for review · [Project criteria](../../../method/criteria.md)

## What is proved here, conditional on the imports

The target remains $\mathrm{PA}+F\vdash R(\mathrm{ZFC}+\mathrm{huge})$, with $R$ uniform arithmetic $\Sigma^0_1$ reflection. **I do not have the last implication.** I get the following intermediate result without assuming the HOD Hypothesis.

Let $N$ be the canonical model of [Berkeley Inner Model Theory Group, *A canonical model of set theory*, December 27 version][G] (also [frozen copy][copy]). Define $Z_{\rm can}$ to be ZF with $\mathsf{AD}_{\mathbb R}$, supercompactness of $\omega_1$ in the normal fine measure sense, and the following assertion.

* For arbitrarily large rank-inaccessibles $r$ there are arbitrarily large rank-inaccessibles $a>r$ with a fine normal $r$-complete ultrafilter on $I(r,a)=\{x\subseteq a:\operatorname{otp}(x)=r\}$.

Rank-inaccessible means a limit above $\omega$ admitting no cofinal map from a lower rank. Completeness here is for ordinal sequences. Normality means that each selector on a measure-one family is constant on a measure-one family. These are explicit tests in ZF. No appeal to Łoś for arbitrary choiceless ultrapowers is intended.

The proposed strengthening is

$$
  \mathrm{PA}+F\ \vdash\ R(\mathrm{ZFC}+\text{a proper class of extendibles}
       +\text{“there is a transitive set model of }Z_{\rm can}\text{”}).
  \tag{A}
$$

More specifically, in the final ZFC universe $M$ used for [the higher truth comparison][T], $N^{M_\kappa}$ is such a set model. At the original pair $\kappa<\lambda$ the corresponding maps inside $N$ act on the **entire** successor rank of $N$. They retain ambient higher truth as specified in §4. The [earlier measure result][K] already gave the measure clause in a ZF model. The extra information here is its realization in a particular canonical model of determinacy inside the ZFC construction, with the agreement and transfer properties below. No strict reflection separation from the old results is claimed.

The canonical model has no definable global well-order. To replace the least-missing-predicate argument of [the HOD draft][H], §2 compares two mutually generic copies of the second part of the collapse. Section 3 gives a rank-local version of the approximation argument of [G, Theorems 3.6–3.7][G], so we can track which embeddings are needed. Section 5 proves an obstruction to recovering Choice by concentrating this particular measure on an enumerated family.

**Scope of verification.** This is a new informal argument conditional on the earlier paper proofs, including their finite interpretation, iteration, and uniform proof transformations. It also takes the December 27 manuscript's results in §§2 and 3.1 through Proposition 3.2 as inputs. I have not verified those results from scratch. The local argument below avoids importing Theorems 3.7–3.11. No formal verification or priority claim.

## 1. Inputs and the finite interaction

Take a finite nonempty algebra with $e*x=x$, $x*e=e$ and $x*(y*z)=(x*y)*(x*z)$. Write $L_x(y)=x*y$. Require $x\preceq y$ iff $L_x^3(y)=e$ to be a total preorder. Write $\delta(x)$ for the quotient level and $x(\delta(y))=\delta(x*y)$ for the induced action. F asks for arbitrarily many marked levels below $\delta(e)$. For each marked triple $a<b<c$ some row $x$ must have $\delta(x)=a$, $x(a)=b$ and $x(b)=c$. For each fourth mark $d>c$ require some such row to have $x(i)<d$ at every realized level $i<c$. Deleting 1 in the size-32 classical table gives the example with levels $0,1,2,4$ marked and rows $17,13,3,2$ in lexicographic triple order. The [bare triple construction][bare] shows the cost of deleting the interval requirement. In [the full-rank paper][F] two independent rows and the interval comparison let the construction carry the action across the whole lower rank. The use of two generics below is entirely on the proof side.

Use the following exact imports from [F §§5–6][F], [K §§3–4,6][K], [T §§2–4][T] and [the iteration argument][D].

1. In a ZF envelope there is a set forcing construction over $X_*$ through $\theta'$, with regular direct limits at $\kappa<\lambda<\mu<\lambda'$. Write $G_\xi$ for the projected generic and $M_\xi$ for the rank of height $\xi$ in the final extension. Below the upper master, $M=M_{\theta'}$ satisfies ZFC, $\mu$ is extendible in $M$, and $M_\mu\prec M_{\lambda'}\prec M$. The upper master permits **any** prefix up to $\lambda'$. For every $\xi<\mu$, the forcing up to $\xi$ has data bounded in rank below $\mu$. Every element of $M_\mu$ is evaluated from a bounded-stage name of rank below $\mu$. This last assertion is the single-iteration stabilization at the regular direct limit.
2. The lower master gives $M_\kappa\prec M_\lambda\prec M_\mu$. With both masters, $M$ has a proper class of extendibles, by [F §6][F]. Hence so do these elementary ranks. Write $a=\kappa,b=\lambda$. For $t=a,b$ put $s(t)=\min\{c>t:c\text{ inaccessible},\ M_t\prec M_c\}$. Define $B_t=\mathcal P(M_t)\cap X_*[G_t]$. These are the sets of predicates at the direct limits, before the corresponding successor collapses. In $M$, $|B_t|=t$.
3. For each $x\in B_b$ there is $J:B_a\to B_b$ hitting $x$, elementary on the open ranks, with critical point $r$ sent to $a$, and with
$$
 M_{s(a)}\models\varphi(a,B_a,\vec z)
 \quad\Longleftrightarrow\quad
 M_{s(b)}\models\varphi(b,B_b,J\vec z)
 \qquad(\vec z\text{ from }B_a).
 \tag{1}
$$
Here $J\vec z$ is pointwise on the displayed tuple. Since each $\xi<a$ can be hit, the possible critical points are unbounded in $a$. Indeed if $r\le\xi<a$, no ordinal maps to $\xi$.

We use the actual forcing presentation. This argument does not assume that an arbitrary pair of abstract families satisfying the axioms of $T_*$ comes equipped with that presentation.


## 2. Capture by two mutually generic tails

**Claim.** In the original extension with both masters,

$$
          N^M\cap M_{t+1}\subseteq B_t\qquad(t=a,b).
          \tag{2}
$$

### 2.1. Compare bounded stages

Split the iteration at $t$. Over $X_*[G_t]$ take two independent copies of the remaining forcing, with the upper master in each. Keep any original restriction on copy 0. Write $W_i$ for the final ZFC ranks and $G^i_\xi$ for the respective prefixes. In both single extensions $\mu$ is supercompact and $V_\mu^{W_i}\prec W_i$. Only copy 0 needs the lower master. We need no supercompactness in the double extension.

Let $i=0,1$, $j=1-i$. For $t<\xi<\mu$ use the old concrete tail $R_{t,\xi}$ computed after the shared prefix. This poset, including its order, belongs to $V_\mu^{W_i}$. The generic from copy $j$ gives an ordinary bounded extension
$$
               W_i^\xi=W_i[G^j_\xi/G_t].
$$
The extra generic is generic even over the full single extension. Here are the closure details.

* Use concrete tails as in [Hu §16, pp. 44–45][Hu]. The order between tails is witnessed by a common earlier prefix in the projected generic. Remove the prefix when asserting closure. The raw quotient with redundant prefix coordinates need not be closed. Complete projections and dense factorizations retain their old witnesses.
* After $G_t$ we have the countable dependent choice needed for the forcing data, and the concrete tails are countably closed by [D §§2–3][D] and [Hu §16][Hu]. Thus the full tail adds no countable sequences of elements of old sets in the relevant ranks. Decide entries by dependent choice and take a lower bound. This holds for the product as well by coordinatewise closure. Hence a descending sequence from $R_{t,\xi}$ in $W_i$ already lies in the shared prefix extension and its old lower bound still works.
* Between $\xi$ and $\zeta<\mu$ the elements of the concrete tail are old tail data. In the product any countable sequence of such data already occurs after $G_t$. The order and lower bounds over $G^j_\xi$ thus give countable closure in $W_i^\xi$. All sets and lower bounds for the bounded posets have rank below $\mu$. The intervening forcings are countably distributive and proper there. In particular they preserve stationarity on the countable subsets of each old set. These bounded forcings have size below $\mu$ in the respective ZFC ranks, so $\mu$ stays supercompact by small forcing. There remain arbitrarily high supercompacts.

The following directed unions are equal in the product extension.
$$
 D_i=\bigcup_{t<\xi<\mu}V_\mu^{W_i^\xi},
 \qquad D_0=D_1.
 \tag{3}
$$
For $x\in V_\mu^{W_i^\xi}$ take an $R_{t,\xi}$-name $\sigma\in V_\mu^{W_i}$ with this value. Smallness and inaccessibility give bounded names by recursion using all lower-rank names and taking subsets of their product with the poset. By **single** regular-stage stabilization $\sigma$ itself has a ground name at some stage $\zeta<\mu$ of copy $i$, all data of rank below $\mu$. Thus $\sigma\in V_\mu^{W_j^\zeta}$. The other prefix through $\xi$ is already there. Evaluation gives $x\in D_j$. This proves both inclusions without identifying the union with the entire rank of the product.

### 2.2. Why the union determines the same canonical sets

Here $C_\eta$ denotes the canonical subsets of $\eta$ of [G, Definition 2.1][G]. Functions on countable subsets of supports are compared on a club after projecting from the union of the supports. A $\mu$-canonical function is least, modulo clubs, of its Galvin–Hajnal rank among functions with supports of size less than $\mu$. A subset $S$ of $\eta$ is $\mu$-canonical when the preimage of $S$ under each canonical function contains or misses a club. We give the comparison because [G, Proposition 2.28][G] has a supercompactness hypothesis on the comparison model which has not been checked for the product.

Fix $\eta<\mu$. In each individual ZFC stage use supports in $V_\mu$ and values at most $\eta$. Supports of size less than $\mu$ can be renamed by ordinals below $\mu$. Renaming preserves comparisons by pulling back to countable sets closed under the bijections and inverses. Bounded functions retain their full ranks since every predecessor can be truncated to $\eta$ without changing its class. For the test on $S\subseteq\eta$, every canonical function is either below $\eta$ on a club or outside $\eta$ on a club, by canonicity of the ordinal $\eta$. In the first case truncate it and in the second the test is automatic. Thus this bounded calculation suffices. The functions, countable subsets of their supports and club witnesses belong to the respective $V_\mu$.

For each chain the comparisons between old functions, and the club tests on old preimages, are unchanged by further stages. Stationary sets stay stationary and clubs stay clubs. We check ranks as well.

1. By the proof of [G, Theorems 2.13 and 2.15][G], for every bounded $h$ there is a canonical $f$ of the same rank with $f\le_{\rm GH}h$ and $f\not<_{\rm GH}h$. One can truncate $f$ to $\eta$. Its canonicity and rank persist by [G, Theorem 2.27][G]. The rank of $h$ stays fixed. The canonical representatives are strictly ordered by rank, so a higher rank for $h$ would put the old $f$ strictly below the new least representative for $h$, hence strictly below $h$. A lower rank contradicts $f\le_{\rm GH}h$.
2. Give each function in the union its stable stage rank. This ranks the whole relation since any two functions occur together later. It gives the exact well-founded rank since predecessors from one stage already witness the rank recursion, and each additional predecessor has smaller stable rank. Least representatives persist into the union by comparing with each candidate in a common later stage. Conversely a least representative in the union is least in its own stage.
3. Hence a subset $S$ of $\eta$ in a stage is canonical in the union exactly when canonical there. A failed test persists. For a successful test [G, Theorem 2.24][G] preserves canonicity through each later bounded extension, so every new test is passed. The same theorem says that **no new canonical subsets** occur in any bounded extension.

All comparisons in the union test are recoverable from $D_i$ alone. Club witnesses on bounded supports have rank below $\mu$, and all countable subsets of a support are present from the stage at which it appears. By (3),
$$
                 C_\eta^{W_0}=C_\eta^{W_1}\qquad(\eta<\mu).
                 \tag{4}
$$
The club predicates on countable subsets of these $C_\eta$ agree on every common argument by the same preservation and common-union argument. By [G, Definition 2.2][G], $N$ is the union of $L(C_\eta)[F_\eta]$ for these club predicates. The corresponding constructible levels below $\mu$ agree by induction. In each copy $V_\mu^{W_i}\prec W_i$, so its internal computation gives exactly $N^{W_i}\cap V_\mu^{W_i}$. To identify the $C_\eta$ inside this rank use elementarity and [G, Corollary 2.14][G].

Thus the copies of $N$ agree below $\mu$. Every member of the first computation of rank at most $t$ belongs to both single extensions. Their intersection on subsets of the common open rank $M_t$ is the shared prefix extension. Indeed if two names in separate coordinates are forced equal below a pair of conditions, the first condition decides each membership question on its own. Two opposite answers would require opposite decisions by the same second condition. Separation on $M_t$ in the prefix gives the old set. This argument with a second generic works below any original condition, proving (2).


## 3. A local proof of the approximation property used here

Work in ZFC with a proper class of extendibles. Take a supercompact $\nu$ below an extendible $\delta$. Write $N_\alpha=N\cap V_\alpha$ and say that a set in $N$ is small if it is empty or in $N$ is an image of some $N_\xi$, $\xi<\delta$.

**Approximation lemma.** If $A\subseteq N$ is a set and $A\cap z\in N$ for all small $z\in N$, then $A\in N$.

This is the part of [G, Theorems 3.6–3.7][G] we need. One can take it as an import and proceed to §4. For clarity we give a local variant. In comparing the arguments, note that in the notation of page 17 there is a strict inequality $\lambda<k(\delta)$. Thus $k\,''k(\delta)$ contains $k(\lambda)$ itself. The closure $V_{k(\lambda)}\subseteq P$ does not by the rank bound alone put the huge seed in $P$.

### 3.1. Restricting a rank embedding to canonical sets

Take a large inaccessible $\chi$ and
$$
 k:V_\chi\to V_{\chi'},\qquad
 \operatorname{crit}(k)=\delta,\qquad k(\delta)>\chi,
$$
obtained by restriction of an extendibility embedding defined past $\chi+\omega$, so $\chi'$ is inaccessible. Fix $\eta<\chi$. We detail the localization of [G, Theorem 3.3][G].

For $\xi<k(\eta)$ put
$$
       E_\xi=\{S\in C_\eta:\xi\in k(S)\}.
$$
This is a countably complete $N$-measure on $\eta$. A countable sequence of the tested sets has rank below $\chi$, and $k$ carries intersections to intersections. By [G, Propositions 3.1–3.2][G] each $E_\xi$ belongs to $N$, and there is a fixed injection $p:\beta^N(\eta)\to\gamma$ uniformly definable in $(N,\eta)$ indexing the countably complete measures on $\eta$. Choose $\chi$ large enough that $p,\gamma$ are below $\chi$. The choice of $\eta$ in §3.2 precedes the choice of $\chi$.

We claim that $e(\xi)=p(E_\xi)$ is canonical as a set of ordinals, using a fixed absolute ordinal pairing. Let $i:V\to L$ be the generic ultrapower from the countable stationary tower at $\nu$ with generic $G$. Here $L$ denotes the transitive ultrapower. Because this forcing is small relative to $\chi$, the tower representatives for objects of $V_{i(\chi)}^L$ can be taken with range in $V_\chi$, bounded there by regularity. More explicitly, a representative on the countable subsets of a support in $V_\nu$ can be changed off a measure-one set to take values in a fixed $V_\beta$, $\beta<\chi$. Its collapse value is computed using representatives in the same bounded ranks, since predecessors can be truncated there. Their supports range through $V_\nu$. The entire restricted computation therefore lies in $V_\chi[G]$. In particular $i(\eta)<\chi$.

The lift $k^G$ between the rank extensions fixes $G$ as a parameter. On such a collapsed representative $[f]$ its value is $[k(f)]=[k\circ f]$, since every element of the domain is fixed. This proves $i(k)=k^G$ on the domain of $i(k)$, with the latter equality understood as restriction. This is the only commutation needed.

Use [G, Theorems 2.3 and 2.31][G] to take $H$ generic for the Lévy collapse below $\nu$ with
$$
                N^L=N^{V[G]}=N^{V[H]}.
$$
The two lifts $k^G,k^H$ agree on the overlap. The common extension in the proof of Theorem 2.31 uses the tower and the forcing of short collapse generics, all with names in $V_\delta$ since $\nu<\delta$ and $\delta$ is inaccessible. Lifting through the joint forcing fixes both generics and restricts to each separate lift by evaluation of names.

Consequently for $\zeta<i(k(\eta))$ the value $i(e)(\zeta)$ is the index given by the uniform definition of $p$ in $(N^{V[H]},i(\eta))$ of
$$
 \{S\in C_{i(\eta)}^{V[H]}:\zeta\in k^H(S)\}.
$$
All the inputs $S$ lie in the rank domain of the lift. The ordinals $i(\eta),i(k(\eta))$ and $i(\gamma)$ are independent of $G$ by [G, Theorem 2.3(1)][G]. The right side is a definition using the collapse generic via its extension, ground parameter $k$ and fixed ordinals. It is invariant under automorphisms of the collapse, since the lift is the unique evaluation lift and the definition of $N$ is intrinsic to the extension. By homogeneity each ordinal value is forced independently of $H$. This gives independence of $i(e)$ from $G$, hence $e\in N$ by [G, Theorems 2.3(2) and 2.7][G]. Decode using $p$ to recover $k|C_\eta$.

### 3.2. Keep the decoding in the target rank

For an inaccessible $\theta>\nu$ use the local construction
$$
          N[\theta]=\bigcup_{\zeta<\theta}L_\theta(C_\zeta)[F_\zeta]
$$
with canonicity tested at $\nu$. This construction agrees stage by stage with the global one. Indeed for $C_\zeta$ it suffices to use supports from $V_\nu$ and values at most $\zeta$, by the truncation argument in §2.2. The bounded comparison relation and its rank computation fit in $V_\theta$, as do all club witnesses needed at each stage. In this definition fix the parameter $\nu$ even when a rank has not been shown to compute the full class of supercompacts correctly. Thus $N[\chi]\subseteq N[\chi']\subseteq N$.

Take $\alpha$ large enough for $A\subseteq N_\alpha$. First fix a surjection $\pi:C_\eta\to N_{\alpha+\omega}$ in $N$ by [G, Proposition 2.4][G]. Choose $\chi$ extendible high enough for all the fixed data, including $p$ and $\pi$. Then $N[\chi]=N\cap V_\chi$ by $\Sigma_2$-correctness and the local definition of membership in $N$ from $\nu$ used in [G, Theorem 3.7][G]. Equivalently, membership has a witness in some bounded stage of the displayed construction, with correctness of the supplied rank checked by one universal block. This rank of $N$ satisfies ZF by inaccessibility in the ambient universe. Since $k$ fixes $\nu$, the target construction satisfies the needed ZF instances by elementarity.

The ordinal code $e$ is bounded below $\chi'$ and canonical, hence belongs to $N[\chi']$ by the local calculation of canonical sets there. With $p\in N[\chi]$ this gives $k|C_\eta\in N[\chi']$. Also $k(\pi)\in N[\chi']$ by elementarity. For $x=\pi(S)$ the equation $k(x)=k(\pi)(k(S))$ now recovers the restriction to $N_{\alpha+\omega}$ in $N[\chi']$. It does not require selecting preimages.

In $V_\chi$ the approximation assumption holds relative to $N[\chi]$ because all its smallness witnesses are genuine, and the intersections are bounded in rank. Transfer to $V_{\chi'}$. In $N[\chi']$ the set $k\,''N_\alpha$ is small for the bound $k(\delta)$ by the restriction just constructed. Indeed $N[\chi']_\alpha=N_\alpha$ and $\alpha<k(\delta)$. Hence
$$
             k(A)\cap k\,''N_\alpha=k\,''A\in N[\chi'].
$$
Taking the preimage under that same restriction gives $A\in N$. This proves the approximation lemma.


## 4. Internalizing the maps and deriving measures

In the original $M$, write $N=N^M$. The inclusions $M_a\prec M_b\prec M$ give $N_a\prec N_b\prec N$ by definability. All these elementary inclusions use the set ranks of the construction. For $t=a,b$ write $N^t=N^{M_{s(t)}}$. The two computations $N^t$ and $N$ agree below $t$ by $M_t\prec M_{s(t)}$ and $M_t\prec M$. In fact
$$
              N^t\cap M_{t+1}=N\cap M_{t+1}.
              \tag{5}
$$
Take $\nu<\delta<a$ respectively supercompact and extendible in $M_a$, hence in all test ranks by elementarity. A subset $X$ of $N_t$ in either computation has every restriction $X\cap M_\xi$, $\xi<t$, in the other. Intersections with small sets of the other computation are therefore there as well. Indeed each small set has ambient size below $t$, and the ranks of its members in $M_t$ are bounded below $t$ by regularity. Apply §3 in each direction. The subsets under test all lie in both ambient ranks. This proves (5).

Choose a covering $J$ with $r>\delta$. By (1), (2), (5), and the definition of the canonical model, restriction gives an elementary
$$
       j:N_{a+1}\longrightarrow N_{b+1},
       \qquad \operatorname{crit}(j)=r,\quad j(r)=a,\quad j(a)=b.
       \tag{6}
$$
For example the formula on the left of (1) asks for satisfaction in the rank $a+1$ of its internal canonical model with the supplied tuple. All members of that rank are allowed parameters by (2) and (5). The image parameters belong to the other canonical model by the same transfer. Testing each code by the two set satisfaction relations gives full elementarity. Also, for each fixed formula on these parameters truth transfers between $N^a$ and $N^b$ with the respective endpoints named, by relativizing (1). For any specified target member one may demand coverage and $r>\delta$ simultaneously by hitting a tagged predicate coding that member and $\delta$. The two components are recovered by (1), so the ordinal component forces the lower bound on the critical point.

**The graph belongs to $N$.** It is a set in $M$ by rank. Use the approximation lemma with the same $\delta$. For any small set of possible pairs in $N$, project onto the first coordinates in $N_{a+1}$. If nonempty they are the range of some $f:N_\xi\to N_{a+1}$ in $N$ with $\xi<\delta$. Form
$$
              C=\{\langle u,v\rangle:u\in N_\xi,\ v\in f(u)\}.
$$
It belongs to $N_{a+1}$ because all the pairs lie in $N_a$. The $u$-fiber of $j(C)$ is $j(f(u))$, including for empty fibers, by (6) and fixation of $N_\xi$. From $f,j(C)$ and the given set of pairs, $N$ can form its intersection with the graph of $j$. The approximation lemma now puts that graph in $N$. This avoids acting on $f$ as a single high-rank parameter.

**The measure.** In $N$ use $s=j\,''a$, bounded in $b$ by ambient regularity. Its order type is $a$. With $I=I(r,a)$ put
$$
                U=\{X\subseteq I:s\in j(X)\}.
$$
Every member of $I$ is bounded in $a$. Therefore $I$ and every $N$-subset of it belong to $N_{a+1}$. The order-type test gives $s\in j(I)$. Boolean operations give an ultrafilter, and $j(\xi)\in s$ for every $\xi<a$ gives fineness. Code any sequence of length below $r$ by tagged pairs in $N_a$. Transferring the fibers, with indices fixed, proves completeness. A regressive selector on a large family has graph coded in the same rank. Its image at $s$ is $j(\xi)$ for some $\xi<a$, so the corresponding fiber is large. Finally $r$ is inaccessible even in $M$ by the usual critical point argument on $J|M_a$ and the inaccessibility of its image in $M_b$. All three endpoints remain rank-inaccessible in $N$ by the outer rank bounds.

For each $\beta<a$ the class $N$ sees a target above $\beta$ for this $r$, using $a$. By $N_a\prec N$ the same is true in $N_a$. Vary $r$ unboundedly below $a$. By [G, Corollaries 2.9 and 2.11][G] applied inside $M_a$, $N_a$ also satisfies the determinacy and supercompactness clauses of $Z_{\rm can}$. This proves the promised model assertion.

**Arithmetic bookkeeping.** Use the actual set-model construction for [T, §4][T], with the two-copy calculation as a fixed extra argument in the forcing envelope. The second generic is used to prove what is forced in the first extension. The elementarity and satisfaction assertions in (1) and (6) are about sets. Where a class theorem is applied internally, one uses its fixed instances in the designated rank, including the uniform rank recursions above. For ZF in $N_a$ one can also use ambient regularity of $a$ and the bounded ranks of images of sets under functions defined via set satisfaction. For a supplied proof of a halting assertion use soundness in the resulting model and the same arithmetic absoluteness as [F, §6][F]. This gives (A) subject to the old uniformity argument. The proof of $R(Z_{\rm can})$ then follows by the usual primitive recursive translation through the transitive model assertion.


## 5. What prevents the last implication

### 5.1. A well-orderable concentration is impossible, even after small forcing

Here is a negative result special to the canonical model. Work with (6) and the measure $U$ above. For any forcing $P\in N_a$ and any $X\in U$, no condition can force over $N$ that $X$ becomes well-orderable. This includes the trivial forcing. In fact the same proof rules out a well-ordered family of subsets of $a$ of order type $r$ meeting the cofinality requirement below, even if the family has new members.

By [G, Proposition 3.12][G] (or directly [G, Theorem 2.8][G] and the supremum map) the ambient $\omega$-club filter on $a$ induces a countably complete normal measure $D$ in $N$. For normality, apply pressing down in the ambient ZFC universe to a regressive function in $N$ on an ambient club restricted to countable cofinality. The stationary constant fiber belongs to $N$ and its complement cannot contain any such restricted club. The ultrafilter test gives the conclusion. The countable sequences of ordinals in $M$ belong to $N$ by [G, Proposition 2.4][G]. Thus $S=\{\zeta>r:\zeta<a,\ \operatorname{cf}^N(\zeta)=\omega\}$ is $D$-large.

For each $\zeta\in S$ fix, just for this instance, a countable cofinal subset of $\zeta$. By fineness and countable completeness there exists $x\in X$ with $x\cap\zeta$ cofinal in $\zeta$. If $X$ is well-ordered, take the least such $x_\zeta$ for each $\zeta$. The function $\zeta\mapsto\operatorname{otp}(x_\zeta\cap\zeta)$ is regressive since its values are at most $r$. It therefore has a constant value $\tau$ on a large set. Take a single increasing cofinal $\omega$-sequence in $\tau$. The corresponding entries of the increasing enumerations of $x_\zeta\cap\zeta$ give uniform ladders. By normality each coordinate is constant on a large set, and by countable completeness all are constant simultaneously on a large set. Their supremum would be every $\zeta$ in that set, impossible.

For the forcing assertion work in an outer $M[g]$, where $g$ is $P$-generic. The preexisting individual witnesses still suffice. Here is the precise preservation needed. For any name in $N$ of a regressive function on a ground $D$-large set $A$, and any condition below a condition forcing this, consider for each stronger $q$ the set of $\zeta\in A$ where $q$ decides the value. The sets belong to $N$ and their union is $A$. One is $D$-large since $|P|^M<a$ and the intersection of fewer than $a$ ambient clubs contains a club. On that set the decided values form a regressive function in $N$. Normality gives a further ground large set on which $q$ forces constancy. By density this applies to the putative order-type function in the extension. The fixed $\tau$ has countable cofinality there, so use one ladder in $\tau$ in $N[g]$. Apply the same argument to each coordinate. In $M[g]$ the resulting countably many ground large sets still have unbounded common intersection. Indeed choose ground club witnesses, bound the possible values of their names by at most $|P|^M\cdot\omega$ ground clubs, and intersect those in $M$ before restricting to ground countable cofinality. This gives the same contradiction.

Thus the trace construction in [H, §5.1][H] cannot be used on this $U$ by a small forcing. This does not exclude a different measure in a substantially changed model.

### 5.2. Why a larger forcing leaves a genuine gap

There is a way to extend the parameter transfer in (1) beyond the literal successor rank. Write $P_t=N_{t+1}$ for $t=a,b$. Inside the corresponding higher rank form $L(P_t)$ and take all elements definable over this set structure from the named $P_t$ and finite tuples of its members. This collection is elementary there. For an existential witness, minimize the constructible stage and then the formula and ordinal data in the canonical well-order of the ordinal codes of definitions, allowing extra parameters from the transitive generator to vary. The minimal code is definable from the initial parameters. Some finite tuple of generators realizes it, so an actual witness belongs to the collection. No choice of a tuple uniformly in the parameters is needed. By (1) the two hulls are related by the map on definitions induced by $j$. Equality and both signs transfer by satisfaction. This observation gives more names one could try to move.

But suppose one now forces an enumeration $e:a\to P_a$ onto this generator to restore Choice. If the target computation has a ground subset $Y\subseteq P_a$ omitted by the source, then it can form
$$
                \{\xi<a:e(\xi)\in Y\}.
$$
With $e$ this subset recovers $Y$. Thus agreement after forcing on all subsets of $a$ would require that the source extension contain every such $Y$. Generator membership alone does not prove this. In particular one cannot infer a full ultrafilter in a ZFC model from the external lift on names in that hull. The independent calculation in [K, §6][K] gives a concrete family whose lifted decisions reveal a missing subset for the original direct limits.

A precise remaining question is whether one can lift through an iteration in $N$ that stabilizes the entire power set of $a$ **before** requiring names indexed by $P_a$. One sufficient arrangement would be a direct-limit extension with enough dependent choice and tail distributivity that no subsets of its well-ordered open rank of size $a$ are added later, together with the compatible master at both endpoints. In that case the bounded-name translation of [K, §6][K] applies to all tests in the final ZFC model, and the seed argument there gives hugeness. I have no derivation of this arrangement from the canonical model properties.

## 6. Research decision

**Continue** with F unchanged. The two-copy calculation and the local approximation argument address the two steps formerly handled by the HOD well-order and weak extender model theorem. The positive comparison is still with a choiceless measure theory. No conclusion about strictness below the Laver benchmark follows here. For proof review prioritize the absolute tail presentation and rank bounds in §2, the common lift and small-rank computations in §3, and the older uniform proof interpretation. For a new lower-bound attempt focus on the names at the successor collapse. Trying to produce a well-orderable concentration in $N$ itself runs into §5.1.

[G]: https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf
[copy]: https://github.com/catskillsresearch/im_od_lc/blob/4c9e73babe0e1812457f12d014f8bbd1a20d2442/sources/berkeley2026_canonical_model.pdf
[H]: ../hod-and-hugeness/README.md
[T]: ../columns-and-reflection/F-truth-above-the-image.md
[K]: ../columns-and-reflection/F-coverage-and-endpoint.md
[F]: ../columns-and-reflection/F-full-rank.md
[D]: ../exact-structural-reflection/F-super-A2.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[bare]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
