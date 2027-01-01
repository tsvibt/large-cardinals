> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-exact-structural-reflection, commit 2b086f618514, path jobs/2026-12-27-f-exact-structural-reflection/F-almost-huge.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 5 links remapped. Not peer reviewed.

# From full-domain triples to an almost huge cardinal

27 December 2026 · Theoretical supplement for independent review

**Proposed bound.** Write $R(T)$ for uniform arithmetic $\Sigma^0_1$ reflection with the proof conventions of [the earlier draft D][D]. I get

$$
  \mathrm{PA}+F\ \vdash\ R(\mathrm{ZFC}+\exists\text{ an almost huge cardinal}).
  \tag{AH}
$$

There is room for any prescribed finite number of measurables **above the target** in the same ZFC interpretation (§7). The main proof needs just the two seeds of D. This draft is conditional on D §§2–6, the ambient comparison in [L §7A][L], and the local iteration arguments of [Hu §§15–16][Hu] as adapted in D §8.1. The [review of D][review] concerns those earlier steps. The new argument here has not been independently verified.

The new point is to use one extra comparison *before leaving the interpretation*. If a first failure of a suitable choice assertion occurred at the cofinal target height $\theta$, its cofinality would identify the upper cutoff $\lambda$. Reflecting this description to the lower cutoff would identify $\kappa$ from a parameter strictly below $\kappa$, which the same comparison forbids. This supplies enough dependent choice for a forcing whose conditions have bounded length, even though their lengths are unbounded in $\theta$. The resulting compatible family gives a single tower with exact target $\lambda$.

## 1. Finite question and inputs

For each $k$, ask for a finite table with $e*x=x$, $x*e=e$, left distributivity $x*(y*z)=(x*y)*(x*z)$, and total preorder $x\le y$ iff $L_x^3(y)=e$, where $L_x(y)=x*y$. Write $\delta(x)$ for the quotient level and $x(i)$ for the induced action. Mark $k$ levels below $\delta(e)$. For every increasing marked triple $a<b<c$ some row has $\delta(x)=a$, $x(a)=b$, $x(b)=c$. For each increasing marked quadruple $a<b<c<d$ some such row also has $x(i)<d$ at **every** level $i<c$. Witnesses can vary with the quadruple.

In the size-32 classical table in residue notation, delete label 1 and mark valuation levels $0,1,2,4$. In lexicographic order the four triples use rows $17,13,3,2$ and 17 handles the quadruple. See [S §1][S]. The interval clause ensures $x^2(i)<d$ for all $i<b$. That permits two transports of the whole earlier configuration, including unmarked points. The [triple-only control][P] has an elementary construction. Every new object in this supplement belongs to the proof.

Use $W$ for the surrounding Zermelo interpretation of L and $N=N_f$ for the transitive ZF universe of D. In $N$ we have the following sets from D (7).

$$
 A=V_\kappa\prec B=V_\lambda\prec C=V_\theta,\qquad
 j:B\longrightarrow C\text{ elementary},\qquad
 \operatorname{crit}(j)=\kappa,\quad j(\kappa)=\lambda,\quad
 \theta=\sup j''\lambda .
 \tag{1}
$$

Both $\kappa$ and $\lambda$ are strongly inaccessible in the rank sense of D, including regularity. Hence $\operatorname{cf}^N(\theta)=\lambda$. Indeed a shorter cofinal map into $\theta$ would give one into $\lambda$ by taking least bounding indices in $j''\lambda$. The full $j$ belongs to $N$ and **cannot** belong to $C$. Each restriction to a member of $B$ belongs to $C$. We use no elementary inclusion of $C$ in $N$.

We also have, for the fixed formulas used in §2,

$$
 W\models \varphi(\kappa,a)\ \longleftrightarrow\ \varphi(\lambda,a)
       \qquad (a\in A).
 \tag{2}
$$

This is L §7A, display (∗∗) or D (4) with just old arguments. The two heights are defined from the distinguished cell. The combination of (1) and (2) here describes two interpretations with shared objects. No truth predicate for $W$ is being postulated. Every $W$-subset of a member of $N$ is in $N$. In particular (1)'s ranks and the computation of $\operatorname{cf}(\theta)$ agree with $W$ by the supplied hierarchy sequences and the bounds on candidate cofinal maps. We will use (2) **in $W$**, without naming $N$, $j$ or the other cutoff as a parameter. I do not derive (AH) from the bare ZF sentence (1) alone.

### Iteration facts used below

Use D §8.1's parameter-free iteration in $C$. It starts with trivial forcing and uses Hu's collapse by partial functions with column ranks, direct limits at the strongly inaccessible closure heights and inverse limits otherwise. Write $Q_\xi$ for stage $\xi$, $d_\xi$ for its regular closure bound. The following facts specify the imports.

* $B$ and $C$ compute the same stages below $\lambda$, with the same restriction and empty-tail maps. Likewise $A$ below $\kappa$. For $\xi<\lambda$, $j(Q_\xi)=Q_{j(\xi)}$ with the corresponding maps.
* At a successor $\xi$ the ordinal $d_\xi$ is a ground ordinal. In $C$, $Q_\xi$ forces $\mathrm{DC}_{<d_\xi}$ and the tail from $\xi$ to a later stage is $<d_\xi$-closed. We use Hu's concrete ground tails with the quotient order of §16.1. At $\lambda$ we have $d_\lambda=\lambda$ and $Q_\lambda\subset V_\lambda$ by direct support. The analogous direct limit holds at $\kappa$.
* For $G$ generic for $Q_\lambda$, the rank $M=V_\lambda^{C[G]}$ satisfies ZFC. The ordinal $\lambda$ stays regular and each rank below it stabilizes with size $<d_\xi$ at some successor $\xi<\lambda$. The same rank has this bound at arbitrarily late successors. This is D (8), using Hu Lemma 16.2.
* In $C$ the directed-union argument of Hu Lemma 16.1 takes the coordinatewise union with a legal default, using bounded names. We use it only at lengths strictly below $\theta$. The proof of Hu Lemma 15.1 in this setting uses the bounded-name restriction argument in D §8.1 and [the review §4][review].

For any $Q\in C$ and its generic $H$ over $N$, $C[H]=V_\theta^{N[H]}$. For each $\alpha<\theta$ the bounded $Q$-name hierarchy for rank $\alpha$ is constructed in $C$ and agrees with the outer one by power-set correctness. Conversely each name in $C$ has bounded rank. This argument needs no regularity at $\theta$. In particular $M=V_\lambda^{N[G]}$. Ordinals below $\lambda$ cannot become cofinal in $\lambda$ via any map missed by $C[G]$, since such a map has rank below $\theta$.

## 2. Crossing the cofinality obstruction

Use $\mathrm{DC}_\mu(X)$ in the rule form. For nonempty $X$, a rule assigning a nonempty subset of $X$ to each history of length less than $\mu$ in $X$ has a legal sequence of length $\mu$. We will prove in $N$ that for **every** successor $\xi<\lambda$,

$$
 Q_\xi\Vdash \mathrm{DC}_{<d_\xi}(\check V_\theta).
 \tag{3}
$$

Here $\check V_\theta$ means the **ground set**. This matters because $V_\theta$ itself is unavailable as an argument to the choice assertions in $C$.

### A fixed test in the ambient Zermelo universe

Let $y=(Q,d)$ encode a set forcing and an ordinal. Write $D(y,\tau)$ if a condition in $Q$ forces failure of $\mathrm{DC}_\mu(\check V_\tau)$ for some $\mu<d$. For use in $W$ fix the following interpretation. Require a hierarchy through $\tau$ and a certificate for the bounded forcing computation. A missing certificate gives no positive instance.

Here are details ensuring this is an ordinary fixed formula. For $X=V_\tau$, let $Y=\mu\times X$. Histories and solutions are subsets of $Y$. A rule is a subset of $\mathcal P(Y)\times X$ with the required domain condition. In the forcing calculation these power sets are taken in the extension. Start with the check names for individual members of $Y$, $X$, $\mu$ and the indicated domains. For subsets of $Y$ take all names formed from subsets of $\{\check z:z\in Y\}\times Q$, in name-condition order. Form names of pairs with elements of $X$ and repeat the power-set construction for relations. These domains suffice locally below a condition. For a name forced to be a subset of the indicated set, include each candidate member name with all stronger conditions forcing membership. The new name has the same value there, by density. The same argument works at the second power-set step even when distinct names can denote the same object. No simultaneous choice of names is involved.

Include the name constructors, their subname domains, and tables for atomic equality and membership by the usual well-founded forcing recursion. Include the finite Boolean and quantifier clauses for the rule assertion, using density for existence over the displayed name domains. These are set checks. For the check names one may supply the recursion on a transitive domain containing the ground arguments. Require well-founded subname ranks or the rank sequences for the names. The tables are unique on common arguments by least disagreement in the supplied ranks, then induction on the fixed syntax. This specifies $D$ even when $W$ has no global name recursion.

For the parameters from $N$ used here and $\tau\le\theta$, $N$ supplies all these certificates and $W$ computes the same answer. All subsets in the check agree by ambient subset closure. Conversely any purported extra certificate agrees on the indicated objects by uniqueness. For $y\in B$ and $\tau<\theta$ the same argument works between $C$ and $N$. Thus for such $\tau$ and any of our successor stages below $\lambda$ there is **no** failure, by the forcing assertion in $C$. This argument tests new histories as well as ground histories.

### The minimum argument

For $t=\kappa,\lambda$ let $S(t)$ be the successor pairs $(Q_\xi,d_\xi)$ for $\xi<t$, computed by the specified iteration **inside $V_t$**. This definition in $W$ uses only $t$, the hierarchy through $t$ and relativization of fixed formulas. Every element of $S(\kappa)$ is in $A$. Define $b(t)$ partially as the least $\tau$ such that $D(y,\tau)$ for some $y\in S(t)$. When there is any witness, taking the least requires only Separation below a witness.

Suppose (3) fails. Then $b(\lambda)=\theta$ by the previous paragraph. In $W$ the following formula holds at $t=\lambda$.

$$
 b(t)\text{ exists and has cofinality }t .
$$

Apply (2) to that one formula. Thus $b(\kappa)$ exists with cofinality $\kappa$. Choose **one** $y\in S(\kappa)$ witnessing the minimum. Then $b(\kappa)$ is also the least $\tau$ with $D(y,\tau)$, without reference to the cutoff. Apply (2) again, now to

$$
 \text{“the least }\tau\text{ such that }D(y,\tau)
       \text{ exists and has cofinality }t\text{”.}
$$

This gives two distinct least cofinal lengths for the very same ordinal. This contradiction proves (3). At no point do we have to compute $b(\kappa)$ inside $N$, or assume that its value is below a specified height. Only the **witness $y$** has to be old.

### Choice after the prefix

The rest of the proof takes place in ZF in $N$ and its set-forcing extensions. Set $X=V_\theta^N$. Then

$$
 N[G]\models \mathrm{DC}_{<\lambda}(X).
 \tag{4}
$$

For each $\mu<\lambda$ take a successor $\xi<\lambda$ with $\mu<d_\xi$. The quotient from $\xi$ through $\lambda$ over $G_\xi$ is $<d_\xi$-closed also in $N[G_\xi]$. It is a set in $C[G_\xi]$ and all sequences testing this closure have rank below $\theta$. Its concrete conditions are ground objects in $X$. A condition together with an element of $X$ can be coded as an element of $X$ by ordinary pairing, since $\theta$ is limit.

To verify preservation, take a condition forcing that a name is a rule on $X$ for histories of length below $\mu$. Use (3) in the prefix extension on pairs of a condition and a proposed next element. At each proper legal history take as allowed moves all pairs whose condition strengthens the starting condition and every earlier condition, and forces this element allowed after the ground history of earlier entries. Closure and density of a decision of a member of $\check X$ ensure such moves exist. Give malformed histories a default. A legal play of length $\mu$ has a common lower bound forcing the resulting sequence to solve the rule. This works below every starting condition and proves (4). It requires no forcing maximum principle. The empty length is automatic.

## 3. Compatible master conditions

Work over $Q_\lambda$ with generic $G$. For $\kappa<\xi<\lambda$ write $T_\xi$ for the ground tails from $\lambda$ to $j(\xi)$ with order $\le_G$ of Hu §16.1. Thus $u\le_G v$ if for some $s\in G$, $s\cup u\le s\cup v$. We use actual tails, keeping distinct representatives. The restriction and splicing laws follow by strengthening finitely many witnessing prefixes together in $G$. For example, strengthening a restriction and leaving the suffix untouched strengthens the original tail. By Hu §16.2 in $C[G]$, each $T_\xi$ is $<\lambda$-closed, also in $N[G]$ by bounded rank.

We need a particular choice of ground tails $m_\xi$ such that

$$
 m_\eta\mathord{\upharpoonright} j(\xi)=m_\xi\quad(\kappa<\xi<\eta<\lambda),\qquad
 m_\xi\le_G j(q)\mathord{\upharpoonright}[\lambda,j(\xi))\quad(q\in G_\xi).
 \tag{5}
$$

The first equality concerns actual lists of names. The lower-bound assertion is forced over $Q_\lambda$ and refers to the quotient order. The family will be a set in $N$.

For fixed $\xi$, in $C$ form the $Q_\lambda$-name for the family of tails of $j(q)$ for $q\in G_\xi$, using $j|Q_\xi$. Its hypotheses for Hu Lemma 16.1 hold below the top condition.

1. $j(q)|_\lambda=j(q|_\kappa)=q|_\kappa\in G$. Here direct support at $\kappa$ puts the individual prefix in $V_\kappa$. Common strengthenings in $G_\xi$ therefore give directedness in the quotient.
2. At a direct limit $\rho$ with $\lambda<\rho\le j(\xi)$, the function on $Q_\xi$ giving bounds for the supports of $j(q)$ below $\rho$ is in $C$. Since $Q_\xi\in V_\lambda$, its range is bounded in $\rho$ by strong inaccessibility. Thus the entire possible support is legal.
3. In $C[G]$, $Q_\xi$ has size below $\lambda$ by stabilization. The enumeration still bounds every coordinate family in any further prefix extension, where $d_\tau\ge\lambda$ for $\tau\ge\lambda$.

For coherence, use the **construction** in that lemma. On a coordinate $\tau\in[\lambda,j(\xi))$ take the least $\zeta>\kappa$ with $\tau<j(\zeta)$. Use the union of the values of $j(q)(\tau)$ for $q\in G_\zeta$, with empty default if illegal. Use the same bounded name for this expression every time. In detail one can use all candidate member names at the prescribed rank bound paired with all conditions forcing membership in the expression. The collapse conditions are graphs, with the name bounds of Hu §16.1. The index $\zeta$ and the needed restriction of $j$ belong to $C$ for each such calculation. For every particular $\xi$ all choices through $j(\xi)$ use just bounded restrictions of $j$, so the resulting tail is in $C$.

This construction is independent of the endpoint. The projection of $G_\xi$ to $\zeta$ is $G_\zeta$, and $j(q)|_{j(\zeta)}=j(q|_\zeta)$. Conversely a shorter condition extends by empty tail and belongs to the longer generic under that inclusion. Thus these are exactly the same coordinate values as in the lemma for $\xi$, in every relevant prefix generic. The union of possible supports agrees too, by the same restriction and empty-tail maps on all conditions. Use precisely that union, omitting coordinates outside it. Hu's induction on the coordinate comparisons now proves the second part of (5), and the coordinate convention gives the first. Replacement in $N$ supplies the whole family. There is no demand for the sequence of all these tails to belong to $C$.

## 4. One forcing for all the bounded lifts

In $N[G]$ form the set forcing

$$
 \mathbb P=\{(\xi,u):\kappa<\xi<\lambda,\ u\in T_\xi,\ u\le_G m_\xi\}.
$$

A stronger pair has larger or equal index and strengthens the earlier tail on its entire length. Conditions are coded in the ground $X$ of (4). Increasing the index to any $\eta>\xi$ is possible by appending $m_\eta$ above $j(\xi)$. Call this operation padding to $\eta$. It is legal by (5) and the prefix replacement law.

**Closure.** For a decreasing sequence of length $\mu<\lambda$, take a single $\eta<\lambda$ above all its indices by regularity. Pad every entry to $\eta$. The padded entries still decrease. For two original indices $\xi\le\zeta$ the comparison below $j(\xi)$ is the old comparison, on $[j(\xi),j(\zeta))$ it follows from the later tail being below $m_\zeta$, and thereafter the names agree. Take a common strengthening of the two witnessing prefixes in $G$ to obtain the entire comparison. Now use closure of $T_\eta$ in $N[G]$. Its lower bound is still below $m_\eta$ and gives a lower bound in $\mathbb P$. This avoids any assumption about continuity of $j$ at the supremum of the indices.

**Preservation.** By (4) and closure, $\mathbb P$ adds no sequences of ordinals below $\lambda$ of length below $\lambda$. Given a name, apply (4) to a descending sequence of conditions deciding successive entries, taking a lower bound at the end. Each next move can be coded in $X$ and the chosen ordinal is unique at a deciding condition. This preserves regularity of $\lambda$. Induct on ranks below $\lambda$, coding subsets of each old rank by characteristic functions on its old enumeration of length $<\lambda$. Thus in $N[G,K]$, where $K$ is generic for $\mathbb P$ and $N[G,K]$ denotes the two-step extension,

$$
                    V_\lambda=M .
 \tag{6}
$$

**Projections.** At any fixed $\xi$ the conditions of index at least $\xi$ are dense. Their restrictions project to the cone below $m_\xi$ in $T_\xi$. A strengthening there lifts by keeping the later suffix of the old condition. These facts give a $T_\xi$-generic filter over $N[G]$ containing $m_\xi$ by upward closure. More explicitly, for a dense open set of $T_\xi$ first raise the index, meet the set below the restriction, and splice back. The upward closures at different indices restrict to one another, by taking common extensions at a larger index in $K$.

Combining with $G$ gives coherent $Q_{j(\xi)}$-generics $H_{j(\xi)}$ over $N$ by factorization. From (5) and the prefix calculation in §3,

$$
                         j''G_\xi\subseteq H_{j(\xi)}
                        \qquad(\kappa<\xi<\lambda).
 \tag{7}
$$

This is a fact about the entire condition at each indicated stage. Merely checking membership of all shorter restrictions would be insufficient.

## 5. Extracting the tower

Work in $N[G,K]$. Each (7) gives by evaluation of image names an elementary lift

$$
 i_\xi:B[G_\xi]\longrightarrow C[H_{j(\xi)}].
$$

The graph on any one domain set is in the corresponding target by pairing the possible member names with their $j$-images, as in D §8.1. For $\xi<\eta$ the lift $i_\eta$ extends $i_\xi$ on the old values. Indeed translate a $Q_\xi$-name in $B$ by the complete inclusion. Applying $j$ gives exactly the translation of the image name to $Q_{j(\eta)}$, and the target generics agree. This concerns values of names, without assuming that the inclusions of forcing extensions are elementary.

By small forcing at $\lambda$ and stabilization, each member of $M$ is in a sufficiently late $B[G_\xi]$ and stays available. For any specified bounded rank below $\lambda$, take $\xi$ late enough to have the entire rank correct. Each target has the same rank of height $\lambda$ as $M$ by closure in $C[G]$, or by (6) and its inclusion between the prefix and the final extension. On ordinals all lifts have the original values of $j$. In particular $\kappa$ remains uncountable regular in $M$. A short cofinal map there would appear in a sufficiently late domain and lift to a map with identical entries cofinal in $\lambda$ and bounded by $\kappa$.

For $\kappa\le\gamma<\lambda$ put $s_\gamma=j''\gamma$ and use $P_\kappa\gamma=\{x\subseteq\gamma:|x|<\kappa\}$. Define

$$
 U_\gamma=\{Y\subseteq P_\kappa\gamma:s_\gamma\in i_\xi(Y)\}
 \tag{8}
$$

using a sufficiently late common stage, for instance with the rank of height $\gamma+\omega$ stabilized. In the target $s_\gamma$ is available with its enumeration by $\gamma<\lambda$, so belongs to the image of $P_\kappa\gamma$. All subsets being measured are present by (6). Agreement of lifts makes (8) independent of the stage. These are set constructions in the outer ZF extension, including the whole sequence $\vec U$. One may use the least sufficient index for each rank.

* Complementation and intersection of sequences of length below $\kappa$ transfer by the lift. Fineness follows from $j(\alpha)\in s_\gamma$ for $\alpha<\gamma$. For normality, a function selecting an element of $x$ on a measure-one set takes at the seed a value $j(\alpha)$ and hence is constant almost everywhere. The relevant functions and sequences have rank below $\lambda$.
* Projection from $\rho$ to $\gamma\le\rho$ is intersection with $\gamma$, since $s_\rho\cap j(\gamma)=s_\gamma$. Take a single late lift to verify each comparison.
* **Exact target.** For every $f:P_\kappa\gamma\to\kappa$, compute $\delta=i_\xi(f)(s_\gamma)<\lambda$. Take $\rho<\lambda$ above both $\delta$ and $\gamma$ and extend to a common later lift. Its value on this input is unchanged. As $\operatorname{otp}(s_\rho\cap j(\delta))=\delta$, we obtain

$$
 \{x\in P_\kappa\rho:
          f(x\cap\gamma)=\operatorname{otp}(x\cap\delta)\}\in U_\rho .
 \tag{9}
$$

Equation (9) is the point of taking compatible lifts. Separate measures, even coherent ones of inaccessible height, need not have the correct target.

## 6. Choice and verification of almost hugeness

There is a well-order of $M$ in the outer extension. In the step from $\lambda$ to $\lambda+1$ the collapse uses $d_\lambda=\lambda$ and a height strictly above $\lambda$. Its column at $\lambda$ covers the preceding rank $V_\lambda=M$ by a function on a subset of $\lambda$. Use first occurrences. The dense set for each old member asks for that value in some free position of the column. This step is included already at $j(\kappa+1)$. Together with (6) this gives a well-order without any choice of enumerations across the bounded ranks.

Code the membership relation on that enumeration, its domain and the relation recording $Y\in U_\gamma$ by a set of ordinals $z$. For example, use distinct tags and ordinal pairing on the indices, with $\gamma$ itself as first input for the measure relation. All $Y$ and all individual $U_\gamma$ belong to $M$. In $L[z]$ the well-founded extensional relation collapses back to $M$ by uniqueness, so $L[z]$ contains $M$ and recovers $\vec U$. It satisfies ZFC. Since its rank at $\lambda$ is exactly $M$, all the subsets, functions and small sequences used in (8)–(9) agree. Regularity of $\lambda$ descends, and $\lambda$ is strong limit there by the small enumerations of individual ranks in $M$.

Here is the ZFC verification, also specifying a first-order version of the axiom for proof codes. Use a tower of fine normal $\kappa$-complete ultrafilters on all $P_\kappa\gamma$ for $\kappa\le\gamma<\lambda$, with the projection property and (9), where $\kappa$ is uncountable regular and $\lambda$ inaccessible. Compare [Cox and Zeman, Definition 5.3 and Fact 5.4][CZ].

Form the direct limit of the ultrapowers, writing $[f]_\gamma$ for the resulting classes and $i$ for the elementary embedding by constants. Comparisons take place on common larger indices by projection. Countable descending sequences of members would be witnessed at a single bounded stage, using regularity of $\lambda$ and countable completeness there. The limit is set-like since the predecessors of a representative are covered by the sets of predecessors over all later stages. Collapse it to a transitive class. Completeness fixes ordinals below $\kappa$.

In the limit $[\mathrm{id}]_\rho=i''\rho$ by fineness and normality. Hence the class of $x\mapsto\operatorname{otp}(x\cap\delta)$ at $\rho>\delta$ equals $\delta$, and is below $i(\kappa)$. This proves $i(\kappa)\ge\lambda$. Conversely any ordinal below $i(\kappa)$ is represented by a $\kappa$-valued function, after changing it on a null set. By (9) it equals an ordinal $\delta<\lambda$. Thus $i(\kappa)=\lambda$ and the critical point is $\kappa$.

For closure, take a sequence of length $\mu<\lambda$ of limit elements. In ZFC choose representatives, bounding ranks first if necessary, and project them to a single stage $\rho>\mu$ by regularity. Write their functions as $f_a$ for $a<\mu$. At stage $\rho$ use the function sending $x$ to the sequence of $f_a(x)$ for $a\in x\cap\mu$ in increasing index order. Evaluating its image at $i''\rho$ returns the given sequence. Thus the target is closed under all sequences of length $<i(\kappa)$. This is almost hugeness. Conversely an almost huge embedding gives (8) by its own seeds and satisfies (9) by that same evaluation. No assumption of a well-founded ultrapower in the choiceless universe enters the proof.

The proof has recovered a tower. It leaves open whether the full target of the lifted rank maps can be made an actual rank of a ZFC universe. The bounded-length forcing only protects ranks below $\lambda$.

## 7. Strength and proof codes

### Strict comparison with the previous ZFC bound

Let $T_*$ be the strongest Choice conclusion in D §9, namely $T_{\rm corr}$ plus an inaccessible rank satisfying $T_{\rm corr}$. Here $T_{\rm corr}$ consists of ZFC and, for each positive numeral $n$, a proper class of $C^{(n)}$-extendibles, with the image-ordinal convention of [Bagaria][Bag]. Write $T_{\rm AH}$ for ZFC plus the tower assertion of §6.

In $T_{\rm AH}$ one can see directly that $V_\lambda\models T_*$. Write $i:V\to Z$ for the tower embedding. Both $\kappa$ and $\lambda$ are inaccessible and $V_\lambda^Z=V_\lambda$ by closure and the size bounds. In particular the restriction $i|V_\kappa$ is the identity elementary map into $V_\lambda$, and

$$
             V_\kappa\prec V_\lambda\prec V_{i(\lambda)}^Z .
$$

For the second inclusion transfer the first by $i$. This can be stated entirely with set satisfaction. In detail, for the first inclusion transfer truth in $V_\kappa$ with fixed codes and assignments. All satisfaction calculations for sets in the transitive target are absolute. Then transfer the single assertion of agreement.

For $\kappa<\alpha<\lambda$, $i|V_\alpha$ belongs to $Z$ by closure, and to $V_{i(\lambda)}^Z$ by rank. It witnesses an embedding to the rank of height $i(\alpha)$ with image ordinal $\lambda>\alpha$. This image is correct in the larger set structure for every fixed complexity by the second inclusion. Reflect existence of such a witness with the desired correctness down to $V_\lambda$. Thus $\kappa$ passes every correctness test there. Existence above each bound below $\kappa$ transfers down to $V_\kappa$, giving its proper-class scheme, and then up again to $V_\lambda$. Uniformly, construct the tests for each $n$ using the partial-truth formula by recursion on $n$ and set satisfaction in these ranks, as in D §9.2. This gives the extra rank axiom with witness $\kappa$.

Consequently $T_{\rm AH}\vdash R(T_*)$. With the usual PA proof translations $R(T_{\rm AH})$ implies $R(T_*)$. A PA reversal would give $T_{\rm AH}$ its own consistency if $T_{\rm AH}$ is consistent, by the second incompleteness theorem. This comparison concerns the two ZFC reflection bounds. It gives no reversal to F.

### Optional additional measurables

Take the finite nesting variant in D §10.1 with $r$ further recorded pairs and one final envelope. Keep (2) for the first pair. Each later critical point $\chi$ lies strictly above $\theta$, since the earlier ordinal-image sequence of length $\lambda<\chi$ consists of ordinals below $\chi$ and $\chi$ is regular. Work in the common outer ZF interpretation.

The two-step forcing of §§2–4 has a presentation in $V_\chi$. Indeed $Q_\lambda\in V_\chi$, and the second conditions and comparisons are subsets and relations on ground $X$, so bounded names suffice. Equivalently use pairs of a prefix and a decided ground tail, keeping precisely the pairs whose prefix forces eligibility, with the forced comparison below the stronger prefix. This dense presentation has rank below $\chi$. Each later embedding fixes it pointwise and as a set, hence lifts using the same generic. For each $\chi$ the lift measures **all** subsets of $\chi$ in the outer extension by the usual seed $\chi$. The domain height of that embedding is strongly inaccessible above $\chi$, so small forcing and bounded names put all relevant subsets and short sequences in the lifted domain. Let $D_1,\ldots,D_r$ be the resulting normal measures.

Use $L[z,D_1,\ldots,D_r]$ with the measures as unary predicates in the hierarchy. For a finite list of predicates this hierarchy has its definitional well-order and satisfies ZFC. The trace of each $D_a$ on the model's subsets of its cardinal is a set there. In the outer ZF, bound the first appearance stages of those subsets by Replacement on a subclass of the power set, then use a definability step with the predicate. Normality and completeness for the model's own sequences follow from the outer measure. The code $z$ still recovers $M$ and the entire tower, and (6) still prevents any new low-rank sets.

Thus arbitrary fixed finite $r$ are available. With D §10.2's uniform finite nesting this also gives the recursive theory with one axiom for each $r$ asserting a tower and at least $r$ measurables above its target. A proof uses only its largest requested $r$. A finite list of predicates can be implemented by one indexed predicate. This last scheme does not assert existence of an internal infinite sequence.

### Returning to PA

For the main bound the extra interpreted assertion, beyond (1), can be taken to be exactly (3) for the successor stages computed in $B$. This is **one fixed first-order assertion in $N$**. Its verification uses two fixed instances of (2) and the absolute bounded test. It imposes no new record or decision rule. The rest is an ordinary ZF proof with set forcing and a definable inner model of ZFC with the first-order tower axiom.

For proof translation, replace an internal proof in $T_{\rm AH}$ by its relativization to $L[z]$ in the forcing extension. The ZFC scheme proofs for that hierarchy are uniform syntactic transformations, as are the forcing translations. Equivalently one can use a further inaccessible height above the small forcing from an extra pair, and take the rank at that height inside $L[z]$. This gives the set-model check detailed below. Arithmetic is unchanged by forcing and the inner model. Use the same PA verification of interpretation, proof lines and the fixed halting assertion as in D §10.2 and [A, final L3][A].

For the set-model version choose a further critical point $\chi$ above all the ones used, and keep the final envelope. Small forcing preserves its regularity. For a name for a map from $\alpha<\chi$ to $\chi$, possible ordinal values are bounded by applying ground rank inaccessibility to $\alpha$ times the small forcing, using the value if decided and zero otherwise. For each $\beta<\chi$ every subset of $\beta$ in the extension has a name from one fixed ground rank below $\chi$. If there were a sequence of $\chi$ distinct such subsets, a ground function on pairs of a bounded name and a condition could report the unique index when the condition forces equality to that entry of the sequence. Its values would be unbounded, again impossible. This works below a condition forcing the sequence injective. Hence $\chi$ is inaccessible in the ZFC inner model, whose rank of height $\chi$ contains the tower and any requested finite list of measure traces. All checks for these objects are bounded below $\chi$. This method uses only set satisfaction for checking the final theory, including all internal axiom codes. The optional extra pair makes this route independent of a separate scheme-by-scheme appeal to arithmetic absoluteness.

## 8. Checks and boundaries

| Try to break this step | Required check |
|---|---|
| Move the minimum in §2 | Neither $N$ nor the external graph is a parameter of $D$ or $S$. Only the pair selected after reflection has to be old. |
| Compare the forcing tests | A rule can have genuinely new histories. The two power-set steps must range over names for those histories and rules. |
| Take unions in §3 | Compute each union name from its least sufficient index. Existence of some master independently at every length would leave coherence open. |
| Pass a limit in §4 | Pad to a bounded common length before taking a lower bound. Verify comparisons using common witnesses in the prefix filter. |
| Read off the tower | The value computed at one seed is preserved at all later stages. Check (9) for every function in the final ZFC model. |
| Add upper measurables | Keep the further pairs inside the common envelope and use a small presentation of the forcing. Only §7's optional strengthening uses those extra measures. |

The closest methods I found are the embedding algebras of [Dougherty and Jech][DJ], [Hu's][Hu] record and forcing arguments, the project's two-copy interpretation, and the ordinary almost huge tower criterion. A search did not identify a prior calibration of this exact finite question by almost hugeness. Priority is open. The [2-huge upper report][upper] remains a separate input to the comparison with LT. There is no implication to LT or proof of optimality here.

The first strengthening left unresolved here is a ZFC model with an $A_2$ rank embedding, that is, an elementary $V_\lambda\to V_\sigma$ sending its critical point to $\lambda$. See [Hou §6.2][Hou] for the distinction in strength. Coding the union of lifted targets need not suffice, since the final forcing could add subsets above the protected ranks. In particular the argument does not show that the union computes every power set below $\theta$ in the resulting inner model.

**Decision — continue with F.** The finite interval rule is unchanged and the new use of the two cutoffs occurs entirely in the proof. The first independent checks should be §§2–4.

[D]: F-bounded-embedding.md
[review]: F-bounded-embedding-review.md
[CZ]: https://www.math.uci.edu/~mzeman/RESEARCH/StatCatch-130727-rev.pdf#page=18
[DJ]: https://doi.org/10.1006/aima.1997.1655
[Hou]: https://diposit.ub.edu/dspace/bitstream/2445/215069/1/TFM_Hou_Nai_Chung.pdf#page=64
[L]: ../full-domain-triples/drafts/F-two-copies-Mahlo.md
[S]: ../full-domain-triples/drafts/F-all-finite-subtleties.md
[A]: ../full-domain-triples/reports/F-lower-bound-audit.md
[upper]: ../full-domain-triples/reports/F-upper-bound-audit.md
[P]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[Bag]: https://arxiv.org/pdf/1908.09664
