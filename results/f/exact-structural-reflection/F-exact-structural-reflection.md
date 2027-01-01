> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-exact-structural-reflection, commit 2b086f618514, path jobs/2026-12-27-f-exact-structural-reflection/F-exact-structural-reflection.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# F and exact structural reflection at a fixed pair

27 December 2026 · Theoretical lower-bound supplement

**Proposed result.** Write $R(T)$ for uniform arithmetic $\Sigma^0_1$ reflection over $T$, and $T_\dagger$ for the previous lower theory in [D §§7–10][D]. For each fixed positive integer $m$ the new lower theory $T_m$ satisfies
$$
 \begin{aligned}
  {\rm PA}+F &\vdash R(T_m) &&(m\ge 1),\\
  T_{m+1} &\vdash R(T_m) &&(m\ge 1),\\
  T_m &\vdash R(T_\dagger) &&(m\ge 2).
 \end{aligned}                                                     \tag{1}
$$
This gives a strictly increasing sequence of reflection bounds, strictly above the previous bound starting at $m=2$, under the relevant consistency assumptions. Section 6 gives a simpler sequence of single-embedding hypotheses $E_m$ interleaved with the $T_m$. Section 7 puts even their union below the unrestricted $\Pi_1$-ESR benchmark in reflection strength. That comparison concerns the lower theories. The strength of F itself relative to unrestricted ESR or huge remains open here.

**What improves.** There is now one fixed pair of inaccessible cardinals $\kappa<\lambda$ for exact structural reflection on a specified collection of targets. The class can be defined by any first-order formula with parameters in $V_\kappa$. A rank-$\lambda$ target must have its complete elementary diagram definable over $V_\lambda$ at complexity $\Sigma_m$, allowing the parameter $\kappa$, one arbitrary subset of $V_\kappa$ and small parameters. The conclusion gives a structure in the same class of rank exactly $\kappa$ and an elementary embedding into the target. In fact there is a single normal measure controlling simultaneous choices. See §§1–2 for the stronger formulation.

The restriction is on the **individual target**, beyond the usual restriction on the class. In particular this does not prove unrestricted $\Pi_1(V_\kappa)$-ESR. The step toward it is a reflection test on functions obtained by evaluation at one ordinal. Section 8 gives the remaining test precisely.

**Status.** This is a paper argument. It imports the earlier interpretation, forcing and PA proof translation explicitly indicated below. The accompanying adversarial review covers the hierarchy and the comparison in §7. The referee also checked the separate obstruction in §8.1. No claim of formal verification or priority is intended.

## 1. Precise statement

Use the conventions of [Bagaria–Lücke, corrected version, Definition 1.1][BL]. Structures are in a countable first-order language with a fixed ordinary code, and their rank is the rank of their domain. We can use languages coded on $\omega$ and finitary relation, function and constant symbols. In particular their syntax is fixed by all embeddings used below.

For a structure $B$ of domain rank $\delta$, with $\delta$ inaccessible, take its code to consist of the domain and the interpretations of the symbols, with ordinary finite tuple coding. Its **diagram** in this note is a tagged subset of $V_\delta$ giving domain membership and all true formula-code and finite assignment pairs. Include atomic interpretations explicitly, or recover them by testing atomic formulas. Equality of diagrams determines the actual structure. This definition allows the domain to be a proper subset of $V_\delta$. It includes truth of formulas of unbounded finite complexity.

The theory $T_m$ is ZFC with constants $\kappa,\lambda,U$ satisfying the following.

1. $\kappa<\lambda$ are inaccessible and $U$ is a normal nonprincipal measure on $\kappa$.
2. For every $A\subseteq V_\kappa$, the following set of $p<\kappa$ belongs to $U$. Its members are inaccessible and admit, for unboundedly many $s<\lambda$, cofinal elementary embeddings
$$
 i:V_\kappa\longrightarrow V_s,\quad {\rm crit}(i)=p,\quad i(p)=\kappa,\quad
 i(A\cap V_p)=A,\qquad V_s\prec_{\Sigma_m}V_\lambda.             \tag{2}
$$
Cofinal means $\sup i\,''\kappa=s$. Require also $V_p\prec V_\kappa\prec V_s$.
3. Use the following recursive scheme for each class formula $\varphi(B,w)$ in the pure language of set theory. Fix $A\subseteq V_\kappa$, a language, a $\Sigma_m$ diagram definition $\psi$, and $z,w\in V_\kappa$, allowing tuples. Suppose $B$ is a structure of rank $\lambda$ satisfying $\varphi(B,w)$ and its diagram is
$$
              \{x\in V_\lambda: V_\lambda\models\psi(x,\kappa,A,z)\}.
$$
For $U$-almost all $p<\kappa$ with $z,w$ and the language in $V_p$, the set
$$
              \{x\in V_\kappa: V_\kappa\models\psi(x,p,A\cap V_p,z)\}
                                                               \tag{3}
$$
is the diagram of a structure $B_p$ of rank $\kappa$ satisfying $\varphi(B_p,w)$. Also (2) holds for $p$, and each such $i$ restricts to an elementary embedding $B_p\to B$.

For coded uniformity one may quantify over the diagram definitions by set satisfaction. The outer class formulas are a scheme, so there is no truth predicate for the universe. Clause 3 can equally be used for a single type and a single fixed formula. Every individual $T_m$ is recursively axiomatized. The proof below is for each **fixed** $m$. I do not claim that the single PA implication for the union over all $m$ follows by putting the individual proofs side by side.

Clause 3 is stated using actual presentations. For isomorphism-closed classes a target of rank $\lambda$ also qualifies for the ordinary ESR conclusion if it has an isomorphic presentation of rank $\lambda$ of the prescribed kind. Compose the resulting embedding with that isomorphism.

**Why the extra ordinal matters.** A literal trace rule on every predicate at a fixed pair is impossible. At a proposed $p<r$ use $P=\{p\}\subset V_r$. Its trace on $V_p$ is empty and no function induced by an elementary embedding can send the empty set to $P$. Formula (3) instead substitutes a moving ordinal for the named ordinal. For example, a distinguished singleton $\{\kappa\}$ at the target can come from $\{p\}$ at the source. The structure's source rank remains $\kappa$.

## 2. The set-theoretic reflection calculation

Work first in a larger surrounding structure where the following are sets. We will take the universe of $T_m$ to be $M_\theta$, and write $M_b$ for its ranks. Suppose
$$
 M_\kappa\prec M_\lambda\prec M_\theta,\qquad
 J:M_\lambda\longrightarrow M_\theta,\quad
 {\rm crit}(J)=\kappa,\quad J(\kappa)=\lambda,                   \tag{4}
$$
with both lower heights inaccessible and $M_\theta\models{\rm ZFC}$. Assume the following strengthening of the previous approximation conclusion.

For every $a<\lambda,\ b<\theta$, there is $b<s<\theta$ and a cofinal elementary $K:M_\lambda\to M_s$ with critical point $\kappa$, $K(\kappa)=\lambda$, $K\upharpoonright M_a=J\upharpoonright M_a$, both lower elementary inclusions and
$$
                             M_s\prec_{\Sigma_m}M_\theta .         \tag{5}
$$
The proof of (5) is the main new work in §§3–5.

Derive $U=\{Z\subseteq\kappa:\kappa\in J(Z)\}$. This is a set in $M_\lambda$ by rank and is a normal measure in $M_\theta$, since all individual measure tests are already in $M_\lambda$. The graph of $J$ need not be a member of $M_\theta$.

For $A\subseteq M_\kappa$ let $S_A$ be the set defined by (2) in $M_\lambda$, with the target correctness tested relative to $M_\lambda$. This is one fixed first-order definition, using partial truth at complexity $m$. The definition agrees with the external set-satisfaction version because the rank structures are full. In $M_\theta$ we have $J(A)\cap M_\kappa=A$. In (5) choose $a$ so large that $A\in M_a$. Then
$$
                     K(J(A)\cap M_\kappa)=K(A)=J(A).
$$
This is precisely the test for $\kappa\in J(S_A)$, including cofinal availability of the height and correctness. Thus $S_A\in U$.

To verify clause 3, compute in $M_\lambda$ the function $f$ on $\kappa$ decoding (3) into a rank-$\kappa$ structure when the diagram is valid, with a fixed invalidity flag otherwise. Formally one can return a tagged pair recording validity and the structure. Validity includes agreement with the full satisfaction table, and all the data have rank below $\lambda$. Applying $J$ and evaluating at $\kappa$ returns the valid target $B$, since $J(A)\cap M_\kappa=A$ and all the small parameters are fixed.

Form in $M_\lambda$ the set of $p$ giving valid decodings satisfying the given class formula there. Its image contains $\kappa$ because $M_\theta\models\varphi(B,w)$. Intersect with $S_A$ and a final segment for the small parameters. On this measure-one set $M_\lambda\models\varphi(B_p,w)$, which transfers to $M_\theta$ by $M_\lambda\prec M_\theta$. This is why even classes of arbitrary first-order complexity work in the chosen universe.

Take any $i$ from (2). It carries the parameters $p,A\cap M_p,z$ to $\kappa,A,z$. For each code and every assignment from $B_p$, first transfer (3) by $i$, then use $M_s\prec_{\Sigma_m}M_\lambda$ on the **one diagram definition**. Membership of the assignment in the diagram agrees in both directions. The map on finite tuples is pointwise and formula codes are fixed. The domain tag gives a map into $B$, and all the truth tags prove elementarity. The argument never evaluates $i(B_p)$ as a set, since $B_p$ need not belong to $M_\kappa$.

**Simultaneity.** Fix $A$, the language, and a fixed finite list of outer class formulas. For $U$-almost all $p$ the same $i$ works for every admissible diagram code and all the corresponding parameters $z,w\in M_p$ at once. For example define the set of $p$ demanding all positive class transfers from the upper decodings by diagonal intersection over the small parameters. More explicitly in the surrounding universe take the family of measure-one sets from the preceding proof, indexed by the tuples of codes and $z,w\in M_\kappa$, using all of $\kappa$ for inapplicable instances. It belongs to $M_\lambda$ by rank. Apply $J$ and use that each tuple in $M_\kappa$ is fixed to see that the diagonal intersection with tuple rank below $p$ belongs to $U$. The class scheme itself can be checked on every internal code by set satisfaction in the surrounding argument.

**A useful general form.** Replace $A\cap M_p$ in the decoder by $g(p)$ for $g:\kappa\to M_\kappa$ and the target parameter by $A^*=J(g)(\kappa)$. Then $A^*\in M_\lambda$, and in the analog of $S_A$ demand $i(g(p))=A^*$. The image test is $K(J(g)(\kappa))=J(A^*)$, which follows from agreement on $A^*$. The same proof works for this wider family of parameters. This formulation refers to the ambient embedding. The formulation in §1 is independent of any such named external object.

## 3. Correct internal copies before forcing

The rest of the proof of the first line of (1) uses the unchanged finite principle. For each $k$ it asks for a finite table with
$$
 e*x=x,\quad x*e=e,\quad x*(y*z)=(x*y)*(x*z),
$$
and total preorder $x\le y$ iff $L_x^3(y)=e$, where $L_x(y)=x*y$. Let $\delta(x)$ be the quotient level and $x(i)$ its induced operation on levels. Mark $k$ distinct levels below $\delta(e)$. Every marked $a<b<c$ must have a row with $\delta(x)=a,\ x(a)=b,\ x(b)=c$. For each marked $a<b<c<d$ such a row must be available with $x(i)<d$ for every level $i<c$. This includes unmarked levels.

For example delete 1 from the classical size-32 residue table. With valuation marks $0,1,2,4$ the lexicographic triple witnesses are $17,13,3,2$, and 17 handles the interval. The [triple-only control][P] has a direct elementary construction. The interval buys $x^2(i)<d$ for every $i<b$, so a whole earlier configuration can be transported twice. This is the input to the comparison lemmas. The new diagram requirement only describes a consequence of F.

Follow [D §§1–5, 8 and 10.3][D], writing $A_0=V_\kappa,\ B_0=V_\lambda,\ C=V_\theta$ in the ZF interpretation $N$. The ground map $j:B_0\to C$ has the shape of (4), with the elementary inclusions and $\sup j\,''\lambda=\theta$. The enclosing Zermelo interpretation $W$ has the same subsets of each set of $N$. For old parameters $z\in A_0$ we have the two comparisons of D (2), between $\kappa,\lambda$ and between $x,j(x)$ for $x\in B_0$, on fixed ambient formulas. No graph or cutoff is fixed as a new parameter. Use the second pair as in D §10.3 to have a large inaccessible above $\theta$.

We need the following consequence of D §2. Given a class $Y$ defined in $C$ by a fixed formula with old parameters, and a fixed ambient test $D_0(y,t)$ with old parameters, suppose there is no success with $y\in Y^C,\ t<\theta$. Then there is an initial interval of ambient ordinals containing $\theta$ on which there are no successes on $Y^C$. The interval is definable in $W$ from old parameters. Indeed any global first success is attained at an old member, by transferring dominance on the bounded sections $Y^{B_0}\cap V_\xi$. It cannot occur at $\theta$, since the first success for that fixed old argument would then have cofinality $\lambda$, and the other comparison would also give it cofinality $\kappa$.

### 3.1. Representing one fixed formula of the ground target

For each fixed formula $\chi$, there is a $W$-formula $\chi^*$ with finitely many old parameters which represents its truth on **all** tuples in $C$. This is separate for each formula.

Proceed by structural induction. Atomic and Boolean operations are immediate. At an existential step $\chi(y)=\exists x\,\psi(x,y)$ take
$$
    Y^C=\{y\in C:C\models\neg\chi(y)\},\qquad
    D_0(y,t)\ \equiv\ \exists x\in V_t\ \psi^*(x,y)
$$
requiring an actual hierarchy through $t$ in the ambient test. There is no success before $\theta$ on $Y^C$ by induction. Take the old-parameter interval $I$ above. Then
$$
                         \chi^*(y)\ \equiv\ \exists t\in I\ D_0(y,t)
$$
works. A true witness appears below $\theta$, while a false tuple has no witness anywhere in $I$, even beyond $\theta$. No $W$-truth predicate, or parameter naming $C$, was used.

### 3.2. Requesting a finite list of agreement tests

Fix any finite list $\Gamma$ of ground formulas. In D §5, add to each request for an internal copy at height $s$ the demand
$$
                       V_s\prec_\Gamma C                         \tag{6}
$$
meaning agreement with all parameters in the smaller rank. In defining the class $Y^C$ of requests lacking such a copy, use ordinary first-order agreement for the listed formulas relative to the evaluating universe. The ambient success test adds agreement between $V_s$ and the representatives $\chi^*$ on all tuples in $V_s$. The definitions have different roles.

At $s=\theta$ the new demand holds by §3.1. For $s<\theta$ it is exactly agreement with $C$. The remaining parts of the test are those in D §5, including the common interval excluding successor failures of dependent choice for the iteration of $V_s$. They guarantee agreement of the actual earlier stages, even when $s$ is singular. Thus there are no earlier successes for a request in $Y^C$. The minimum argument gives the required internal copies for every bounded restriction and every lower bound on their height.

Concretely, for all $\delta<\lambda,\ b<\theta$, some $b<s<\theta$ admits a compatible ground map $k:V_\lambda\to V_s$ of critical point $\kappa$, $k(\kappa)=\lambda,\ \sup k\,''\lambda=s$, agreeing with $j$ on $V_\delta$, with the two elementary inclusions and (6). The extra components of the request are varying tuple entries. The fixed parameters in each ambient formula remain old.

## 4. Transferring correctness through singular inverse limits

Use [D §§3–4][D] with $g(t)$ the least sufficiently high strongly inaccessible as in D §10.3. In $X=V_{g(\theta)}^N$ use the original parameter-free [Hu §§15–16][Hu] iteration $Q_\xi$ through $\theta$. The successor dependent choice bounds, support, closure, agreement of least choices and factorization are exactly those of D. At $h=\theta$ and at each of the compatible heights $h=s$ from §3.2, $Q_h$ is an **inverse limit**. The earlier translation in [B §9][B] for regular direct limits cannot simply be assumed here.

Call a condition bounded if it comes by padding from a stage $\xi<h$. Call a name bounded if it is from some such stage and belongs to $V_h$ in the ground, keeping the stage as part of the description. The definitions of these objects and common-stage translation are uniform inside the ground $V_h$.

### 4.1. Two facts needed for the translation

**Projection of a decision.** By the weak homogeneity of D §8.1, if a full condition $q$ forces a sentence on ground parameters and names from $Q_\beta$, then its prefix $q\upharpoonright\beta$ already forces it in $Q_h$. Here the sentence concerns the extension, without referring to the moved part of the generic. Otherwise an opposing condition with compatible prefix could be made compatible with an image of $q$ under an automorphism fixing the prefix. This also applies to sentences relativized to the rank of height $h$.

**Coverage by bounded names.** In every $Q_h$ extension each member of the rank of height $h$ has a bounded name value. Some condition forces this by the master through $h$ and cofinal stabilization of D §4.1. Indeed cofinally many ranks below $h$ have their final contents at earlier stages, where bounded name hierarchies compute the full rank. Conversely every bounded name has value of rank below $h$.

For passing to the top there is a subtlety. Evaluating a name mentions the generic. The automorphisms in D §8.1 commute with *every* prefix restriction. They give corresponding generics with the same extension at every earlier stage, and the prefix maps on $Q_\xi$ and their inverses have graphs in $V_h$ by bounded rank. Translating a name in $V_h$ of that stage yields another such name and the same corresponding value, by the recursive translation in that rank. Thus the set of bounded-name values is invariant, as is the rank of height $h$. This justifies the homogeneity argument for coverage itself.

### 4.2. Formula translation

For each fixed formula $\varphi$, use the first-order forcing translation $F_\varphi$ of B §9 inside the ground $V_h$, with a bounded condition and a tuple of bounded names. Use the following clauses.

* For atomic formulas use forcing at a common bounded stage. Name translation, atomic truth and order agree by complete factorization. Use conjunction componentwise.
* For negation require that no stronger bounded condition passes the translation of the subformula. If any full stronger condition forced the subformula, project it above the original support and all parameter stages. Its projection still forces the subformula by §4.1.
* For the existential clause require density below the condition, among bounded conditions, of extensions passing the subformula with some bounded name. If the existential is forced, below any bounded extension obtain a further condition forcing an instance with a bounded name by coverage and the forcing theorem. One may decide which name locally. Project above its stage, the other parameter stages and the prescribed bounded extension. Conversely a full condition forcing failure of the existential projects to a bounded one forcing the same failure, contradicting the bounded density clause.

Induction proves agreement with actual $Q_h$ forcing for truth in the rank of height $h$. Bounded conditions need not be dense in the inverse limit. The projections are used on **decisions** and the argument would fail for arbitrary requirements on the full generic.

### 4.3. Application

Take universal partial truth for $\Sigma_m$ and its negation. Include both forcing translations with all condition and name parameters in $\Gamma$, along with the fixed stage definitions. The computation of the iteration already agrees by compatibility. In a $Q_\theta$ generic extension, the rank of height $s$ is the same as at $Q_s$. Indeed the master proof gives size below $s$ for every lower rank, a property invariant under the same symmetries and hence forced from the top at $s$. The tail beyond $s$ adds no sequences shorter than its closure bound, which exceeds $s$. Apply rank induction coding subsets by short sequences.

For parameters in that smaller rank take bounded names from before $s$. Its projected generic contains a bounded decision of either sign by §4.1. Agreement (6) on the corresponding translation transfers the decision to $Q_\theta$. Therefore in the extension
$$
                              M_s\prec_{\Sigma_m}M_\theta .
$$
This is a comparison of the two actual rank structures. It does not require a forcing predicate for unbounded classes.

## 5. Lifting the correct copies and interpreting the proof

Work below the master for the original $j$ at $\theta$. By D §4.1 we have (4) with $M_\theta$ a set model of ZFC. To obtain (5), fix $a<\lambda,b<\theta$. Take a late successor $\xi<\lambda$ at which the rank through $a+\omega$ has stabilized with the strict size bound of D §4.1. Put $\beta=j(\xi)>\lambda$. Choose $\delta<\lambda$ bounding the stage, the restriction maps, and the whole hierarchy of bounded names for that rank. Use §3.2 to get a compatible $k$ above $\max(b,\beta)$ agreeing on $V_\delta$ and with the ground correctness required by §4.3.

In the actual prefix generic at $\beta$, $k\,''G_\xi\subseteq G_\beta$. The restriction of the lift to $M_a$ is already represented by a prefix name, since the two maps agree on the relevant names. Choose a prefix condition forcing the inclusion and size bounds. As in D §8.2, for $q\in G_\lambda$,
$$
                   k(q)\upharpoonright\beta=k(q\upharpoonright\xi)\in G_\beta .
$$
The tails of these images are directed. The support bounds at direct limits and the small number of possible values at each coordinate follow as in D §4, since the images of bounded stages are cofinal in $s$. The master lemma [Hu Lemma 16.1][Hu] now supplies a tail that can be attached to exactly this prefix, forcing a lift agreeing on $M_a$. Pad to $\theta$ and use prefix homogeneity to conclude that the **existence** of the desired lift with this restriction was forced by the prefix itself. The actual generic need not contain this second master. Correctness of $M_s$ was established independently in §4.3. This proves (5).

Use §2 in $X[G_\theta]$ with $M_\theta$ as the rank witnessing the new theory. In particular $\kappa,\lambda,U$ of §1 are members of this rank. Verification of the outer class scheme is induction on codes for set satisfaction in the two set structures $M_\lambda,M_\theta$, using (4). The fixed syntax of partial truth for diagrams of complexity $m$ does not bound the complexity of the class formula. The earlier finite interpretation requires only a fixed list of additional comparisons for this $m$, and the other requirements on entering $N$ are fixed first-order statements. Apply the proof-line induction and arithmetic absoluteness of [B §10.2][B] and D §7. This gives ${\rm PA}+F\vdash R(T_m)$ for each fixed $m\ge1$.

There is no need for the further forcing above the graph from D §4.2 here. The proof imports the finite-to-ZF interpretation, the original iteration arguments and their PA justification. It does not require a uniform ambient truth predicate for all $m$.

## 6. A strict hierarchy and comparison with huge

One simple large cardinal hypothesis suffices to state the calibration. Write $E_m$ for ZFC with inaccessibles $p<\kappa<\lambda$, an ordinal $\kappa<s<\lambda$, and a cofinal elementary embedding
$$
 i:V_\kappa\to V_s,\quad {\rm crit}(i)=p,\quad i(p)=\kappa,\quad
 V_p\prec V_\kappa\prec V_s,\qquad V_s\prec_{\Sigma_m}V_\lambda .        \tag{7}
$$
Here the constants in this display can be existentially quantified. In particular, **correctness is required of the entire target height $s$**. The critical image is $\kappa$. Confusing these two correctness requirements would change the strength question.

Taking $A=\varnothing$ in (2) gives $T_m\vdash E_m$. We will see that the following comparisons already follow from just one embedding.
$$
 E_{m+1}\vdash R(T_m)\quad(m\ge1),\qquad
 E_2\vdash R(T_\dagger).                                         \tag{8}
$$

### 6.1. The adjacent levels

Assume $E_{m+1}$ and use (7) at degree $m+1$. For $a<\kappa,\ b<s$, consider the following request with parameters $p,\kappa,b,i\upharpoonright V_a$. There is a height $t>b$ and a cofinal elementary $l:V_\kappa\to V_t$ of critical point $p$, $l(p)=\kappa$, with the lower elementary inclusions, extending the supplied restriction, and $V_t\prec_{\Sigma_m}V$ relative to the evaluating universe.

This is a $\Sigma_{m+1}$ request. Indeed $t\in C^{(m)}$ is $\Pi_m$, as in [Bagaria, p. 2][Bag]. Supply the ranks and graph existentially. Correctness of the rank hierarchy requires at most a universal unbounded quantifier for the power-set test. Supply the assignment sets and satisfaction tables as well, checking the finite products by their recursion in both directions. The remaining elementary embedding, cofinality and satisfaction checks are bounded on these data. This also explains why the single step in degree suffices even for $m=1$.

All parameters belong to $V_s$, including the graph restriction by its bounded image rank. The request is true in $V_\lambda$, witnessed by $i$ itself. Reflect into $V_s$. We get (5) at degree $m$ for (4) with the three ranks $V_p,V_\kappa,V_s$ and the external map $i$. The target satisfies ZFC by elementarity. Section 2 gives
$$
                          V_s\models T_m
$$
with constants $p,\kappa$ and the normal measure derived from $i$. Verification is uniform on codes because all ranks in this argument are sets. This gives the first assertion of (8). Thus each of the sequences $R(T_m)$ and $R(E_m)$ strictly increases over PA, under consistency of the respective stronger theories. The intermediate comparisons $T_m\vdash E_m$ are inclusions of strength by proof translation. I do not claim strictness of those particular inclusions.

### 6.2. Comparison with the previous bound

For reference the approximation part of $T_\dagger$ uses cofinal maps as in (7), without its last correctness requirement. A child of such a map has the same critical point, domain and critical image, with smaller target height, and the same elementary inclusions. A map of height $h$ passes $P_\alpha$, $\alpha\le h$, if for every $\beta<\alpha$, every proper rank restriction and every bound below $h$, there is a child above both the bound and $\beta$ matching the restriction and passing $P_\beta$. At zero only the basic configuration is required. Call $P_h$ the full order for that map. The demand in [D §10][D] requires arbitrarily high matching children of their own full order.

We give the details for $E_2$ since it is useful to remove an otherwise artificial extra model axiom. In $V_\lambda$, asking for a matching child above a bound of any one of the following kinds is $\Sigma_2$.

* It passes $P_\beta$ at a prescribed ordinal $\beta$ smaller than its height.
* It passes the order of its own proposed height.
* It has arbitrarily high matching children of their own full orders, for each of its bounded restrictions.

The word “child” in the existential request only specifies the fixed lower data, extension and lower bound. The evaluating universe supplies the upper limit. Supply a rank hierarchy through the candidate height plus $\omega$ and finite overhead, the sets of graph candidates, assignments and satisfaction tables, and a truth table for the recursion on decreasing heights. The power-set and rank tests are $\Pi_1$. All further quantification, including unboundedness within the proposed height and all recursive subrequests, is bounded on those sets. The table is unique by induction on height. In either $V_\lambda$ or $V_s$ the required overhead exists for every lower candidate because these structures satisfy ZFC. At lower heights the computations agree.

Induct up to $s$ to show that $i$ itself satisfies $P_s$. For the demand indexed by $\beta<\alpha\le s$, use the inductive hypothesis $P_\beta(i)$ in $V_\lambda$ and reflect the first existential request to $V_s$, with the desired bounded restriction and lower bound. After this induction use $i$ for the second request and reflect again. Now $i$ has arbitrarily high matching children of their own full orders. Use $i$ for the third request and reflect once more. We have an internal map $K\in V_s$ satisfying the whole previous approximation requirement.

For the other clauses of $T_\dagger$, use [D §9.1][D]. Explicitly, $V_s$ has an internal $A_2$ witness at $(p,\kappa)$, and $V_\kappa\prec V_s$. Reflect correct targets above every lower bound into $V_\kappa$ at each complexity. Thus $p$ is $C^{(n)}$-super $A_2$ there at every positive $n$, uniformly by set satisfaction. By $V_p\prec V_\kappa$ the proper-class scheme holds in both. Restricting witnesses gives corresponding extendibles. A small $A_2$ witness in $V_p$ gives an almost huge tower by the seed calculation of D §7. Hence $V_\kappa$ models the previous tower-and-extendible theory $T_{\rm ext}^+$, with $p$ supplying both the extendible and the inaccessible rank above that small tower.

By $i$, $\kappa$ is extendible in $V_s$. Use $\kappa$ there above each bound in $V_\kappa$ for an inaccessible extendible whose rank models $T_{\rm ext}^+$. Reflect to $V_\kappa$ and transfer the universal assertion back to $V_s$. Choose such an extendible in $V_s$ above the height of $K$ plus $\omega$. This verifies **all** the clauses of $T_\dagger$ in $V_s$. It avoids transferring the universal assertion by mere $\Sigma_2$ correctness.

### 6.3. The huge comparison

Use a huge ultrapower $u:V\to M$ with $\kappa={\rm crit}(u),\lambda=u(\kappa),\nu=u(\lambda)$. As in D §11, closure under $\lambda$-sequences gives $V_\lambda^M=V_\lambda$ and $J=u\upharpoonright V_\lambda\in M$. With $\theta=\sup u\,''\lambda<\nu$ we have
$$
       V_\kappa\prec V_\lambda\prec V_\theta^M\prec V_\nu^M.
$$
For the last inclusion take cofinally many $\alpha<\lambda$ with $V_\alpha\prec V_\lambda$, by bounding least witness ranks for all codes using inaccessibility. Their individual images are elementary in $V_\nu^M$ and exhaust $V_\theta^M$. Thus (7) at every fixed degree is witnessed in $M$ by the ranks $\kappa,\lambda,\theta,\nu$ in the roles of $p,\kappa,s,\lambda$. Apply §6.1 there one degree higher to obtain a set model of $T_m$ with the true arithmetic. The huge theory therefore proves $R(T_m)$ for each fixed $m$.

For example, if PA proved $R(T_\dagger)\to R(T_2)$, then $T_2$ would prove its own consistency by (8). Second incompleteness thus rules out this reverse implication under consistency. The same reasoning applies to adjacent levels and to reversing the comparison with reflection for huge. The comparison between F and reflection for huge remains open here.

## 7. Comparison with unrestricted exact structural reflection

Let $T_{\rm ESR}$ be ZFC plus the existence of a pair satisfying unrestricted $\Pi_1$-ESR in the sense of [Bagaria and Lücke][BL], using the uniform partial truth definition. Let $T_{<\omega}$ be the recursive union of all $T_m$ in the **same** language of constants. Then
$$
 \mathrm{ZFC}+\text{huge}\vdash R(T_{\rm ESR}),\qquad
 T_{\rm ESR}\vdash R(T_{<\omega}).                               \tag{9}
$$
The first assertion follows from [BL, Corollary 8.5][BL]. With a huge cardinal and its target, the rank at the target satisfies even the version with arbitrary small parameters for a pair below that height. It satisfies ZFC and has the true arithmetic.

For the second assertion, pass to the **least** lower cardinal $\kappa$ at which $\Pi_1$-ESR holds for some upper cardinal. By [BL, corrected Theorem 1.7(ii),(v) and Definition 1.6][BL], $\kappa$ is weakly parametrically 1-exact for some $\lambda$. The given pair need not be preserved. Both cardinals are inaccessible. Taking an arbitrary instance gives an elementary map
$$
 u:M\longrightarrow H_{\lambda'},\qquad
 p={\rm crit}(u),\quad u(p)=\kappa,\quad u(\kappa)=\lambda,
 \qquad \lambda'>\beth_\lambda ,
$$
where $M$ is transitive and $V_\kappa\cup\{\kappa\}\subseteq M$.

The hierarchy through $\lambda$ and set satisfaction for the ranks occur in $H_{\lambda'}$ by the hereditary size bound. Reflect their existence to $M$. All earlier power sets in the hierarchy through $\kappa$ are correct since $V_\kappa\subseteq M$. The last limit therefore yields the actual $V_\kappa\in M$, with $u(V_\kappa)=V_\lambda$. Mere containment of its elements would not have sufficed. All finite assignments are available and induction on syntax gives correct satisfaction. In particular $u|V_\kappa:V_\kappa\to V_\lambda$ is elementary, and $p$ is inaccessible by the derived measure on $p$.

Set $s=\sup u\,''\kappa$, so $\kappa<s<\lambda$ by regularity of $\lambda$. For club many $\alpha<\kappa$ one has $V_\alpha\prec V_\kappa$, by bounding witness ranks for all formula codes. Apply $u$ to each of these assertions, using the satisfaction tables just obtained. The $V_{u(\alpha)}\prec V_\lambda$ so obtained exhaust $V_s$. Thus $V_s\prec V_\lambda$. Restricting the codomain gives (7) with **full** elementarity in the last comparison. To see the lower inclusions, $u$ fixes $V_p$ pointwise and sends that rank to $V_\kappa$, so $V_p\prec V_\kappa$. Transfer this assertion through $u$ and use $V_s\prec V_\lambda$.

Apply §6.1 at all degrees inside this argument. Full elementarity between the two set ranks transfers the requests for all degrees using the codes for the respective formulas. The partial truth calculations at each degree can equivalently be checked by recursion on codes in the external set satisfaction relations. The same $V_s$, constants $p,\kappa$, and derived measure work throughout. Hence
$$
                          V_s\models T_{<\omega}.
$$
This proves (9) by induction on proof lines, including for proofs using arbitrarily many different degrees.

In particular, assuming the respective stronger theories consistent, the reflection bounds of (1) for $m\ge2$ lie strictly between the old lower bound and reflection for unrestricted $\Pi_1$-ESR. The second comparison in (9) is stronger than the separate comparisons for fixed degrees. Neither comparison in (9) bounds F from above.

## 8. A sufficient test for reaching unrestricted ESR

Here is a specific obstruction that remains even when we allow the embedding and its height to depend on the individual target. Work again with the ranks and map of (4). It would be enough to obtain **some** inaccessible $p<\kappa$ with
$$
           M_\lambda\models\Pi_1(V_p)\text{-ESR}(p,\kappa).
$$
This would give a rank model of $T_{\rm ESR}$. In fact parameter-free ESR there would suffice.

Suppose no such $p$ exists. In $M_\lambda$ use choice and partial truth to select a function $f$ listing a failure at each inaccessible $p<\kappa$, using a dummy entry elsewhere. A failure consists of class syntax, small parameter $z_p\in M_p$, language, and a target $B_p$ of rank **$\kappa$** for which there is no suitable rank-$p$ source. By elementarity $J(f)(\kappa)$ gives a failure for $(\kappa,\lambda)$ in $M_\theta$ with target $B^*$ of rank $\lambda$. On a $U$-large set of $p$, the selected class, language and parameter agree with the image choice. Indeed the image values of these three fields are in $M_\kappa$, hence fixed, and the membership test for their common fiber succeeds at $\kappa$.

For this function it would suffice to find **one** $p$ in that fiber and one elementary map $i:M_\kappa\to M_s$ as in (2) for the empty predicate, satisfying
$$
   x\in{\rm Diag}(B_p)\quad\longleftrightarrow\quad
   i(x)\in{\rm Diag}(B^*)\qquad (x\in M_\kappa).                \tag{10}
$$
Indeed $B_p$ belongs to the chosen class in $M_\theta$ by $M_\lambda\prec M_\theta$. The domain and truth tags of (10) give an elementary embedding into $B^*$. This contradicts the image failure at the pair $(\kappa,\lambda)$. Only the codes of source assignments and the positive domain test are actually needed. The full equivalence is a convenient sufficient condition.

If the actual diagram of $B^*$ meets the hypothesis of §1, the failure already contradicts clause 3, even without identifying its source with the selected $B_p$. In general $J(f)(\kappa)$ can give a diagram of rank $\lambda$, outside $M_\lambda$. Agreement of internal copies with $J$ on arbitrarily large **bounded** parts does not supply (10). Diagonal intersection over a family indexed by $\kappa$ handles the earlier indices at $p$, leaving the entry with index $p$ uncontrolled. Also, under the stated parameter allowance there are at most $2^\kappa<\lambda$ definable diagrams, whereas varying a unary predicate on $V_\lambda$ already gives $2^\lambda$ labeled targets. Even a definable atomic presentation such as $(V_\lambda,\in)$ need not have a definable full elementary diagram there, by undefinability of truth. The count alone does not rule out a way of selecting more convenient counterexamples.

### 8.1. Why extending the test to all presentations costs a new step

There is a proof-theoretic obstacle to dropping the presentation restriction wholesale. Even the constant family with source $(V_\kappa,\in)$ and target $(V_\lambda,\in)$ in (10), retaining ${\rm crit}(i)=p,\ i(p)=\kappa$, would suffice to prove $R(T_{<\omega})$. Here both cardinals are inaccessible. No class of counterexamples is needed for this observation.

Indeed such diagram agreement says exactly that, with codomain enlarged to $V_\lambda$, the map is elementary. More generally start with any elementary $u:V_\kappa\to V_\lambda$ with this critical behavior. Put $s=\sup u\,''\kappa<\lambda$. Fix a formula $\phi(y,\vec x)$ and $\alpha<\kappa$. Inaccessibility bounds the least witness ranks for all tuples from $V_\alpha$ by one $\beta<\kappa$. Thus in $V_\kappa$ we have
$$
 \forall \vec x\in V_\alpha\
   \big(\exists y\,\phi(y,\vec x)\ \longrightarrow\
             \exists y\in V_\beta\,\phi(y,\vec x)\big).
$$
Transfer this formula by $u$. Every tuple in $V_{u(\alpha)}$ with a witness in $V_\lambda$ has one in $V_{u(\beta)}$. The argument applies to all formula codes by the recursive operation forming this displayed formula and satisfaction for set ranks. Tarski–Vaught yields $V_s\prec V_\lambda$. The restriction is cofinal into $V_s$ and elementary, and $p$ is inaccessible by the derived measure. The lower inclusions follow as in §7. This gives (7) with full elementarity and therefore the single rank model from §7.

Consequently $T_{<\omega}$, if consistent, cannot prove even that one instance of a blanket extension of the embedding test. Its atomic presentation is as simple as possible. This obstruction concerns the specified critical point and image together with full diagram agreement. Ordinary ESR does not prescribe that particular embedding, and §8 only needs a suitable selection of failures. The calculation does not exclude a direct proof of either statement from F.

**Decision — continue with F.** The closest benchmark is [Bagaria and Lücke's exact structural reflection][BL]. The advance here is the fixed-pair, measure-controlled conclusion with definable diagrams derived from the original finite table and the strict sequence calibrated in §6. The finite witnesses still carry just the operation, distinguished point and marks. The next question is whether counterexample selections can be made to satisfy (10), or be eliminated directly, without any new finite rule. There is no proof here that F implies LT or that it is strictly weaker than LT.

## Sources

* [D. Previous super $A_2$ and iterated approximation argument][D].
* [B. Bounded embedding and arithmetic interpretation][B].
* [Triple-only control and finite construction][P].
* [Bagaria and Lücke, *Huge Reflection*, corrected version][BL], especially Definition 1.6, Theorem 1.7 and Corollary 8.5.
* [Bagaria on $C^{(m)}$ correctness][Bag], p. 2.
* [Hu, §§15–16][Hu] for the iteration and master condition.

[D]: F-super-A2.md
[B]: F-bounded-embedding.md
[BL]: https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[Bag]: https://arxiv.org/pdf/1908.09664
[P]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md

