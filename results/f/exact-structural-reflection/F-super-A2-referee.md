> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-exact-structural-reflection, commit 2b086f618514, path jobs/2026-12-27-f-exact-structural-reflection/F-super-A2-referee.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Adversarial review of the super $A_2$ argument

27 December 2026

## Scope

I reviewed the proposed strengthening in F-super-A2.md on paper. The source argument is being developed in parallel. Sections 6–11 here include later refinements. I spell out the version I checked, including the requirements on iteration compatibility and translated formulas. The conclusions depend on [D][D], [H][H], [X][X] and their finite interpretation and proof-translation inputs. I did not independently reconstruct the complete finite interpretation or formalize it in Lean.

F retains the universal interval requirement on every realized level below the third mark. The size-32 table with 1 deleted, marked at valuation levels $0,1,2,4$, passes with rows $17,13,3,2$. I checked this example independently in the companion review of the two earlier drafts. The triple-only control still admits the elementary construction. The extra structure below occurs only in the proof.

Use the ground ranks $A=V_\kappa\prec B=V_\lambda\prec C=V_\theta$ in $N$ and $j:B\longrightarrow C$ with critical point $\kappa$, $j(\kappa)=\lambda$, and $\sup j\,''\lambda=\theta$. A *compatible* witness at $p,r,h$ will mean the corresponding configuration on the three ground ranks, including rank-inaccessibility of $p,r$, with the same iteration and the required forcing invariant below $h$ in the surrounding structure where the witness is used. Write $\mathcal R(p,r)$ for existence of such a witness, with its target height quantified.

## 1. The ambient minimum

The two comparisons do different jobs. If $Y$ is evaluated by a fixed formula with old parameters, form $S_\xi=Y^B\cap V_\xi$ inside $B$, for $\kappa<\xi<\lambda$. Then $j(S_\xi)=Y^C\cap V_{j(\xi)}$. The image may have many more elements than the pointwise image. Precisely this fact permits one to handle a witness outside the range of $j$.

For any fixed ambient test with old parameters, a successful member of $Y^C$ belongs to some $j(S_\xi)$. Existence at *some* ordinal descends by [D (4)][D] to $S_\xi$, then by the cutoff comparison to $Y^A$. In $W$ minimize the ordinal over this last class, using Separation below a supplied witness. For an attainer $y_0\in A$ express dominance as
$$
 \forall y\in Z\ \forall t\,
  \bigl(D(y,t)\ \longrightarrow\ \exists v\le t\,D(y_0,v)\bigr).
$$
First put $Z=Y^{V_u}$ and transfer from $u=\kappa$ to $\lambda$. Then restrict to $S_\xi$ and use D (4) with the set parameter carried to $j(S_\xi)$, keeping $y_0$ fixed. This proves dominance over every such image. The formula at the latter step contains neither cutoff. There is no assumption that the graph is fixed by any comparison.

If the first success were at $\theta$, it would have cofinality $\lambda$ by regularity, the cofinal ordinal-image sequence, and agreement on possible shorter cofinal maps. The cutoff comparison for the first success of this *fixed* $y_0$ would give cofinality $\kappa$ as well. Thus no successes before $\theta$ implies none at $\theta$. A further useful conclusion is an interval of inputs containing $\theta$ and all smaller ordinals on which all these tests fail. Its definition uses only a flag or an old attainer. The successful ordinal itself is never passed as a fixed parameter.

## 2. From all successor pairs to a compatible witness

Apply the minimum lemma to the definable class of successor pairs $(Q_\xi,d_\xi)$ of the original parameter-free recursion. Its evaluation in $C$ includes every successor below $\theta$. For the bounded forcing test of [H §2][H] at input $\sigma<\theta$, the needed Boolean tables, rules on ground names and possible solutions are in $C$. Their ranks may depend on $\xi,\sigma$. A common bound below $\theta$ is unnecessary. They agree with $W$ by subset closure. Thus there is no success below $\theta$. The same proof applies to the test at $g(\sigma)$ of [X §3][X] because $g(\sigma)<\theta$ there.

Here are the two uses of this conclusion.

* With $g$, the forcing at each successor below $\theta$ gives dependent choice on the checked ground $V_{g(\theta)}$, for lengths below the corresponding $d_\xi$. Inside $X=V_{g(\theta)}$ this gives full dependent choice in its extension. Work outside the set rank to evaluate names from $X$, pull the rule back along the resulting surjection and project the solution. All histories on the named set and its solutions have bounded rank in $X[G_\xi]$ by small forcing. This is the same argument as X §4.
* For comparing a candidate height $h<\theta$ to $C$, absence of failure at every $\sigma<\theta$ suffices. The active member names of any name in $C$ lie in a single ground $V_\sigma$ there. The same evaluation argument supplies dependent choice on the named set. With the $g$ variant use an input whose selected rank contains those names.

I checked the following issue in comparing iterations. A smaller rank might regard a successor as qualifying when its dependent choice assertion fails in a larger rank. The test just discussed excludes precisely this error. For a poset $P$ in a full ZF rank $V_h$, bounded names for each rank below $h$ can be constructed inside $V_h$ by recursion on that rank. Their powers and the forcing tables agree in the larger ground structure. Induction then gives equality of each such extension rank with the one computed inside $V_h[G]$. This argument does not require regularity of $h$. In particular the collapse, the names with fixed rank bounds, candidate functions testing regularity, and the lower histories and solutions of a rule on a bounded set all agree. If a smaller candidate were rejected because of a specific counterexample to dependent choice in the smaller structure, a solution in the larger one would have bounded rank and would also be in the smaller one. Thus no earlier qualifying candidate is skipped when the least-choice convention is retained. At an inverse limit the name for the successor cardinal is tested against ordinals up to its smaller-model value by bounded functions. At a direct limit the rank-inaccessibility test is bounded too. These checks give agreement by induction, or suffice for the legal recursion if minimality is dropped.

For the second application let $Y$ be the pairs $(p,r)$ lacking a compatible witness in their evaluating universe. The ambient test asserts existence of the ground configuration of height $t$ and absence of the successor failures on the previously obtained interval for its internal iteration. This interval uses only old parameters. For $t<\theta$ the configuration and graph, if present, are in $C$ by bounded rank and subset closure. The preceding checks yield compatibility in $C$, contradicting membership in $Y^C$. At $t=\theta$ the original graph is a witness to the ambient test for $(\kappa,\lambda)$. The minimum lemma therefore gives
$$
                         C\models \mathcal R(\kappa,\lambda).
$$
The witness on this last line has some height **strictly below** $\theta$. Conflating it with the external $j$ would invalidate the proof.

## 3. The inverse limit and the entire lifted map

For the original configuration use the ambient $X$ above and write $k=j,\ p=\kappa,\ r=\lambda,\ h=\theta$. The same proof works for compatible internal configurations with the ambient universe changed accordingly. The stage heights below $h$ are cofinal in $h$. It is singular in the chosen ambient rank, witnessed by $k\,''r$, so $Q_h$ is an **inverse** limit. All earlier direct limits still impose their support bounds.

For $G_r$ generic consider the family of tails of $k(q)$ for $q\in G_r$, starting at $r$. The following are the actual checks for [Hu Lemma 16.1][Hu].

1. Each prefix $k(q)|_r=k(q|_p)=q|_p$ is in the prefix generic, by bounded support at $p$. A common extension in $G_r$ gives downward directedness of the tails in the concrete quotient order.
2. At any intervening direct limit $\rho>r$, all possible supports below $\rho$ are bounded jointly. The map of support bounds has domain $Q_r$ of rank below $\rho$, and $\rho$ is rank-strongly-inaccessible. Alternatively first restrict to a bounded source segment whose image includes $\rho$. At $h$ itself there is no final bounded-support requirement.
3. Bounding the entire family by its size at the first tail coordinate would be invalid. For each coordinate $v\ge r$ choose $\xi<r$ with $v<k(\xi)$. The coordinate names come from $k(q|_\xi)$ as $q$ varies, by restriction. Since $Q_\xi\in V_r$, its size after $Q_r$ is below $r$ by stabilization. Hence the set of coordinate values has size below $r\le d_v$, including in every required further prefix extension.

Thus a single ground tail is forced to be a common lower bound. A prefix condition extends to the full length by this tail. Factoring the generic at $r$ gives $k\,''G_r\subseteq G_h$ in the sense that each image condition belongs to the full generic, using the quotient comparison and its witnessing prefix. Membership of all shorter restrictions alone would not suffice.

### Why singularity of the target does not spoil stabilization

For each $a<r$ take a sufficiently late successor $\xi<r$ at which the source bound
$$
                         |V_{a+\omega}|<d_\xi
$$
holds and the indicated rank has stabilized. This follows at the regular direct limit $r$. The lifted map on bounded-stage extensions $V_r[G_\xi]\to V_h[G_{k(\xi)}]$ is elementary by the ordinary image-name calculation. It transfers the size bound to $k(a)+\omega$ at stage $k(\xi)$. By the bounded-name agreement above this concerns the full prefix rank there. Closure with dependent choice protects that rank through $h$ and through any longer legal iteration used in the extraction. The ordinals $k(a)$ are cofinal in $h$.

The lifts agree on old name values by complete stage inclusions. Their restrictions to stabilized ranks are elementary, their union is a set in the ambient extension, and its values on ordinals are the original ones. To see elementarity of the union for each formula list, reflect the list cofinally below the regular source $r$. Two reflecting source ranks agree on the list. Transport this agreement between their images by a larger bounded restriction, using relativized set satisfaction. Those target ranks exhaust the target and agree with the union by induction on subformulas. This is the argument of [D §6][D]. It gives the full
$$
                         k^*:V_r^{G}\longrightarrow V_h^{G}.
$$
One must avoid assuming regularity of $h$, or that a dense class of bounded conditions is predense against an unrestricted inverse-limit condition. Neither is used here.

For a subsequent application of the continuation principle, [Hu §16.2][Hu] gives dependent choice below the extension's $\theta^+$ since $\theta$ remains singular and a first failure length is regular. The successor is regular by the same argument there. One can strengthen the master to decide this ordinal and use the forcing cone with that ground ordinal in $\Phi^+$. The protected ranks cofinal below $\theta$ have size below $\theta$. A tail which adds no shorter ordinal sequences preserves these ranks. The graph remains present by choosing the final bound above $\theta+\omega$.

## 4. Correct targets in one stabilized rank

The shortest cofinality argument uses $B\prec C$. Let $n$ be an arbitrary internal positive integer. In the surrounding ZF structure construct a formula code $\rho_n(r)$ asserting the required iteration agreement and agreement of $V_r$ with the evaluating universe on the following formulas with all condition and name parameters in $V_r$.

* Include the fixed formulas defining the common stage data and inclusions.
* For a universal partial truth formula $U_n$ for $\Sigma_n$, include the translated forcing predicates $F_{U_n}$ and $F_{\neg U_n}$ of [D §9][D].

Because $B\prec C$, $C\models\rho_n(\lambda)$. For every $b<\lambda$, the witness $\lambda$ in $C$ and the preceding internal $\mathcal R(\kappa,\lambda)$ give by elementarity
$$
               B\models\exists r>b\,\bigl(\mathcal R(\kappa,r)\land\rho_n(r)\bigr).
$$
This is where the **internal** copy matters. The external original graph alone could not supply the existential witness in $C$.

Now let a condition of $Q_\lambda$ and a bound below $\lambda$ be given. Take $r$ above the bound and above the rank and support of the condition, using the displayed assertion. The configuration and its graph in $B$ have height $h<\lambda$. The condition is a prefix condition at $r$, so append the master of §3 and then the empty tail to $\lambda$. Stabilization preserves the full lifted embedding at the longer length. Its graph is below $\lambda$, and it witnesses the required target *inside* the stabilized rank. Varying $r$ is essential for density. A single previously fixed $r$ need not permit appending a master below arbitrary later conditions.

### Uniformity of the forcing translation

Mere ground $\Sigma_n$-correctness at the same numerical index is not enough for this argument. The recursion sending a formula to its bounded-stage forcing predicate can increase complexity. With the two translated predicates above the following check works.

At a strongly inaccessible direct limit every condition belongs to a bounded stage. Each member of the final rank has, locally on a dense set, a bounded-stage name by stabilization and the bounded-name hierarchy. Atomic forcing for such names is computed at a common stage and is invariant under complete inclusions. Negation tests all stronger conditions, and existence uses density of extensions with an appropriate bounded-stage name. This verifies the interpretation by induction on formula codes and avoids a global selection of names. Agreement for the two signs transfers whichever decision is made in the smaller forcing to the larger. The prefix generic meets the dense set deciding the smaller-rank statement, and the smaller rank is unchanged by the remaining tail.

Consequently $V_r^G\prec_{\Sigma_n}V_\lambda^G$. The operations on $n$, translation, relativization and finite conjunction are syntactic recursions performed in $N$ on set structures, so the argument applies to each internal $n$ and one generic meets the resulting dense sets. It does not require either $B$ or $C$ to have a truth predicate for itself. A list of externally separate proofs for standard numerals would not justify the uniform reflection claim.

The same translation gives $V_\kappa^G\prec V_\lambda^G$ for all codes from $A\prec B$. The latter rank sees $\kappa$ as $C^{(n)}$-super $A_2$ for every internal $n$. For each bound below $\kappa$ use $\kappa$ itself in the larger rank and reflect the existence of such a cardinal down. Thus the smaller rank satisfies the entire proper-class scheme. By elementarity the larger rank does too. The scheme is checked by set satisfaction in the surrounding structure.

## 5. An optional stationarity assertion and its scope

I checked the following outer-model strengthening at the direct limit $\kappa$. The phrase “for each $p$” here is restricted to a measure-one set of $p$'s. Let
$$
 U=\{Z\subseteq\kappa:\kappa\in j(Z)\},\qquad
 S=\{p<\kappa:B\models \mathcal R(p,\kappa)\}.
$$
The latter set belongs to $B$ by Separation using the formula defining $\mathcal R$ there. Its image contains $\kappa$ by the claim in §2, so $S\in U$. For $p\in S$ let
$$
                   R_p=\{r<\kappa:A\models \mathcal R(p,r)\}.
$$
This definition in $B$ uses satisfaction for a set structure. Since $j(A)=B$ and $p$ is fixed, $\kappa\in j(R_p)$, so $R_p\in U$. The usual normal measure argument works on these ground sets in ZF. In particular every ground club belongs to $U$, by closedness of its image at $\kappa$.

In the ground ambient rank there is a club of $t<\kappa$ with $V_t\prec V_\kappa$. Bound least ranks of witnesses to all existential formulas with parameters in $V_a$ for each $a<\kappa$. The codes and finite assignments form a domain of rank below $\kappa$. Strong inaccessibility bounds its image without choosing witnesses. Take limit closure points of the resulting ordinal function. Intersect each $R_p$ with this club. D §9 then supplies full elementary agreement for the two stabilized ranks whenever such a target is used. Also $V_p\prec V_\kappa$ for $p\in S$ by the ground witness.

Here is the test against *new* clubs in the chosen outer $Q_\kappa$ extension. Suppose $q_0$ forces that $\dot D$ is club in $\kappa$. For $a<\kappa$, each $q\in Q_\kappa\cap V_a$ below $q_0$, and each $\beta<a$, take the least bound $t<\kappa$ allowing some $q'\in V_t$ extending $q$ and some $\beta<\gamma<t$ with $q'\Vdash\gamma\in\dot D$. Such bounds exist by density, with no simultaneous selection of the conditions. By rank-inaccessibility their supremum at fixed $a$ is below $\kappa$.

Choose $r\in R_p$ in the two ground clubs of closure and elementarity, above the rank of $q_0$. For each $\beta<r$ the corresponding extensions already form a dense set below $q_0$ in $Q_r$. Indeed the membership decisions here use forcing in $Q_\kappa$. The dense set of deciding prefix conditions exists in the outer ground model even if the club name is absent from $V_r$. A projected generic meets these dense sets. Hence $q_0$ forces $\dot D\cap r$ unbounded in $r$, and $r\in\dot D$. Appending the master for $\mathcal R(p,r)$ as in §4 now forces a lifted witness in $V_\kappa^G$ at this $r$. For stationarity of $S$ itself the same closure argument applies with $S$ in place of $R_p$ and requires no appended master.

Thus in the outer $Q_\kappa$ extension $S$ is stationary, and for each $p\in S$ stationarily many $r<\kappa$ have a lifted witness inside the stabilized rank with $V_r^G\prec V_\kappa^G$. The stationarity quantifier in this argument concerns clubs of that extension. An additional forcing step can change the collection of clubs. This calculation alone does not assert preservation of stationarity through such a step. By contrast the witnesses and agreement of the fixed rank structures persist whenever $V_\kappa^G$ is unchanged.

The correctness refinements in §4 also imply meeting each class club definable with set parameters in the stabilized larger model. Choose the degree high enough to reflect the formula for the club and its unboundedness, and a correct target above the parameters. Its trace is unbounded in the target, so closedness places the target in the club. This is a statement about definable classes.

## 6. Simultaneous witnesses by weak homogeneity

I checked this argument for the parameter-free collapse iteration with the precise bounded-name conventions of [Hu §§15.1, 16.1][Hu]. It uses the full canonical poset $Q_\eta$. An arbitrary choice of initial forcing need not be weakly homogeneous.

**Claim.** For $a,b\in Q_\eta$ there is an order automorphism modulo mutual extension sending $a$ to a condition compatible with $b$. If their projections to a specified stage are compatible, the automorphism may be taken to fix that prefix forcing pointwise.

Use the concrete preorders, retaining all bounded names forced legal by the top. Recursively define order-preserving maps $\pi_\xi,\rho_\xi$ on $Q_\xi$ inverse modulo mutual extension, commuting literally with restrictions and preserving supports. Up to the specified starting stage use the identity. An isomorphism modulo mutual extension translates a name by recursively translating its subnames and conditions. Write $\pi_\xi^*$ for this translation. The corresponding generics give the same extension. Indeed generic filters are saturated under mutual extension, their pullbacks are generic by the order isomorphism of the quotients, and evaluation of each translated name in the image generic equals the original evaluation in the source generic by name induction. In particular the translation fixes checked sets up to forced equality.

At coordinate $\xi$, write $\nu=\gamma_{\xi+1}$. In the prefix extension the poset of possible coordinate values is the same under this change of generic. It consists of partial functions on $d_\xi\times\nu$ of size below $d_\xi$, with the range at input $(u,v)$ in $V_{v+1}$. The ordinal $d_\xi$ is either a ground ordinal or a successor cardinal determined by the extension and a ground ordinal. Thus this assertion includes the inverse-limit case. Absent coordinates have the empty function as value.

Define $T_\xi$ in the target prefix extension. At each input shared by the evaluations of $\pi_\xi^*a(\xi)$ and $b(\xi)$, transpose their two values in the allowed range at this input, using the identity for equal values. At the other inputs do nothing. Apply this rule to every partial function, preserving its domain. This is an involution of the local order which makes the transformed first function compatible with the second. The choice of transpositions is entirely definable.

For any $x$ the new value of its supported coordinate is specified by
$$
 \pi(x)(\xi)=T_\xi\bigl(\pi_\xi^*x(\xi)\bigr)
$$
in the sense of names evaluated in the target extension. For the inverse, apply $T_\xi$ there first and translate the result back by $\rho_\xi^*$. Use at every supported coordinate the canonical name for the indicated value at the prescribed bounded level. For its graph take all allowed lower member names paired with all conditions forcing membership. The graph lies in the required rank since the domain size and column ranges are unchanged. This is the bounded-name construction of Hu §15.1 and uses no choice of representatives. Leave absent coordinates absent.

Order preservation follows because the forcing comparison at $\xi$ transfers along the prefix isomorphism and $T_\xi$ preserves the local order. Applying the maps in opposite orders gives the original value up to forced equality at every coordinate. At limits the earlier coordinate recipes fit together, and supports are unchanged. The maps remain inverse modulo mutual extension since all coordinate comparisons hold. This verifies the induction at direct and inverse limits. It would be unjustified to demand a bijection of raw syntactic names after canonical recoding.

Finally take a common extension of the fixed prefixes, followed by bounded names for the coordinatewise unions of $\pi(a)$ and $b$ on the union of the remaining supports. Local compatibility above the fixed prefix was forced by the top, the union of two domains has the required size, and the union of two legal supports is legal. This proves the claim. A formula with only ground parameters and names from the fixed prefix cannot be forced in opposite ways by conditions having compatible projections there. The automorphism preserves the interpretations of these parameters.

The statement needed here is existence of a map on specified ranks in the extension satisfying the full configuration, including agreement with a supplied ground graph on ground elements if wanted. It can be expressed with checked parameters. Each individual compatible ground witness of height $h<\lambda$ gives a master in $Q_\lambda$ forcing that statement by §3. Thus **every** $Q_\lambda$ generic has the corresponding existential witnesses for all those ground configurations at once. In particular for every $p\in S$ there is in $M_\lambda$ a lifted configuration at $(p,\kappa)$, where $M_a$ denotes the stabilized rank of height $a$. This is a family of existence assertions. No filter is required to contain incompatible master conditions, and no coherence among the different lifted maps is inferred.

## 7. Approximating the full lift inside its own target

Work in the actual extension below the original master at $\theta$, writing $J:M_\lambda\to M_\theta$ for the full lift. Fix $a<\lambda$ and any lower bound $b<\theta$ on a new target height.

Choose a late successor $\kappa<\xi<\lambda$ giving stabilization and the size bound for $a+\omega$. Choose $\delta<\lambda$ large enough to contain $Q_\xi$, $\xi$, $a+\omega$ and **the bounded name levels required for the whole rank of height $a+\omega$** at $Q_\xi$ inside $V_\delta$. These levels are bounded by ground strong inaccessibility of $\lambda$. Merely bounding the rank of the poset would not justify agreement on all the names.

Use the second minimum argument of §2 with the prescribed partial graph $j|V_\delta$ and a bound above both $b$ and $j(\xi)$ in the variable witness tuple. These parameters belong to $C$, and the original graph witnesses the test at $\theta$. This gives a compatible $k:V_\lambda\to V_s$ inside $C$, extending the partial graph, with $b,j(\xi)<s<\theta$. In particular $k(\xi)=j(\xi)$, and $k$ and $j$ agree on all conditions of $Q_\xi$ and on the bounded names just chosen.

In the actual prefix generic at $j(\xi)$, the inclusion $k\,''G_\xi\subseteq G_{j(\xi)}$ holds. The map $J|M_a$ is already given by a prefix name there, by evaluating the bounded names paired with their images. Choose a condition in this generic forcing the inclusion and the source size bound at $\xi$. The stabilization conclusion follows from this bound and the protected tails. The master construction now starts at $j(\xi)$, with a name for the tails of $k(q)$, $q\in G_\lambda$, up to $s$. It works below this condition because
$$
                k(q)|_{j(\xi)}=k(q|_\xi)\in G_{j(\xi)} .
$$
The support and coordinate-size checks in §3 apply at this new starting point. For each coordinate use a bounded source stage whose image exceeds it. No bound on the total number of image conditions is required.

Below this prefix condition some extension through $s$, padded to $\theta$, therefore forces existence of a lifted cofinal map $K:M_\lambda\to M_s$ agreeing with the specified prefix name on $M_a$. Agreement follows from the choice of the bounded name levels. The cofinal stabilization argument protects both ranks through $\theta$. The assertion uses only ground parameters and names from the fixed prefix. By §6 any condition below that prefix forcing the contrary could be made compatible with the witnessing extension, a contradiction. Hence the assertion holds in the actual extension. As $s<\theta$, the graph of $K$ has rank below $\theta$.

This proves that every restriction $J|M_a$ for $a<\lambda$ extends to such internal maps with unboundedly many target heights in $\theta$. A long list of approximants need not belong to $M_\theta$. No common sequence is used.

## 8. A normal measure and simultaneous pairs with an arbitrary predicate

In the final ZFC rank put
$$
 U^*=\{Z\subseteq\kappa:\kappa\in J(Z)\}.
$$
It belongs to $M_\lambda$ by rank, is a normal measure by the ordinary seed argument, and $J$ has the old action on ground subsets of $\kappa$ by evaluation of check names. Thus $S$ of §5 remains measure one. Also $(M_\kappa,\in,S)\prec(M_\lambda,\in,J(S))$, by transferring the set structure and using fixation of each domain element. More generally the same assertion holds for any predicate in the role of $S$. Requiring every member of a nonempty set of ordinals to be elementary for the predicate naming that very set would fail at its least member.

There is a stronger argument independent of the original ground set $S$. Fix any $P\subseteq M_\kappa$ in $M_\lambda$. Define $T_P$ in $M_\lambda$ to consist of those $p<\kappa$ with arbitrarily high $h$ in that model and cofinal maps
$$
          i:M_\kappa\to M_h,\qquad
          {\rm crit}(i)=p,\quad i(p)=\kappa,\quad
          i(P\cap M_p)=P.
$$
Require the full lower elementary inclusions as well. The predicate $P$ is an actual set of rank at most $\kappa$. In $M_\theta$, $J(P)\cap M_\kappa=P$ by elementarity and fixation. Apply §7 above the rank of $P$. The resulting maps carry $P$ to $J(P)$, and their targets are cofinal. Hence $\kappa\in J(T_P)$, proving $T_P\in U^*$.

Inside $M_\lambda$ let $D_P$ consist of $r\in T_P$ such that

1. $(M_r,\in,P\cap M_r)\prec(M_\kappa,\in,P)$.
2. For every $p\in T_P\cap r$, the model $M_\kappa$ contains such cofinal maps $i:M_r\to M_h$ for arbitrarily high $h$ there, with critical point $p$, $i(p)=r$, and $i(P\cap M_p)=P\cap M_r$.

Then $\kappa\in J(D_P)$. The first clause at the image follows from the predicate agreement above. The second follows directly from the definition of $T_P$ since $J(T_P)\cap\kappa=T_P$. Thus $D_P\in U^*$, and **every increasing pair** in $D_P$ has the stated witnesses in $M_\kappa$. With $P=\varnothing$ one gets the unexpanded conclusion. With arbitrary $P$ this is a matching assertion on the indicated trace. It does not assert that the map on its entire domain is elementary for arbitrary larger predicates. Transferring the whole conclusion by $J$ gives its version at $\lambda$ in $M_\theta$.

For the unexpanded case the conclusion for $D_\varnothing$ also makes the maps available below any subsequent member of $D_\varnothing$ by elementary reflection with the two earlier ordinals as parameters. Both the parameter and height bounds matter in this observation.

## 9. Strictness against the first single assertion

Use $L$ as in §7 of the main draft, and $L^*$ for its strengthening including the approximation assertion of §7 above. I checked the following comparison inside $\mathrm{ZFC}+L^*$.

The ranks $M_\kappa,M_\lambda,M_\theta$ satisfy the full proper-class scheme for $C^{(n)}$-super $A_2$ cardinals. Restrict a witnessing map with correct first image above a requested source to obtain $C^{(n)}$-extendibility. In $M_\kappa$ one such full map already gives an almost huge tower below $\kappa$ by the individual seed tests of [H §6][H]. The tower persists in $M_\lambda$. There $\kappa$ is extendible above the tower and its rank models the proper-class correctness scheme. Thus $M_\lambda\models T_{\rm ext}^+$, uniformly for the scheme codes.

By $J$, $M_\theta$ sees $\lambda$ as extendible. For every bound in $M_\lambda$ use $\lambda$ itself in $M_\theta$ to witness an inaccessible extendible above the bound whose rank models $T_{\rm ext}^+$. Reflect into $M_\lambda$ and transfer the universal sentence back to $M_\theta$. A single internal cofinal approximant $K:M_\lambda\to M_s$ with critical point $\kappa$ and $K(\kappa)=\lambda$ now gives the first two clauses of $L$ there. In particular $M_\lambda\prec M_s$ follows by transferring $M_\kappa\prec M_\lambda$ through $K$. Choose the extendible above $s+\omega$ for the last clause. This gives $M_\theta\models L$ and hence a rank witness to $R(\mathrm{ZFC}+L)$. The reverse implication between the reflection statements over PA would violate second incompleteness if $\mathrm{ZFC}+L^*$ is consistent.

## 10. Iterating the approximation requirement

I checked the following final strengthening. Define $\mathrm{Good}_h^\alpha(k)$ for $\alpha\le h$ over the ground configuration at $p,r,h$. For each $\beta<\alpha$, $a<r$ and $b<h$ demand a compatible configuration $k'$ with the same $p,r$, target height $\max(b,\beta)<t<h$, agreement on $V_a$, and $\mathrm{Good}_t^\beta(k')$. Evaluate agreement of the immediate child's iteration with the one computed in $V_h$. Descendants are evaluated at their own successive parent ranks. This is a single set predicate by recursion on target height. One can use a table of configurations on all lower heights, with their graphs, ordinal indices and truth values. Its rank is bounded by $h+\omega$ up to fixed overhead. For $h<\theta$ the table is available in $C$ and agrees with the ambient test by bounded rank, subset closure and uniqueness. In particular this definition does not invoke a recursively growing list of ambient comparison formulas.

For the original ground graph, induct on $\alpha\le\theta$. Given $\beta<\alpha$, include $\beta$, the desired lower bound and the prescribed bounded restriction in the varying tuple of the second minimum argument. Require the witness of height $s$ to satisfy $\mathrm{Good}_s^\beta$ with $s>\beta$. The inductive hypothesis at $\theta$ supplies the ambient success. At $s<\theta$ the test for successor failures ensures that the outermost iteration agrees with $C$'s. The tests for all lower edges are already internal to the displayed configuration. This yields the required child in $C$. Since $\beta<\theta$, it is eligible for the varying tuple, even when $\alpha=\theta$. After obtaining $\mathrm{Good}_\theta^\theta$, repeat once with demand $\mathrm{Good}_s^s$ at the candidate's **own** height. The ordinal $\theta$ never has to be inserted among the tuple parameters in $C$.

For the lift, remove the ground iteration clause in the final predicate. Induct on $h$ for every compatible configuration whose image conditions from $G_r$ are in $G_h$. At a requested child first choose the late stabilized stage and a sufficient bound on all its lower names as in §7. Ask for the ground child beyond the image of that stage, with the prescribed degree and larger bounded agreement. The master extension forces the image-condition inclusion for this child. The induction at its smaller target now gives the lifted degree, so include that degree in the *existential* assertion transferred by prefix homogeneity. Do not transfer a statement about membership of the second master in the particular generic. Child tests are on bounded set structures, and ranks below the child's target are stabilized through the remaining tail. This proves the whole demand, including the extra own-height children, in the actual extension.

There is also a shorter verification of the correctness scheme *after* approximation. Given $b<\lambda$ and an internal $n$, the structure $M_\theta$ has an $A_2$ witness at $(\kappa,\lambda)$ by an internal approximant and $M_\lambda\prec_{\Sigma_n}M_\theta$ by full elementarity. Reflect the existence of such a correct target above $b$ into $M_\lambda$. This gives the same uniform conclusion as §4 without using the forcing translation for that particular conclusion. Any separate use of $\Phi^+$ retains its own dependence on D §9.

The comparison in §9 applies again. An own-height child supplies the required internal configuration for the theory demanding the degree at its own height, while the unbounded extendible witnesses are available in $M_\theta$ by §9. If one also wants the clause of cofinally many own-height children in that internal model, a further application of the same fixed-test argument with the conjunction of both demands is needed. The demand on a single own-height child by itself does not imply that extra clause.

## 11. Upper comparison for the new lower theory

I checked a separate comparison from a huge embedding $j:V\to M$ in ZFC, using the ordinary set-measure presentation for its restrictions. Let $\lambda=j(\kappa)$, $\nu=j(\lambda)$ and $\theta=\sup j\,''\lambda$. Inaccessibility of $\lambda$ in $M$ transfers to $V$ by $\lambda$-sequence closure. Thus $B=V_\lambda=V_\lambda^M$ has size $\lambda$. The graph $J=j|B$ belongs to $M$ by enumerating its pairs in length $\lambda$. Hence $\theta<\nu$ by regularity of $\nu$ in $M$. A club of $\alpha<\lambda$ has $V_\alpha\prec B$ by bounding witness ranks. Its individual images give cofinally many $V_{j(\alpha)}^M\prec V_\nu^M$ below $\theta$, so $C=V_\theta^M\prec V_\nu^M$ and $J:B\to C$ is elementary. Restricting at $\kappa$ and transferring the inclusion gives $V_\kappa\prec B\prec C$.

For the pure approximation tests of §10, with no forcing clauses, let $Y$ describe tuples lacking the requested child. If a tuple in $Y^C$ has a witness of height $\theta$ in $M$, capture it in $j(S_\xi)=Y^C\cap V_{j(\xi)}^M$ for some $S_\xi=Y^B\cap V_\xi$, $\xi<\lambda$. No tuple in this image set has an earlier witness since all such graphs and bounded tests would be in $C$. Thus $\theta$ would be the least witness height in $M$ over the supplied set $j(S_\xi)$. This definition uses only parameters in the range of $j$. All varying restrictions, bounds and order indices are quantified as tuple components, and neither $J$ nor $C$ nor $\theta$ is named. By elementarity the uniquely defined ordinal must belong to the range of $j$, contradicting $j(\alpha)<\theta<j(\lambda)$ for all $\alpha<\lambda$.

This replaces the minimum comparison in the order induction, the own-height step and the additional step for a child with cofinally many own-height children. The argument of §10.3 of the main draft now applies directly to $C$, yielding $C\models\mathrm{ZFC}+L^\dagger$. Consequently the huge theory proves $R(\mathrm{ZFC}+L^\dagger)$. This locates the proposed lower theory below huge in reflection under consistency. It gives no implication from huge to F.

## Verdict

Under the stated imports, I find no gap in the new path to a stabilized ZFC rank satisfying the entire $C^{(n)}$-super $A_2$ scheme. The two potentially fatal shortcuts were treating a bounded-stage density statement as dense at the singular inverse limit and relying on untransformed ground correctness. The cofinal transfer of actual size bounds and the two translated forcing predicates avoid these problems. The added approximation and normal-measure conclusions use the weak homogeneity argument of §6. The PA conclusion uses the inherited proof translation and uniform rank verification, with only a fixed finite number of new ambient comparisons.

**Decision — continue with F.** The unchanged finite statement supports the new conditional paper lower bound. This review does not establish its exact strength, a reversal, or precedence over earlier work.

[X]: F-almost-huge-with-extendibles.md
[D]: F-bounded-embedding.md
[H]: F-almost-huge.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
