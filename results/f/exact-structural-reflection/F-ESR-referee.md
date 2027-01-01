> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-exact-structural-reflection, commit 2b086f618514, path jobs/2026-12-27-f-exact-structural-reflection/F-ESR-referee.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Adversarial review of the correctness and structural reflection upgrade

27 December 2026

## Verdict and scope

The fixed-complexity upgrade works on paper under the imports of F-super-A2.md. It yields a stronger reflection bound and a restricted form of exact structural reflection. The restriction on the **target** is substantial. I found no proof here of unrestricted $\Pi_1(V_\kappa)$-ESR at one fixed pair or of a huge cardinal.

I retain F without alteration, including the test on every realized level below the third mark. The size-32 table with 1 deleted, marked at valuation levels $0,1,2,4$, has witnesses $17,13,3,2$. The interval buys the two transports used in the original ambient comparisons. No diagram, definability hypothesis or new certificate enters the finite problem. This is a theoretical check of new steps, conditional on those comparisons, their PA interpretation and the earlier forcing argument.

## 1. Representing the truth of each fixed formula

Use ground $A=V_\kappa\prec B=V_\lambda\prec C=V_\theta$ and the surrounding $W$ as in the earlier draft. For each **fixed** formula $\varphi$ there is an ambient formula $\varphi^\star$ with finitely many parameters from $A$ agreeing with it on **all** tuples in $C$. Atomic tests and Boolean connectives present no problem. At an existential step let
$$
 Y^C=\{y\in C:C\models\neg\exists x\,\psi(x,y)\},
 \qquad D(y,t)\iff\exists x\in V_t\ \psi^\star(x,y).
$$
Require the rank hierarchy witnessing $V_t$ in the ambient test. Tuples can be coded as one argument. There are no successes before $\theta$ by induction. The old-parameter minimum lemma gives an initial interval $I$ containing $\theta$ and all smaller ordinals with no successes on $Y^C$. Thus
$$
                     \exists t\in I\,D(y,t)
$$
represents the existential formula. A true witness is already in a lower rank. A false tuple has no witness anywhere in the indicated interval, even if the interval extends above $\theta$. The attainer or flag defining $I$ comes from the old rank. No truth predicate for $C$ inside $C$ has been constructed.

For a fixed finite list impose agreement of $V_s$ with the ambient representatives on all tuples in $V_s$ in the second minimum test. At $s=\theta$ this holds. Below $\theta$ it is just agreement with $C$. In defining missing witnesses *inside* $C$, use the ordinary relativized comparison with its own formulas. Only the ambient test needs the representatives. The earlier argument requiring iteration agreement and prescribed partial graphs is unaffected. Include the full own-height degree simultaneously when needed, using the previously proved ground degree at $\theta$.

This verifies the method separately for each chosen finite list, including one built for a fixed positive $n$. The representatives are obtained by an external finite construction. An assertion at all internal degrees simultaneously would require additional uniformity.

## 2. Forcing over a singular target

Let $h$ be either $\theta$ or the height of a compatible internal copy under consideration. Its forcing $Q_h$ in the larger ground structure is an inverse limit. A bounded condition is one coming from a stage below $h$. A bounded name here comes from one such stage and belongs to the ground $V_h$. Use the complete embeddings of prefixes.

Two facts are indispensable. The first is the prefix-preserving weak homogeneity of the partial-function collapse iteration in §8 of the earlier draft. If $q$ forces a statement on names from $Q_\beta$, $\beta<h$, then $q|_\beta$ already forces it in $Q_h$. Otherwise a stronger prefix with an opposing extension could be used to contradict the automorphism argument. Ground parameters are allowed. The statement must concern the extension independently of the moved part of the generic, or its invariance must be proved separately.

The second fact is that in **every** $Q_h$ extension each member of its rank of height $h$ has a bounded name value. Some condition forces this by the earlier cofinal master argument and stabilization. There is a subtlety here. Evaluation using the prefix generic mentions that generic. It is not enough to assert invariance solely because the underlying ground posets are checked parameters. The automorphisms in the proof commute with every prefix restriction. Corresponding generics therefore yield the same intermediate extension at each $\xi<h$. The prefix maps themselves are in $V_h$, being subsets of $Q_\xi\times Q_\xi$ with bounded rank. Recursive translation of a name in $V_h$ gives another such name, with the inverse translation recovering its value. Hence the collection of bounded-name values is invariant. Equivalently one can use invariance of size bounds and rank stabilization in the successive prefix extensions. Weak homogeneity now gives the desired top-forcing assertion.

Use the syntactic translation of [D §9][D], quantifying only over bounded conditions and bounded names. For a bounded condition and a finite tuple of such names it agrees with actual $Q_h$ forcing about the extension's rank of height $h$.

* Atomic truth is computed at a common bounded stage by complete factorization and the bounded-name calculation. Conjunction commutes with forcing.
* For negation, if an arbitrary stronger condition forces the subformula, project it above the original support and all the name stages. The projection still forces the subformula.
* If the existential is forced, below any bounded extension obtain a further condition forcing an instance with some bounded name. Bounded-name coverage and the forcing theorem give this locally, without any choice of a name at the original condition. Project above that name stage and the prescribed bounded extension. Conversely an arbitrary condition forcing failure of the existential projects to a bounded one forcing the same failure, contradicting the bounded density clause.

The argument never claims that the bounded conditions are dense in the inverse limit. This is the main point at which a direct-limit proof alone would fail.

To pass from agreement of ground ranks to the corresponding extension ranks, require agreement on **both** translated predicates for the chosen universal $\Sigma_n$ truth formula and its negation, with the conditions and names as free arguments. Include the recursion data. For a formula on bounded names, the smaller prefix generic contains a bounded deciding condition by projecting a full decision. Agreement transfers that decision to the larger forcing. The tail after the smaller height protects that rank by the established size bounds. Thus $M_s\prec_{\Sigma_n}M_\theta$ for the selected internal approximants, writing $M_u$ for the final rank of height $u$. To preserve an additional finite list include its translations too.

The ground witnesses can still be chosen above any required image-stage bound, agreeing with the original graph on the bounded name levels. When transferring the approximant by prefix homogeneity, use its prescribed bounded restriction, existence and own-height degree, all tested on the stabilized ranks. Correctness of the two extension ranks follows from the translated agreement just proved. It need not be asserted in a forcing of shorter length without reference to the larger rank.

## 3. Strictness over the own-height assertion

For a convenient formulation strengthen $L^\dagger$ by requiring correct approximants of the same $J$ **also** satisfying their own full order. In addition to the prescribed degree $n$, require agreement on the one fixed formula saying that there is a cofinal configuration of its own full order above a supplied bound and extending a supplied restricted graph. This extra condition is subsumed by a sufficiently high fixed correctness degree. The preceding proof gives the combined requirement. To realize the strengthened sentence externally, one may keep the earlier continuation above the graph, which preserves $M_\theta$, its internal maps, the relevant rank satisfactions and the external graph.

For such an approximant $K:M_\lambda\to M_s$, take $a<\lambda$, $b<s$. Its restriction to $M_a$ lies in $M_s$ because the image rank is bounded there. In $M_\theta$ the map $K$ itself witnesses the extra existence formula on this parameter and bound. Agreement reflects it to $M_s$. Hence $K$ has arbitrarily high approximants of their own full order matching any prescribed bounded part. This is the strengthened demand of $L^\dagger$ *for $K$*, which does not follow from its own order alone.

The earlier rank argument now gives $M_\theta\models\mathrm{ZFC}+L^\dagger$. In brief, $M_\lambda$ has the fixed super $A_2$ witness at every correctness degree by reflection from $M_\theta$ using an internal map and $M_\lambda\prec M_\theta$. The lower rank contains a small tower, and $M_\lambda$ satisfies $T_{\rm ext}^+$ using $\kappa$ above it. In $M_\theta$, $\lambda$ is extendible by $J$. Reflection to $M_\lambda$ and transfer of the universal sentence back give unboundedly many extendibles with the required rank property in $M_\theta$. Use one above $s+\omega$. The rank model yields reflection for the old theory. The reverse reflection implication over PA would contradict second incompleteness for the new theory if consistent. This comparison is between theories, with the implication from F still dependent on the earlier uniform proof translation.

## 4. What the fixed-pair argument gives

I use rank of the domain and a fixed countable first-order language coded on $\omega$, following the rank convention of [Bagaria and Lücke, corrected version, Definition 1.1][BL]. Put $N=M_\theta$, $M_\lambda\prec N$ and
$$
               U=\{X\subseteq\kappa:\kappa\in J(X)\}.
$$
One works externally with $J:M_\lambda\to N$ on set structures to certify the scheme in $N$.

Fix a diagram decoder whose complexity is covered by the target agreement. It must cover the domain and the full elementary diagram on finite assignments, including codes for formulas. Definability of the atomic relations alone does not bound the complexity of the complete diagram as the formula varies.

Besides the ordinal $\kappa$ and small parameters $z\in M_\kappa$, the proof allows a parameter
$$
                  A^*=J(g)(\kappa),\qquad g:\kappa\to M_\kappa .
$$
This is an element of $M_\lambda$. Every $P\subseteq M_\kappa$ works by taking $g(p)=P\cap M_p$, since $J(P)\cap M_\kappa=P$. The general form uses the external embedding and the special case gives the formulation in the main draft.

Let $\mathcal B$ be a target of domain rank $\lambda$ in the required class whose diagram over $M_\lambda$ is given by this decoder at $\kappa,z,A^*$. In $M_\lambda$ form $F$ by applying the decoder over the set $M_\kappa$ with $p,z,g(p)$. If it fails to describe the diagram of a structure of domain rank $\kappa$, give it an invalidity flag. All assignment coding and satisfaction checks have rank below $\lambda$. At index $\kappa$ in the image the decoder receives exactly the target parameters and returns the valid structure $\mathcal B$. A valid $F(p)$ has domain rank **$\kappa$**. A variable requirement of rank $p$ would give image rank $\kappa$ at this index and would miss the target.

Let $T$ consist of those $p<\kappa$ for which $M_\lambda$ has cofinal maps
$$
 i:M_\kappa\longrightarrow M_s,\quad
 {\rm crit}(i)=p,\quad i(p)=\kappa,\quad
 i(g(p))=A^*,\quad M_s\prec_{\Sigma_m}M_\lambda
$$
at unboundedly many $s<\lambda$. The last condition is written internally using partial truth. The image test at $\kappa$ asks for arbitrarily high internal correct approximants $K:M_\lambda\to M_t$ with $K(A^*)=J(A^*)$. Such maps are available by agreement above the rank of $A^*$. Therefore $T\in U$.

The validity flag and membership of $F(p)$ in the prescribed class also hold on a $U$-large set. Apply $J$ to the set defined in $M_\lambda$ by those conditions, using the fixed class parameters. At the image index, $N$ regards $\mathcal B$ as a member of the class. Choose $p$ in the intersection, above the ranks of all fixed parameters. Membership of $F(p)$ then holds in $N$ by $M_\lambda\prec N$.

For $x$ in the domain of $F(p)$ send $x$ to $i(x)$. The domain test transfers by elementarity of $i$ and agreement of $M_s$ with $M_\lambda$ on the decoder. On any formula and finite assignment the same two steps give equivalence of the two diagram readings, because $i(p)=\kappa$, $i(z)=z$, $i(g(p))=A^*$, and the finite assignment maps entrywise. This proves an elementary embedding of structures. There is no evaluation of $i$ at the whole structure $F(p)$, whose domain already has rank $\kappa$.

The conclusion holds for any fixed first-order class definition evaluated in $N$ with parameters in $M_\kappa$. In a larger ambient ZFC universe the $\Pi_1$ conclusion follows too. Membership of the target descends to $N$, and membership of the smaller structure in $M_\lambda$ goes up by $\Sigma_1$ correctness of the inaccessible rank $M_\lambda$. The same unrestricted upward inference for arbitrary formulas in a larger universe would be unjustified.

For simultaneous choices at a fixed $P$ take the diagonal intersection over the small tuples as in the main draft. The externally formed family of measure-one sets has bounded rank below $\lambda$. At $\kappa$ in its image the tuples of rank below $\kappa$ are exactly the old ones and fixed. All the corresponding image sets contain $\kappa$. This establishes the diagonal assertion.


## 5. Intrinsic calibration with the rank-model axiom removed

For sufficiently high fixed $m$, clause (2) of the main draft with $A=\varnothing$, together with the inaccessible heights, already supplies the comparison over $T_\dagger$. No separate assumption that $V_\kappa\models T_\dagger$ is needed.

Take one cofinal $i:V_\kappa\to V_s$ in $V_\lambda$ with critical point $p$, $i(p)=\kappa$, and $V_s\prec_{\Sigma_m}V_\lambda$. We have $V_p\prec V_\kappa\prec V_s$ by restricting to $p$ and transferring through $i$. The target thus satisfies ZFC. Choose $m$ covering these fixed predicates.

* Existence of a child of prescribed degree $\beta$ above a supplied bound extending a supplied bounded graph. The degree is an ordinal parameter and the test is the single recursion on sets of §10 of the preceding draft.
* Existence with the child's own height as degree.
* The assertion that above every ordinal bound there is an inaccessible extendible whose rank satisfies $T_{\rm ext}^+$ by set satisfaction.

Induct on $\alpha\le s$ to establish $P_\alpha(i)$. For every $\beta<\alpha$, every $a<\kappa$ and $b<s$, $V_\lambda$ sees that $i$ itself has degree $\beta$ and extends $i|V_a$ with height above both $\beta,b$. The restriction belongs to $V_s$. Correctness reflects the existential claim into $V_s$, giving the required child. All child tests are absolute by bounded ranks. When the induction reaches $s$, use $i$ once more with the second predicate. This supplies the own-height children. Reflecting only $P_\beta$ at each earlier degree would not by itself give the last assertion.

The configuration now gives the uniform super $A_2$ assertion at $p$ in $V_\kappa$, by using an internal child and $V_\kappa\prec V_s$ for each partial truth code. The proof of §9.1 of the preceding draft gives $V_\kappa\models T_{\rm ext}^+$, using a small tower below $p$, and $V_s$ regards $\kappa$ as extendible. Use $\kappa$ in $V_s$ above each bound of $V_\kappa$, reflect existence to $V_\kappa$, then transfer the universal assertion back to $V_s$. Correctness transfers this universal sentence to $V_\lambda$. This last step matters because the desired extendible is above $s+\omega$, outside $V_s$. We obtain $V_\lambda\models T_\dagger$.


### A lower complexity bound

Already $m=2$ suffices if one uses $V_s$ as the final rank. The child-degree calculations for an embedding of height $t$ are bounded set calculations after one supplies the rank hierarchy through $t+\omega$ with a further fixed finite allowance, candidate graphs from these ranks, assignment and satisfaction tables, and the table of values for the decreasing-height recursion. These data can be quantified existentially. The hierarchy equations use at most an unbounded universal quantifier for a power-set test. The table equations quantify over smaller heights, restrictions, graph candidates, order indices and syntactic data from the bounded domains. Unbounded heights *inside a given target* are tested below that target. Existence of a child of prescribed degree, of its own full degree, or itself having cofinally many own-height children matching every bounded restriction is therefore $\Sigma_2$.

Repeat the degree induction and own-height step by $\Sigma_2$ correctness. Once $i$ has cofinally many own-height children at all restrictions, reflect the last existence assertion using $i$ itself in $V_\lambda$. We obtain an internal child $K$ in $V_s$ with that same full demand. In $V_s$ there are already unboundedly many suitable extendible witnesses by the lower-rank comparison above. Use $K$ and an extendible above its target plus $\omega$ to obtain $V_s\models T_\dagger$. This avoids transferring any unbounded-extendible assertion by $\Sigma_2$ correctness.

## 6. Adjacent degrees

Let $E_m$ denote ZFC with a single such configuration $p<\kappa<s<\lambda$, lower rank requirements and $V_s\prec_{\Sigma_m}V_\lambda$, where $\lambda$ is inaccessible. With the redundant model axiom removed, $T_m$ implies $E_m$ by taking the empty predicate in clause (2).

For $m\ge1$, assume $E_{m+1}$. The existence above $b$ of a configuration $K:V_\kappa\to V_t$ with critical point $p$, $K(p)=\kappa$, extending $i|V_a$, having the elementary inclusions and cofinality, and with $t\in C^{(m)}$, is $\Sigma_{m+1}$. Indeed $t\in C^{(m)}$ is $\Pi_m$ by [Bagaria, p. 2][Bag]. Supply the ranks, graph, finite-assignment domains and satisfaction tables existentially. The rank identities are $\Pi_1$. Finite assignment domains can be certified by a list of finite products with both directions of the recursion checked by bounded quantifiers. The satisfaction recursions and elementarity tests are then bounded or have the same existential witnesses with at most $\Pi_1$ verification.

In $V_\lambda$, $i$ itself witnesses this existential assertion. Reflect into $V_s$ for all $a<\kappa,b<s$. This gives $m$-correct approximants of $i$ relative to $V_s$. Apply §4 to $V_p\prec V_\kappa\prec V_s$, using $i$ as the external embedding. This verifies $T_m$ in $V_s$ with constants $p,\kappa$ and the derived normal measure. Uniformity over all outer scheme codes uses set satisfaction in the surrounding model. Hence
$$
              E_{m+1}\vdash R(T_m),\qquad T_{m+1}\vdash R(T_m).
$$
The reverse reflection implication over PA would violate second incompleteness if $T_{m+1}$ is consistent. This proves the adjacent comparison for all positive $m$. The separate intrinsic comparison with $T_\dagger$ above is established for $m\ge2$.

## 7. Comparison with unrestricted exact structural reflection

The unrestricted benchmark gives a single rank model of the recursive union of the $T_m$'s. Here $T_m$ omits the extra rank-model axiom, and the single-embedding hypothesis consists only of (7) in the main draft.

Start with unrestricted $\Pi_1$-ESR at some pair. Apply [Bagaria and Lücke, corrected Theorem 1.7(ii),(v)][BL] to the **least** possible lower cardinal. This gives a weakly parametrically 1-exact $\kappa$ for some $\lambda>\kappa$. The theorem need not preserve an originally supplied pair. By their corrected Definition 1.6 and the observation following it, both are inaccessible and we have a transitive $M$ containing every member of $V_\kappa$ and $\kappa$, with an elementary $j:M\to H_{\lambda'}$, $\lambda'>\beth_\lambda$, critical point $p$, $j(p)=\kappa$, and $j(\kappa)=\lambda$.

Transitivity alone does not put $V_\kappa$ itself in $M$. The true hierarchy through $\lambda$ and the satisfaction tables for its ranks belong to $H_{\lambda'}$, by the size bound. Reflect existence of the hierarchy through $\kappa$ into $M$. All its earlier powers are correct by $V_\kappa\subseteq M$ and transitivity, and the last limit gives $V_\kappa\in M$ with $j(V_\kappa)=V_\lambda$. The reflected satisfaction tables are correct by induction on formulas, with all finite assignments present. Thus $j|V_\kappa:V_\kappa\to V_\lambda$ is elementary. The critical point is inaccessible, for example by the normal measure derived at $p$ using the full subsets and sequences in $V_\kappa$.

Set $s=\sup j\,''\kappa$. Then $\kappa<s<\lambda$ by regularity of $\lambda$. There is a club of $\alpha<\kappa$ with $V_\alpha\prec V_\kappa$ by bounding witness ranks for all formula codes. Transfer each such inclusion through $j:M\to H_{\lambda'}$ using those satisfaction tables. The resulting $V_{j(\alpha)}\prec V_\lambda$ are cofinal below $s$. Hence $V_s\prec V_\lambda$, and the cofinal restriction $i:V_\kappa\to V_s$ is elementary, with $V_p\prec V_\kappa\prec V_s$. Its graph belongs to $V_\lambda$ by bounded rank.

The proof of §6 now works simultaneously for every positive $m$ using full elementarity and set satisfaction on these ranks. The same $V_s$, the same constants $p,\kappa$, and the same derived normal measure witness every degree and all outer scheme codes. This verifies
$$
    V_s\models\bigcup_{m\ge1}T_m .
$$
Proof-line induction gives uniform arithmetic reflection for that recursive union from the unrestricted benchmark. This direction of comparison does not supply unrestricted targets from F.

**Decision — continue with F.** The nearest benchmark is unrestricted exact structural reflection in [Bagaria and Lücke][BL]. The first remaining issue is removing the bounded-complexity target presentation at a single fixed pair. A separate choice of smaller cardinal for each target would change the quantifier order. No priority claim or implication to LT follows from this review.

[D]: F-bounded-embedding.md
[BL]: https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf
[Bag]: https://arxiv.org/pdf/1908.09664

