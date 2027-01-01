> **Provenance.** Imported 2026-12-31. Source: branch cardinals/full-domain-triples-program, commit 4407ff324c48, path jobs/2026-12-26-full-domain-triples/drafts/F-iterated-ineffability.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# Full-domain triples and iterated ineffability

26 December 2026 · Conditional lower-bound draft · [Program criteria][guide] · [Source drafts and audit plan][program]

**Proposed advance.** For each positive integer $r$ let $T_{\omega r}$ be ZFC plus a proper class of inaccessible $\kappa$ such that
$$
             \kappa\in\mathcal I^{\omega\cdot r}(\mathrm{NS}_\kappa)^+.
$$
Here $\mathcal I$ is Baumgartner's ineffability operator, the initial ideal is the nonstationary ideal and limit stages take unions of ideals. My proposed lower bound for the unchanged finite principle F is
$$
 \boxed{\mathrm{PA}+F\ \vdash\
 R\!\left(\mathrm{ZFC}+\{\text{the extra axiom of }T_{\omega r}:r=1,2,\ldots\}\right)}
 \tag{1}
$$
where $R$ denotes uniform arithmetic $\Sigma^0_1$ reflection. The extra axioms form a recursive **scheme**. The clean first target for a referee is the single theory $T_{\omega\cdot2}$. Section 7 gives a separation from the previous bound and between consecutive blocks. Section 8 gives stronger versions with further reflection requirements.

This uses the interpretation of [Two copies][L] §§1–6 and 7A, 7E, the pairing and decision rules of [All finite subtleties][S] §§2–5, and the corrections in the lower-bound referee report. The new parts need adversarial review. No part of the claim has been checked in Lean.

## 1. The finite problem and the new target

For every $k$, F asks for a finite table with
$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z)
$$
and a total preorder $x\le y\iff L_x^3(y)=e$, where $L_x(y)=x*y$. Mark $k$ equivalence classes below the top. Write $\delta(x)$ for the class of $x$, and $x(i)$ for its action on classes. Each increasing triple of marks $a<b<c$ has a witness with $\delta(x)=a$, $x(a)=b$, $x(b)=c$. For each $a<b<c<d$ one can choose such a witness with $x(i)<d$ for **every** level $i<c$. The witness can depend on the quadruple. Deleting 1 from the classical 32-element Laver table in residue notation gives the four-mark example in [S §1][S], with marks $0,1,2,4$ and rows $17,13,3,2$.

The extra inequality ensures $x^2(i)<d$ whenever $i<b$. That survival on unmarked points supplies the two copies of an entire earlier chain in [L §6A][L]. Here the two copies let us respond to a new list chosen after seeing the previous answer. Nothing about lists, games, ordinals, or model fragments is added to F.

In ZFC write $P_\xi(\rho,Y)$, $Y\subseteq\rho$, for the following recursion. A list $f$ gives $f(\beta)\subseteq\beta$ for $\beta<\rho$. Use total lists throughout, extending any list on $Y$ by empty sets. Homogeneity means $f(\alpha)=f(\beta)\cap\alpha$ whenever $\alpha<\beta$ are in the set.

* $P_0(\rho,Y)$ means $\rho>\omega$ is a limit ordinal and $Y$ meets every club in $\rho$.
* $P_{\xi+1}(\rho,Y)$ means that for every list there is a homogeneous $Z\subseteq Y$ with $P_\xi(\rho,Z)$.
* At positive limits require all earlier properties.

For regular uncountable $\rho$ this is precisely membership in $\mathcal I^\xi(\mathrm{NS}_\rho)^+$, using the conventions in [Cody–Holy][CH] and [Holy §4][Holy]. We have also defined the recursion on smaller ordinals to simplify reflection. Each predicate is upward closed in $Y$. The predicates decrease with $\xi$ by induction, using the empty list and upward closure. We only need indices $\omega b+n$ with $b,n\in\omega$, represented by pairs, and the recursion is one fixed set-theoretic definition.

**Operational reading of $\omega\cdot2$.** An opponent announces a finite number of moves. At each move the opponent chooses a list after seeing all earlier answers. Answer by shrinking the current set to a homogeneous subset. When the first block ends, the opponent can announce a fresh finite number of moves depending on the actual outcome, and play continues on the surviving set. The final set must be stationary. In ZFC the recursion is exactly the condition for being able to answer all such challenges. Indeed $P_{\omega(b+1)}$ is the conjunction over $n$ of $P_{\omega b+n}$. Zero-length blocks may be omitted. A single predetermined bound on the sum of the two lengths would lose the limit step.

## 2. Inputs and conventions for the proof

Use the arithmetic satisfaction construction $\mathcal H$ of the two drafts. All model language below is shorthand for that construction and its fixed formula translations. Put
$$
 N_c\prec N_d,\qquad
 \kappa=\mathrm{Ord}\cap N_c<\lambda=\mathrm{Ord}\cap N_d,\qquad
 M=L^{N_c},\quad W=L^{N_d}.
$$
The two segments satisfy ZF, are transitive in the ambient Zermelo interpretation $V$, have the same numbers, and contain all ambient subsets of each of their sets. $M\prec W$ by relativization. Both satisfy ZFC. In particular
$$
                           M=(V_\kappa)^W.                      \tag{2}
$$
For $\alpha<\kappa$, the unique rank segment at $\alpha$ computed by $M$ is the same set in $W$ by elementarity and transitivity. Every set of $M$ has some such rank bound there. This proves (2) without a condensation argument. Inaccessibility of $\kappa$ in $W$ follows already from the finite-tuple argument in [S §8][S], or from the first positive stage below. Both heights are limits above $\omega$.

We use these precise features of the finite calculus.

1. At a cell $t=c,d$ a qualified well-founded label can code a specified subset of $N_t$ by comprehension on all old representatives. Objects strictly below $c$ are called old. Use the endpoint convention $p_c\le a_c$, the restricted rollback and the revised first bit of [L §6B][L]. In the recording tests require visibility through the query coordinate $t_2$, and check the last admissibility condition on fully qualified triples including the recording label.
2. A qualified input at $c$ can be paired with an input at $d$ at cost one last edge, retaining previous pairs. The operation transports $d$ too. Agreement for any fixed finite collection of formulas about paired inputs, with the distinguished cell changed and with arbitrary old parameters, costs a bounded number of initial edges by [S §3][S]. For member tests this gives $X'\cap N_c=X$ on valid codes in the semantic verification of a rule. Agreement on a formula of $t$ never holds the other cutoff fixed as an extra parameter.
3. In $\mathcal H$ we may verify a rule with premises $\Gamma(u)$ and conclusions $\Delta(u,w)$ on names. If each named input meeting the premises has named witnesses, the outer command $[u;\Gamma(u),[w;\Delta(u,w)]]$ is selected. It can be used on later, unnamed inputs at cost one last edge by [S §5][S]. An impossible instance gives $[u;\Gamma(u)]$ and needs no edge to contradict at the identity. Each binding includes sorts, cell restrictions and qualifications. Each requested sign or literal test in the output is supplied separately. In particular, we never split a signed conjunction at a finite column.
4. The tests in an outer rule may mention both cutoffs. Only the formulas compared for agreement have to be single-cutoff formulas with paired and old arguments. The distinction is essential below. No operation on all the labels of $\mathcal H$ is assumed to exist.

## 3. Keeping the answer constructible

This is the first main change. Instead of transferring an ambient stationary set down to $W$, require each new answer to be in $W$ as it is formed.

Use a code at $c$ for a list $f\in W$ on $\kappa$, with entries $\langle\beta,\eta\rangle$ for $\eta\in f(\beta)$. Absence of all entries in a row denotes the empty set. The entries are old. For a code $u$ at $t$, let $\operatorname{Local}(t,u)$ say that for every $\alpha$ below the height of $N_t$, the part of its entry relation with first coordinate below $\alpha$ belongs to $L^{N_t}$. This single formula makes sense with the full code external to that segment.

For a lower list in $W$, $\operatorname{Local}(c,u)$ holds. Each restricted relation is in $W$ and has rank bounded below $\kappa$ by the bound on its coordinates. Apply (2). Pair $u$ with $u'$ and obtain agreement for validity as a list and for Local. At the upper cutoff use Local at **$\kappa+1<\lambda$**. Thus
$$
                         A=f'(\kappa)\in W.                     \tag{3}
$$
This argument only uses the bounded upper relation in $W$. The whole upper list need not belong to $W$. Restriction at $\kappa$ alone would miss exactly the row required.

For $Y\in W$, $Y\subseteq\kappa$, put
$$
                       Z=\{\beta\in Y:f(\beta)=A\cap\beta\}.      \tag{4}
$$
Now $Z\in W$ by Separation there and $Z$ is homogeneous. In particular, if $f$ witnesses failure of $P_{\xi+1}(\kappa,Y)$ in $W$, then $P_\xi(\kappa,Z)$ fails in $W$.

Use a state code $x$ for two subsets $(Y,B)$ of the height, with two tags. $B$ starts empty and stores the last answer's defining subset. The next state $z$ codes $(Z,A)$. An upper state **hits** when its first set contains $\kappa$. Suppose $x'$ hits. Pair $z$ with $z'$ and transfer equation (4) jointly for $x,u,z$. Membership agreement gives $A'\cap\kappa=A$. At $\beta=\kappa$ in the upper equation,
$$
                      f'(\kappa)=A=A'\cap\kappa.
$$
Hence $z'$ hits. Equation (3) relating the two cutoffs is used only in the rule verification. We transfer (4), which uses just one cutoff. This is why we can discard $u,u'$ and $x,x'$ and allow the next challenge to depend on all of $Z$.

## 4. Fixed rules for the descent

Here is the interface to [S §§5–7][S] in enough detail to specify the new commands. Let $\operatorname{Fail}(c,d,x,b,n)$ assert lower state validity, $Y,B\in W$, and
$$
                        W\models\neg P_{\omega b+n}(\kappa,Y).
$$
This uses a fixed formula relativized to the constructible class of $N_d$. No varying satisfaction predicate for $W$ occurs. An active state consists of its pair, the Fail sign, agreement tests on state validity and membership, the hit sign on $x'$ and the literal bottom inputs $b,n$. The pairing itself is retained finite data. In checking a rule on names, validity at the upper end follows from lower validity and the agreement commands. We do not presume the corresponding positive sign at a finite column.

**Start.** Given a counterexample for $\omega r$, name $x=(\kappa,\varnothing)$, the failure with $(b,n)=(r,0)$, the full-reservoir assertion and all sorts, qualifications, cell tests and numeral computations. Pair $x$, obtain the state agreements and agreement on fullness. The outer rule gives the hit sign since the upper reservoir is $\lambda$.

**Limit.** On an active state with $b>0,n=0$, choose $a$ with $a+1=b$, and $m>0$ such that Fail holds with $(a,m)$ for the same state. Such a witness exists in $W$ by cofinality of these indices in $\omega b$ and monotonicity. Return the literal predecessor, positivity, the new Fail sign, and bottom labels and graph tests for
$$
                                p=K(m+2).
$$
Use full addition and multiplication graphs, including all numerals and intermediate values. $K$ is the fixed constant of §5. This is an instance of the ordinary one-edge witness rule on names, where arithmetic is total. It creates the numerical support for the next block. Keep the same hit and pair.

**Successor.** On an active state with $n>0$ do the following.

1. Use a witness rule to get $l$ with literal $l+1=n$ and a label $u$ in $c$ for a list in $W$ witnessing failure at $\omega b+l+1$. Output the bad-list assertion, ordinary list validity and Local separately. Pair $u$ and obtain the two list agreements of §3.
2. Use a witness rule to get $z=(Z,A)$ in $c$ with the new Fail sign at $(b,l)$, the equation defining $A$ from $u'$ at $\kappa$, and (4) as separate tests. In the verification on names, (2)–(4) provide the required sets of $W$ and comprehension supplies the label.
3. Pair $z$. Obtain the state agreements and joint agreement for (4). A rule with no new variables returns the new hit by the last calculation of §3. Keep the new active state.

**End.** At $(0,0)$ failure gives a club $C\in W$ disjoint from $Y$. In a witness rule output a lower club code and the avoidance assertion. The club is still closed unbounded in $V$ by its ordinal definition. Pair the code, obtain old membership agreement and transfer the club and disjointness assertion jointly with the state. The upper club $C'$ has $C'\cap\kappa=C$. Closure puts $\kappa$ in $C'$, contradicting the hit. Use the no-instance command here.

The verifications refer to named tuples only. The actual run uses the selected outer commands, including the no-instance command, on whatever inputs the preceding steps have supplied. This avoids a choice of representatives compatible across an unbounded play. There are at most three active pairs in a successor calculation.

## 5. Paying for fresh finite lengths chosen during play

The second main change is to permit more than one drop of height. For a trial of full height $H$, keep the numerical domains and action monoid of [L §2][L] unchanged. Thus $e(n)$ minimizes the endpoint of an $n$-edge chain of height $H-1$ from the truncated base, using all actions. The actual admissible actions on labels fix through $B_H$.

For each $7\le h\le H$, call a height-$h$ column $T$ available if $T_0>B_H$ and $B|_h\to T$, with truncation retaining indices $0,\ldots,h$. Use the last label admissibility filter of [S §2][S] at **all** these heights in the same enumeration. At each height forbid simultaneous rejections on fully qualified triples, and simultaneous readings on those triples when there is a successor of that height. Here are the checks on this change.

* Availability is preserved by truncation and by admissible action. Use $J\triangleright Q$ for a transported edge witness, since $J$ fixes the base. Witnesses for edges between available columns themselves fix through $B_H$.
* The verification for a record at each height uses eligibility through index six. Simultaneous readings and a successor store the first bit there, contradicting the passed rejection. Simultaneous rejections imply rejection of the second storage test, contradicting the second bit via eligibility. This is the same pointwise verification as [S §2][S], with the endpoint repair in [L §6B][L]. The slot recursion is still by time and lower cells. The tests use no changed numerical domain. We prove comprehension and carry out the selection on long full chains only.
* Agreement, pairing and the outer rule need height only above a fixed rank threshold. For their applications retain the required past columns $O,PO$ and the two edges to the present, and all pairs and tests. Earlier record-construction obligations of the full trial are not required on the shorter chain.

**Restart lemma.** At the current available height $h$ suppose the number $p$ is present at $T_0$. Then there is a chain of $p$ edges of height $h-1$ starting at $T|_{h-1}$, with last entry below $T_h$.

Take the minimizing height-$(H-1)$ chain for $p$ and truncate it to $h-1$. Its last coordinate is at most $e(p)<T_0$. Act on that numerical chain by the position-$h$ witness $Q$ of $B|_h\to T$. Its initial column becomes $T|_{h-1}$ and its endpoint is bounded by
$$
                        Qe(p)<QT_0\le QT_{h-1}\le T_h .
$$
The starting column is available by truncation, and the rest by composition. The witness $Q$ need not be admissible for labels. It acts solely on the numerical chain. The data at the present start are simply retained on the shorter prefix. Truncate the past columns as well. All needed tests persist because their ranks are covered, and the pair representations and time coordinates are unchanged.

**Budget.** Let $a\ge1$ bound the initial edges for any parallel group of agreements above, with formulas fully expanded. For example use the bound from [S §7][S] at the maximum comparison depth. Take $K=2a+10$. After fixing $K$ take $h_*$ at least seven and strictly above all ranks needed for the comparisons, compressions, qualifications, numerical tests and commands, allowing the spare position of [S §3][S]. The number $a$ depends only on the compared formulas, which omit the budget graph. For example if $d_0$ is their maximum expanded depth, one can take $a=u_{d_0}+2$ with $u_0=1$ and $u_{i+1}=4u_i+5$ as in [S §7][S].

| Action | Maximum edges |
|---|---:|
| Start, including one pair and the hit rule | $a+2$ |
| Limit, including choice of the next length and its budget | $1$ |
| One successor, two pairs, two agreement groups and three rules | $2a+5$ |
| End, one witness, one pair and one agreement group | $a+2$ |

Choose the original height at least $h_*+r$ and the original length at least $a+4$. Take a common full realization of the named start, numeral graph and the fixed commands. The numeral $r$ is pinned by its full successor calculation. A limit rule removes one edge and supplies $p$ in the new start's domain. If $m$ was actually assigned $q$, then $p$ has actual value $K(q+2)$. Apply the restart lemma, spending one height and discarding any unneeded old future. There is room because
$$
                q(2a+5)+(a+2)+1<K(q+2).
$$
After exactly $q$ successor steps the residual is zero by literal successor and positivity tests. All transports preserve numbers. Either end, or take the next limit rule and restart from the new start. No advance bound on the next assigned length is used. The descent uses exactly $r$ height drops. The proof is nested induction in the surrounding PA on the number of blocks and the actual assigned residual, using a single finite table. It does not posit a descending sequence of ordinals in an externally well-founded model.

## 6. Quantifiers and arithmetic reflection

For every supplied numeral $r>0$ the argument rules out failure at $\kappa$ in $W$. For every $\alpha<\kappa$, $\kappa$ therefore witnesses in $W$ the existence above $\alpha$ of an inaccessible satisfying the required predicate. Inaccessibility also follows directly from $P_1$. A singular or noninitial limit above $\omega$ has a cofinal club of order type $\mu=\operatorname{cf}(\kappa)<\kappa$ above $\mu$. Use the singleton of the club index as the list value there. No two club points agree, whereas a stationary homogeneous set meets every tail of the club. A failure of strong limit similarly gives an injection into $\mathcal P(\tau)$ for some $\tau<\kappa$ and incompatible values on the tail above $\tau$. By $M\prec W$ the required proper-class axiom holds in $M$.

Use one fixed formula for the iteration with a numeral argument, and accept its positive numeral instances by a primitive recursive axiom test. In a purported proof of a false halting assertion, every additional axiom line has a specified numeral. The verification above works uniformly on each such line. One may take the maximum numeral in the proof for the *height threshold* and realize the finite requirements as needed. There is a single selection construction, with the all-heights filter independent of the supplied proof. The ZFC axiom lines and logical steps use the uniform relativization and proof transformation of [L §7E][L] and the audit's proof-code templates. Induction on proof lines gives the false halting assertion in the common bottom arithmetic, contradicting bounded-computation agreement. This is the proposed proof of (1).

Each finite length chosen within a block ranges over all internal naturals. The number of blocks is pinned by a numeral from the outer proof. In particular (1) does **not** assert a single cardinal positive at $\omega^2$, or even prove here the one internal sentence quantifying over all possible block counts. The required initial height could depend on a value only assigned after the height has been chosen.

## 7. How much stronger is the new bound?

This section is ordinary ZFC, independent of the interpretation. Write $T_\xi$ for the proper-class assertion of §1 with index $\xi$ together with ZFC. Let $D(\rho)$ assert simultaneous $m$-subtlety for all positive finite $m$, and let $D_*(\rho)$ strengthen it by requiring the homogeneous tuples to consist of $D$-points. The previous $T_\star$ is ZFC plus a proper class of $D_*$-points.

### 7.1. Recovering higher arities from adaptive singleton lists

An $m$-list assigns $f(s)\subseteq\min s$ to each $m$-element subset of $\kappa$. Homogeneity means agreement below the lesser minimum for every pair of values. Subtlety of degree $m$ asks for a homogeneous $(m+1)$-tuple in every club. See [Friedman §1][Friedman].

For regular uncountable $\kappa$, intersecting a $P_\xi$-positive set with a club preserves positivity. For zero this is the club intersection fact. At a successor use a homogeneous witness and intersect it with the club by induction. Limits follow directly.

For such $\kappa$, $P_{\xi+m}(\kappa,Y)$ gives, for every $m$-list, a homogeneous $H\subseteq Y$ with $P_\xi(\kappa,H)$. For $m=1$ this is the definition. For $m>1$ fix an injective coding of $(s,\eta)$, $s\in[\kappa]^{m-1}$, $\eta<\kappa$, into $\kappa$. Restrict to the club of infinite ordinals closed under coding. At $\beta$ there form the singleton-list value coding the entries
$$
           (s,\eta),\quad s\in[\beta]^{m-1},\quad
                             \eta\in f(s\cup\{\beta\}).
$$
Take a homogeneous set $U$ there with $P_{\xi+m-1}$. For each $s$ the value $f(s\cup\{\beta\})$ is independent of $\beta\in U$ above $s$, by closure and agreement. These values form an $(m-1)$-list. Apply induction on $U$, then remove maxima to check homogeneity for $f$. This proves the assertion uniformly in $m$.

In particular $P_\omega(\kappa,Y)$ gives a stationary homogeneous subset of $Y$ at each finite arity separately. Intersecting with a club and taking $m+1$ points gives the finite tuple there.

### 7.2. A reflection lemma for the iteration

Here is the countable-index portion we need of the argument in [Cody–Holy, Theorem 3.8][CH]. We include the proof to track indices and avoid relying on the stronger indescribability conclusion there.

Let $\kappa$ be regular uncountable and $\xi<\omega^2$. If $P_{\xi+1}(\kappa,Y)$, then for **each** list $f$ there is $\beta\in Y$ such that
$$
 Y_\beta=\{\eta\in Y\cap\beta:f(\eta)=f(\beta)\cap\eta\}
                  \quad\text{satisfies}\quad P_\xi(\beta,Y_\beta).
 \tag{5}
$$
We may first intersect $Y$ with a club of limit ordinals above $\omega$ closed under the finite-tuple coding in the argument. A homogeneous set for a coded list then gives agreement on each tagged component on the smaller domain. Fixed countable choices can be coded by distinct naturals. All witnesses for a thinned $Y$ also work for the original $Y$ by upward closure.

* **Zero.** Otherwise choose at each $\beta\in Y$ a club $C_\beta$ in $\beta$ missing $Y_\beta$. Combine $f(\beta)$ and $C_\beta$ into one list. Obtain a stationary homogeneous $H$. Take $\eta<\beta$ in $H$, both limit points of $H$. Then $C_\beta\cap\eta=C_\eta$ is unbounded in $\eta$, so $\eta\in C_\beta$. But $\eta\in Y_\beta$, a contradiction.
* **Successor $\xi=\nu+1$.** If (5) fails, choose at each $\beta\in Y$ a list $g_\beta$ on $\beta$ witnessing failure of $P_{\nu+1}(\beta,Y_\beta)$. Code $f(\beta)$ together with the entry relation of $g_\beta$. Obtain homogeneous $H\subseteq Y$ with $P_{\nu+1}(\kappa,H)$. The $g_\beta$ for $\beta\in H$ cohere and paste into a list $g$ on $\kappa$ since $H$ is unbounded. Apply (5) at $\nu$ to $H,g$. For some $\beta\in H$ the agreeing predecessors in $H$ form a $P_\nu$-positive set in $\beta$. It lies in $Y_\beta$ by $f$-homogeneity of $H$ and is homogeneous for $g_\beta$ by pasting. This contradicts its choice.
* **Limit $\xi$.** Under failure choose $\nu_\beta<\xi$ witnessing failure at $\beta$. Code the index together with $f(\beta)$. There is a homogeneous $H$ with $P_\xi(\kappa,H)$, so the index is constant, say $\nu$. Use $P_{\nu+1}(\kappa,H)$ and (5) at $\nu$ for $f$. The agreeing predecessors in $H$ are a subset of the original $Y_\beta$, a contradiction.

In particular the empty list and arbitrary tail clubs give unboundedly many $\beta<\kappa$ with $P_\xi(\beta,\beta)$. For $\xi\ge1$ these $\beta$ are inaccessible by the direct argument in §6.

### 7.3. Rank models and strictness

If $P_{\omega+1}(\kappa,\kappa)$, let $E=\{\beta<\kappa:P_\omega(\beta,\beta)\}$. Its complement fails $P_{\omega+1}$ by (5) for the empty list. Fix a list witnessing that failure. Code this list together with one bit recording membership in $E$, above a club of coding closure points. A homogeneous set with $P_\omega$ lies entirely on one side and cannot lie on the complement. Thus $P_\omega(\kappa,E)$. By §7.1, $\kappa$ satisfies $D_*$, since each point of $E$ satisfies $D$.

Now a $P_{\omega\cdot2}$ cardinal has $P_{\omega+2}$ and therefore unboundedly many $P_{\omega+1}$ cardinals below it. The inaccessible rank $V_\kappa$ satisfies $T_\star$. All definitions at smaller ordinals agree there, as the lists, power sets, clubs and the bounded recursions are present. Likewise a $P_{\omega(r+1)}$ cardinal has $P_{\omega r+1}$ and hence $V_\kappa\models T_{\omega r}$.

Set-model soundness with unchanged arithmetic gives
$$
 T_{\omega\cdot2}\vdash R(T_\star),\qquad
 T_{\omega(r+1)}\vdash R(T_{\omega r})\quad (r\ge1).
$$
ZFC verifies all internal ZFC axiom codes for an inaccessible rank by set satisfaction, using regularity to bound the ranks of functional images. Arithmetic agreement is uniform by induction on bounded formulas. Ordinary proof translation gives the corresponding forward implications between reflection sentences over PA. If the stronger theory in a comparison is consistent, the reverse implication over PA would let that theory prove its own consistency, contrary to Gödel's second incompleteness theorem. This proves a genuine increase already at the two-block benchmark. It does not locate the least index giving such an increase.

## 8. Further consequences of the same proof

The following can be reviewed separately. Neither is needed for (1) or its separation.

### 8.1. Requiring reflection in the last surviving set

In the recursion replace $P_0(\rho,Y)$ by the conjunction of stationarity and the following form of [Rathjen's shrewdness condition][shrewd] with the reflecting point required in $Y$.

For each formula code $i$ for $\varphi(u,v)$ and $A\subseteq V_\rho$, if $V_\gamma\models\varphi(A,\rho)$ for some $\gamma>\rho$, then for some $\beta\in Y$ and $\beta<\eta<\rho$,
$$
                         V_\eta\models\varphi(A\cap V_\beta,\beta).
$$
Write $P^s_\xi$ for the resulting recursion. The condition is one formula via satisfaction of set-sized structures. The same proof gives (1) with $P^s$ throughout. Here is the extra terminal rule.

If failure at zero in $W$ is due to nonstationarity, use the old End rule. Otherwise take $i,A$ witnessing failure in $W$. By (2), $A$ is a subset of $M$ and can be coded at $c$ as a set of old objects. At cutoff $t$ with state $x$ and parameter code $u$ use the single-cutoff assertion
$$
  \forall\beta\in Y_x\quad
  \neg\big[\exists\eta>\beta\
       (V_\eta\models\varphi_i(A_u\cap V_\beta,\beta))\big]^{L^{N_t}}.
 \tag{6}
$$
The outer quantifier uses the decoded state. Form the intersection with the local rank segment **before** evaluating the bracket, and require the intersection to be in $L^{N_t}$ as part of the assertion. At $c$ this requirement holds since $A\in W$ and the restrictions have rank below $\kappa$. Formula (6) holds at $c$ because $\eta$ in $M$ ranges below $\kappa$ and its rank segments agree with $W$.

The witness rule outputs the lower code, the number, the sign of (6) and a separate two-cutoff sign asserting the original existence in $W$ at $\kappa,A$. Pair $u$ and obtain membership agreement, parameter-code validity and joint agreement on (6) with the state pair. At the upper cutoff the hit allows $\beta=\kappa$. The upper parameter restricted to $(V_\kappa)^W$ is exactly $A$ by (2) and old membership. Now (6) denies the existence in $W$ just supplied. Use a no-instance command. To implement the two alternatives within the witness rule, output a literal bottom bit and the two separately signed conditional conclusions with their corresponding codes, providing dummy codes for the unused branch. The no-instance and agreement rules can be guarded by the bit. This uses one witness rule and one pair on either branch. The formula number is data in the fixed set-satisfaction formula.

### 8.2. A diagonal iteration across smaller cardinals

Fix a supplied block count $r$ and put $\xi=\omega r$. Use $P$ or $P^s$ here. For any fixed formula $\psi(\beta,U)$ and any binary relation $U\subseteq\kappa\times\kappa$ in $W$, the proof allows the stronger start
$$
 W\models\psi(\kappa,U)\quad\Longrightarrow\quad
 W\models P_\xi\big(\kappa,\{\beta<\kappa:\psi(\beta,U\cap(\beta\times\beta))\}\big).
 \tag{7}
$$
Indeed the displayed reservoir in $W$ equals the reservoir evaluated pointwise in $M$ by elementarity, since each restriction is old. Pair the code for $U$ as well as the initial state. Transfer the defining assertion for the reservoir evaluated pointwise in $L^{N_t}$, requiring the small restrictions to belong there. Old membership agreement recovers $U$ at $\kappa$ from the upper code. The premise $\psi(\kappa,U)$ in $W$ is a separate two-cutoff sign. This gives the hit at initialization and costs just one additional pair and a fixed agreement allowance. As in (6), the defining assertion only quantifies externally over the points and uses the small restrictions inside the class. This verifies (7) uniformly over relation inputs. No variable truth predicate for $W$ is used.

For a well-order $U$ on a subset of $\rho$, written with a reflexive order relation to retain singleton domains, define $G(\rho,U)$ recursively in $\rho$ by requiring $\rho$ to be inaccessible and
$$
 P_\xi\left(\rho,
  \left\{\beta<\rho:\ \forall i\in\operatorname{dom}(U)\cap\beta\
      G\big(\beta,(U|_\beta)_{<i}\big)\right\}\right).
$$
Here $U|_\beta=U\cap(\beta\times\beta)$ and the subscript takes the strict initial segment before $i$. This is a fixed formula using ordinary set recursion on all such relations at each smaller ordinal. If treating $r$ as a numerical input, compare it as an old parameter. There is no same-height recursion in the definition.

In $W$ take any $U$ on a subset of $\kappa$. By induction over its initial segments $J$, all $G(\kappa,J)$ hold. When all strict predecessor segments satisfy $G$ at $\kappa$, apply (7) to the predicate in braces for $J$. The hypothesis at $\kappa$ is exactly the collection of earlier induction conclusions. This works also for the empty and full orders. The induction takes place in $W$ on a single statement already established uniformly for all codes, so it covers every order type below $(\kappa^+)^W$.

Put $E_\xi(\rho)\equiv\forall U\,G(\rho,U)$ with well-orders on subsets of $\rho$ understood. A last use of (7), ignoring its relation argument, gives
$$
             P_\xi(\kappa,\{\beta<\kappa:E_\xi(\beta)\}).
$$
Reflect the whole assertion together with $E_\xi(\kappa)$ above each old bound into $M$ as in §6. The well-order iteration is **across smaller cardinals**. It does not assert $\mathcal I^{\kappa^+}$ positivity on a fixed $\kappa$. The latter would require a different argument.


## 9. Checks, vulnerabilities and next target

**Finite check.** For cutoffs $n=1,\ldots,5$ I exhaustively tested 2,131,016 instances of (3)–(4). For each list $f'$ on $n+1$, each $Y\subseteq n$ and each of the two extensions $A'$ of $A=f'(n)$ to $n+1$, put $Y'=Y\cup\{n\}$. Compute $Z$ and $Z'$ by (4) in the respective domains. In every case the sets were homogeneous and $Z'=Z\cup\{n\}$. Flipping bit 0 of $A'$ or deleting $n$ from $Y'$ lost the hit in every case. The counts by cutoff were 8, 64, 1,024, 32,768 and 2,097,152. This is a check of the entry calculation only. The sets in the interpretation, the existence of pairings and the support lemma receive no computational verification from it.

**First attempts at refutation.**

1. Check that agreement for Local uses the single-cutoff definition and that the restriction at $\kappa+1$ really is in $W$. The lower restricted relation could fail to be old if the code were to include an unbounded parameter in every entry. Use just the displayed ordinal pairs.
2. At the first reset of the two-block case, check that the new budget is an actual present bottom label at the transformed start, and that its supporting chain is obtained by truncating the original minimizing chain *before* transport. No old suffix is preserved or needed after this reset.
3. Recheck simultaneous legality at all heights, especially the storage of the first bit when the shorter column has a shorter successor but no full successor. The argument must use the actual shorter successor for storage. Check that no step asks a rank-$h$ command to persist after truncation to $h-1$.
4. Audit the outer proof-code induction separately from the iteration inside $W$. For the scheme the input proof fixes all its block numerals, even when these are nonstandard in the surrounding arithmetic. Replacing that fact by an unbounded quantifier of the bottom interpretation would leave a gap.
5. Try to lower the assumed upper bound independently. This proof uses exactly the two-copy input from F. It supplies no reversal from the theories in (1).

**Where to push.** The missing uniformity is now quite specific. A challenger can name the length of the next block late, but the height reserve for the *number* of blocks is still committed early. For $\omega^2$, find a way to pay for a newly named number of restarts while retaining the same pair and the fixed commands. A separate obstruction to a measure is that a move pairing a fresh subset can move the target cutoff. Even arbitrarily many compatible finite decisions would not yet provide a measure as a set. This draft does not establish complete ineffability, an infinite homogeneous sequence across all arities, Ramsey strength or measurability.

[guide]: ../../../../method/criteria.md
[program]: ../README.md
[L]: F-two-copies-Mahlo.md
[S]: F-all-finite-subtleties.md
[CH]: https://arxiv.org/pdf/2105.01776
[Holy]: https://www.dmg.tuwien.ac.at/holy/operators.pdf
[Friedman]: https://cpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/subtlecardinals-1tod0i8.pdf
[shrewd]: https://arxiv.org/pdf/2107.12722

