> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-hod-and-hugeness, commit fb206e07d838, path jobs/2026-12-27-f-hod-and-hugeness/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for two claims. Display (1), that T_\* with the HOD Hypothesis proves that there is a transitive set model of ZFC with a proper class of superhuge cardinals, and the implication in PA from R(T_\*) to the disjunction (§4, the display before (7)), are checked by a second reader (two reports, both by Claude, claude-opus-5-6). Displays (2) and (7), which start from F, stay draft: they rest on the draft lower bound for T_\*. §§5 and 6 stay draft. Changes at import: 6 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-f-hod-hugeness-dichotomy-summary.md](../../../reviews/2026-12-31-claude-f-hod-hugeness-dichotomy-summary.md), for those two claims only.

# How close is F to reflection for a huge cardinal?

27 December 2026 · Paper proofs and open case · [Project criteria](../../../method/criteria.md)

## Main conclusion

Write $R(T)$ for uniform arithmetic $\Sigma^0_1$ reflection. Write HH for the **HOD Hypothesis** that there are arbitrarily large regular cardinals which are not $\omega$-strongly measurable in HOD. HOD is the class of hereditarily ordinal-definable sets. Use the following theories.

* $T_*$ is the ZFC lower theory of [Truth above the first image, §4][T].
* $S$ is ZFC with a proper class of superhuge cardinals. Superhuge means huge with arbitrarily high targets.
* $H$ is ZFC with one huge cardinal.

The new comparison in §§1–4 is

$$
       T_*+\mathrm{HH}\ \vdash\
            \text{there is a transitive set model of }S .
 \tag{1}
$$

Using the [previous paper proof][T] of $\mathrm{PA}+F\vdash R(T_*)$, the resulting **unconditional disjunction** over the comparison base is

$$
 \boxed{\quad\mathrm{PA}+F\ \vdash\
         R(S)\ \lor\ R(T_*+\neg\mathrm{HH}).\quad}
 \tag{2}
$$

In particular a failure of the desired $R(H)$ in the presence of F would entail arithmetic soundness for a theory with a proper class of extendibles **and failure of HH**. We have no proof eliminating that possibility. An external assertion that HH holds in the background universe does not automatically give it in a model produced by the finite interpretation.

There is a second approach in §§5–6. A single suitable stationary partition in the choiceless construction suffices for $R(H)$, even if the partition appears only after small forcing. This gives a concrete local target without having to recover the whole power set after the iteration for Choice.

**Status.** These are mathematical drafts. Sections 1–4 can be checked without the label and forcing machinery. The implication starting from F inherits the unformalized interpretation, homogeneity, and PA proof translation of [the lower paper][T]. The second approach uses the [endpoint and coverage paper][K]. I have not independently verified the entire earlier chain. No strengthening of F is assumed.

## 1. The finite problem and the ZFC input

A finite nonempty algebra has $e*x=x$, $x*e=e$, and $x*(y*z)=(x*y)*(x*z)$. Require $x\preceq y$ iff $L_x^3(y)=e$ to be a total preorder, where $L_x(y)=x*y$. Write $\delta$ for the quotient to levels. The induced action is $x(\delta(y))=\delta(x*y)$, well defined by the identities. F asks for arbitrarily many marked levels below $\delta(e)$. Each three marks $a<b<c$ require some row $x$ with

$$
                   \delta(x)=a,\qquad x(a)=b,\qquad x(b)=c .
$$

For each fourth mark $d>c$ some such row must also satisfy $x(i)<d$ at every realized level $i<c$. Removing 1 from the size-32 residue Laver table gives an example at $0,1,2,4$ with $e=0$ and rows $17,13,3,2$ in lexicographic triple order. The [construction without the interval test][bare] shows what is lost if one keeps only the three prescribed values. The full interval permits comparisons on generated levels, including inputs reached after using another row.

Here is the exact part of $T_*$ used below. For arbitrarily large inaccessible $a$ and, for each such $a$, arbitrarily large inaccessible $b>a$, there are witnesses as follows.

1. A single graph is elementary from $V_b$ into $V_d$ for unboundedly many extendible $d$, with critical point $a$ sent to $b$. This is $\Phi(a,b)$ in [the full-rank paper][F].
2. For $t=a,b$ let $s(t)$ be the first inaccessible $c>t$ with $V_t\prec V_c$. There are fixed families $V_t\subseteq B_t\subseteq\mathcal P(V_t)$, each containing all subsets of $V_t$ definable over $V_{s(t)}$ from $t,B_t$ and finitely many elements of $B_t$.
3. For each $x\in V_b$ one can choose a map $J:B_a\to B_b$ whose restriction to $V_a$ is elementary into $V_b$, hits $x$, and sends its critical point $r$ to $a$. For every formula and every finite tuple of elements of $B_a$,

$$
 V_{s(a)}\models\varphi(a,B_a,\vec z)
 \quad\Longleftrightarrow\quad
 V_{s(b)}\models\varphi(b,B_b,J\vec z).
 \tag{3}
$$

These clauses follow from the stronger covering of all members of $B_b$ in [§4][T]. If using the latter clause, a preimage of $x\in V_b$ belongs to $V_a$ by (3). We do not require $J$ to act on every subset of $V_a$.

### Locating the HOD Hypothesis

The graph in clause 1 gives $V_a\prec V_b$ by restriction and pointwise fixation. Transfer of this inclusion formula by formula gives $V_b\prec V_d$ for each indicated $d$. We use the classical fact that an extendible cardinal belongs to $C^{(3)}$, i.e. its rank is $\Sigma_3$-correct (Kanamori, Proposition 23.15, also [Osiński, §1.3][O]). Consequently $V_a\prec_{\Sigma_3} V$. The assertion that a given cardinal is extendible is $\Pi_3$. For each ordinal input the existence of a higher rank and the elementary map is $\Sigma_2$, by supplying the hierarchy and the satisfaction calculations with universal verification of fullness. Hence $V_a$ sees a proper class of extendibles, and we can choose $\delta<a$ extendible there and in $V$. Both $V_{s(a)}$ and $V_{s(b)}$ see the same $\delta$ as extendible since $V_a$ is elementary in each.

We spell out why HH in (1) reaches these ranks. By [Woodin, Davis and Rodríguez, Theorem 19][W], in the presence of $\delta$ extendible, HH is equivalent to singular cardinals above $\delta$ remaining singular in HOD with successor computed correctly. This test is $\Pi_3$ with parameter $\delta$.

Indeed for each singular cardinal $\xi>\delta$ require an OD cofinal map into $\xi$ from a smaller ordinal. For every ordinal $\eta$ admitting a surjection from $\xi$ require such an OD surjection. These maps between ordinals are hereditarily OD when OD. The second clause is precisely agreement on the successor cardinal since $\xi$ is already a cardinal of HOD. OD is $\Sigma_2$ by local definitions in a supplied rank, so the requested existence tests are $\Sigma_2$. Failure has a witness consisting of the ordinals, a cofinality witness and, when relevant, an ambient surjection, with cardinality of $\xi$ checked by a $\Pi_1$ condition and nonexistence of the required OD map by a $\Pi_2$ condition. Thus failure is $\Sigma_3$.

It follows that HH holds in $V_a$ under the hypothesis of (1), hence in both larger test ranks by elementarity. For the rest of the proof it is enough simply to assume HH and an extendible $\delta$ in $V_a$, together with (3) and the indicated elementary inclusions.

## 2. Agreement of the two HOD computations

Put
$$
       W_0=V_{s(a)},\qquad W_1=V_{s(b)},\qquad
       N_i=\mathrm{HOD}^{W_i},\qquad N_*=\mathrm{HOD}^{V_a}.
$$
Here $s(a)\le b$ since $V_a\prec V_b$. By definability of HOD and $V_a\prec W_i$,
$$
        N_0\cap V_a=N_*=N_1\cap V_a,\qquad N_*\prec N_i .
$$

We need agreement one power set further. We use [WDR, Theorems 19 and 21][W] twice. In each $W_i$, $N_i$ is a weak extender model for the supercompactness of $\delta$. The precise consequence used is this one. For any sufficiently high cardinal $\tau$ and any prescribed parameter tuple in $V_\tau$ there is an elementary

$$
 \pi:V_{\bar\tau+1}\longrightarrow V_{\tau+1},\qquad
 \bar\tau<\delta,\qquad
 \pi(N_i\cap V_{\bar\tau})=N_i\cap V_\tau,\qquad
 \pi| (N_i\cap V_{\bar\tau})\in N_i ,
 \tag{4}
$$

taking a preimage tuple in $V_{\bar\tau}$ to the prescribed tuple. These ranks and quantifiers are internal to $W_i$. The published theorem gives further critical point conditions.

**Agreement lemma.**
$$
                         N_0\cap V_{a+1}=N_1\cap V_{a+1}.
 \tag{5}
$$

Inclusion from left to right follows by preserving local definitions over ranks with ordinal parameters. Conversely let $X\subseteq V_a$ belong to $N_1$. Then $X\in W_0$ by rank and $X\cap V_t\in N_0$ for every $t<a$ by the open-rank agreement. Also $X\subseteq N_*$. Work in $W_0$ and use (4) to capture $(a,X)$ with preimage $(\bar a,\bar X)$. By elementarity $\bar X\subseteq N_0\cap V_{\bar a}$. The image of $N_0\cap V_{\bar a}$ under the restriction of $\pi$ is bounded in rank below $a$ since its size is less than $\delta<a$ and $a$ is regular. Choose $t<a$ bounding that image. Now

$$
      \bar X=\{x\in N_0\cap V_{\bar a}:\pi(x)\in X\cap V_t\}.
$$

Both the restricted map and the bounded piece of $X$ belong to $N_0$. Thus $\bar X\in N_0$, and since its rank is below $\bar\tau$, (4) yields $X\in N_0$. This proves (5).

## 3. Internalizing the embedding

**Step 1. The families include all HOD predicates.** For $(t,i)=(a,0),(b,1)$,

$$
                           N_i\cap V_{t+1}\subseteq B_t .
$$

Otherwise the first missing member of $N_i\cap V_{t+1}$ in the canonical definable well-order of HOD would be a subset of $V_t$ definable over $W_i$ from $t,B_t$. Clause 2 excludes this. This step allows HOD definitions with arbitrarily high ordinal parameters without having to move those parameters by $J$.

Fix $\delta\le\alpha<a$ and take $J$ covering $\alpha$. Its critical point $r$ satisfies $\alpha<r<a$, since no ordinal in $[r,a)$ can be in the range of the open-rank map. By (3), (5), and relativization to the indicated sets, we obtain an elementary map

$$
       j: V_{a+1}^{N_1}\longrightarrow V_{b+1}^{N_1},
        \qquad j(r)=a,\quad j(a)=b.
 \tag{6}
$$

Here $j$ is the restriction of $J$ to $V_{a+1}^{N_0}$. For the uniform assertion, compare satisfaction for each formula code with its finite tuple of parameters. Equivalently, use the closure of the families under tagged finite sequences from [§4][T], with the length and each index fixed. The map $j$ belongs to $W_1$ by rank. Its membership in $N_1$ still needs proof.

**Step 2. The map belongs to the target HOD.** Work in $W_1$ and put $N=N_1$. This is the argument of [WDR, Theorem 22][W], adapted to successor ranks. Apply (4) above $b+\omega$ to capture $(a,b,j)$ with preimage $(\bar a,\bar b,\bar j)$. In $N$ we have
$$
  \pi_s=\pi|V_{\bar a+1}^N,\qquad
  \pi_t=\pi|V_{\bar b+1}^N.
$$
Indeed both are restrictions of the map provided by (4). Form in $N$ the code
$$
        C=\{\langle x,y\rangle:x\in V_{\bar a+1}^N,\ y\in\pi_s(x)\}.
$$
This is a subset of $V_a^N$, so $j(C)$ is defined and belongs to $N$ by (6). For every $x\in V_{\bar a+1}^N$, $j(x)=x$ since $\bar\tau<\delta<r$. The $x$-fiber of $j(C)$ is $j(\pi_s(x))$ by elementarity, including when the fiber is empty. And

$$
                j(\pi_s(x))=\pi_t(\bar j(x))
$$

by $\pi(\bar j)=j$. Thus $N$ can reconstruct the whole graph of $\bar j$ from $j(C)$ and $\pi_t$ by matching the unique preimage of each fiber. This argument never applies $j$ to the high-rank graph $\pi_s$. Now $\bar j\in N\cap V_{\bar\tau}$, giving $j\in N$ by (4).

**Step 3. Reflection yields a proper class of superhuges.** In $N$ use the seed $j\,''a$, a bounded subset of $b$ of order type $a$. For
$$
          I=\{x\subseteq a:\operatorname{otp}(x)=r\}
$$
define
$$
          U=\{A\subseteq I:j\,''a\in j(A)\}.
$$
Every $x\in I$ is bounded in $a$ by regularity, so $I$ and all its subsets belong to $V_{a+1}^N$. The image of $I$ contains the seed by the order-type test. Boolean operations give an ultrafilter and the seed contains $j(\xi)$ for every $\xi<a$, giving fineness. A sequence of length less than $r$ is coded by a tagged subset of $V_a$ with fixed indices, giving completeness. A regressive selector has graph coded in the same rank, and its image applied to the seed takes a value $j(\xi)$ for some $\xi<a$. The corresponding fiber has measure one. This proves normality. These are the usual huge ultrafilter conditions in ZFC with critical point $r$ and target $a$.

For every $\beta<a$ the model $N$ sees a huge target above $\beta$ for this **same** $r$, using $a$. By $N_*\prec N$ this holds in $N_*$ for every $\beta<a$. Hence $N_*$ sees $r$ as superhuge. We were free to choose $\alpha$ arbitrarily high below $a$, so $N_*$ sees a proper class of superhuge cardinals. The set $N_*=\mathrm{HOD}^{V_a}$ is transitive and satisfies ZFC. This proves (1).

## 4. Exactly what this gives over PA

The proof of (1) in $T_*+\mathrm{HH}$ verifies soundness for arithmetic halting assertions in $S$. Write $B=T_*+\neg\mathrm{HH}$. If $S$ proves a $\Sigma^0_1$ sentence $\sigma$ and $B$ proves a $\Sigma^0_1$ sentence $\tau$, then $T_*$ proves $\sigma\lor\tau$. Under HH use (1) and the supplied $S$ proof. Under its negation use the $B$ proof. All proof transformations, including the deduction theorem for the two extra axioms and putting the disjunction in $\Sigma^0_1$ form, have primitive recursive correctness checks in PA.

Thus two counterexamples to $R(S)$ and $R(B)$ would give a single counterexample to $R(T_*)$. This proves

$$
        \mathrm{PA}\vdash R(T_*)\to R(S)\lor R(B).
$$

Apply [the proposed lower implication][T] to obtain (2). The simpler implication $R(S)\to R(H)$ uses just inclusion and the ordinary derivation of the existence of a huge cardinal. In particular

$$
 \mathrm{PA}+F+\neg R(H)\ \vdash\ R(B).
 \tag{7}
$$

For instance a proof in $T_*$ of HH would close the original problem via (1). The external consistency of $T_*+\mathrm{HH}$ alone would say nothing of this kind.

## 5. An independent local criterion in ZF

The origin of the obstruction is the endpoint collapse in [K §6][K]. It adds predicates to the set on which the measure must decide membership. Even a sequence of decisions about old predicates can recover a new subset. We instead ask for a well-orderable set on which the measure concentrates, before running that collapse.

Work in ZF. Call an ordinal $b>\omega$ rank-inaccessible when it is a limit and there is no cofinal map into it from a lower rank, as in [K][K]. Take rank-inaccessibles $a<b$ with $\operatorname{Cov}^+(a,b)$, meaning every $x\in V_{b+1}$ is in the range of some elementary
$$
 h:V_{a+1}\to V_{b+1},\qquad h(a)=b,\qquad h(r)=a,\qquad r=\operatorname{crit}(h).
$$
In fact only one such embedding and unboundedly many possible critical points are needed. The latter follows by hitting each $\zeta<a$ in turn.

Say $\operatorname{Split}(t)$ holds if $S_\omega^t=\{\xi<t:\operatorname{cf}(\xi)=\omega\}$ has a partition into $t$ stationary pieces. Write $\operatorname{SmallSplit}(t)$ if some condition of a set forcing in $V_t$ forces $\operatorname{Split}(t)$. Countable cofinality and stationarity are computed after forcing. The trivial poset is allowed.

**Local theorem.** Under the preceding coverage assumption, $\operatorname{SmallSplit}(b)$ implies there is a transitive set model of $H$, already in the ground universe.

### 5.1. A trace inside an inner model

Suppose $U$ is a fine normal $r$-complete ultrafilter on
$$
          I=\{x\subseteq a:\operatorname{otp}(x)=r\},
$$
with $r<a$ uncountable cardinals, and suppose $X\in U$ is well-orderable. Choose an enumeration $e$ of $X$. Suppose these data have rank below the rank-inaccessible $b$, as they will in the application, with an enumeration of length at most $a$.

Work in the ZF rank $V_b$. Let $D$ be hereditary ordinal definability with $e,U$ allowed as **fixed constants**. Arbitrary members of $U$ are not allowed as additional parameters. The ordinary HOD proof with constants gives a transitive ZFC inner model. For clarity, definability can be tested in set ranks containing the constants, using a formula code and ordinal parameters. Reflection and the definable well-order of such codes give the usual definability and Choice arguments. The resulting class of $V_b$ is a set in the surrounding universe.

Each $e(i)$ is a set of ordinals definable from $e,i$, so $e$ and its transitive closure are hereditarily definable. Hence $X\in D$, and every member of $X$ has order type $r$ there by absoluteness. Therefore $I^D\in U$. The set
$$
             U_D=\{A\in D:A\subseteq I^D\ \land\ A\in U\}
$$
is definable using the constants, and its elements are hereditarily definable. Thus $U_D\in D$. It is an ultrafilter there since $I^D$ is measure one. Fineness, completeness for the sequences in $D$, and normality for the selectors in $D$ follow by restriction. The ordinals $r,a$ remain cardinals in the inner model. This proves $D\models H$. No use of the ultrapower theorem in ZF was needed.

### 5.2. Two embeddings allow a single generic

For a rank-inaccessible $t$, the assertion $\operatorname{SmallSplit}(t)$ is expressible over $(V_{t+1},t)$, with its true meaning. Here are the coding details. A forcing $P\in V_t$ is a bounded parameter. A name for a relation on a fixed finite product of ordinals through $t$ is represented by the set of pairs of conditions and tuples of ordinals **below** $t$ forcing membership, with $t$ itself handled by a separate tag if needed. These codes are subsets of $V_t$. All their possible values arise this way by the truth lemma, without picking an antichain. Conversely any such relation gives a name by evaluating along the generic.

Club tests, partitions, countable cofinality, and functions between the relevant ordinals use only relations of this form. For a coded membership test, take density of conditions below the proposed condition witnessing the corresponding pair, allowing strengthening. Negation uses absence of a stronger positive decision. Existential quantification uses density of conditions with some witnessing code. Induction on the fixed formulas gives the forcing tests over $V_{t+1}$. In particular all possible club names are tested. The regularity of $t$ persists for such small forcing. For any name for a map from an ordinal below $t$ into $t$, all possible decided values are bounded by applying rank-inaccessibility to the domain times $P$.

Take a first embedding in the coverage hypothesis. Pull $\operatorname{SmallSplit}(b)$ down to $a$. Fix $P\in V_a$, $p\in P$ and a coded name $\dot{\mathcal S}$ with $p$ forcing a splitting at $a$. Now take a **second** embedding $h$ with $r$ above the ranks of all the forcing data $P,p$ including the order. No bound on the rank of $\dot{\mathcal S}$ below $r$ is needed. Thus $h$ fixes the forcing pointwise. Under the identical generic through $p$, the image name gives a partition at $b$. The same forcing test on ordinal relations commutes with $h$ for every ground condition. In particular for every $i,\xi<a$,
$$
       \xi\in S_i\ \Longleftrightarrow\ h(\xi)\in T_{h(i)},
$$
where $\mathcal S$ and $\mathcal T$ are the evaluations of the source and image names. The map is continuous at every $\xi<a$ of cofinality $\omega$ in this extension. Indeed any cofinal $\omega$-sequence has a code, and its image has exactly the pointwise images as entries, since every index and every condition is fixed.

### 5.3. Recovering the seed from one ordinal

Put $s=h\,''a$ and $\theta=\sup s<b$. In every such extension $\operatorname{cf}(\theta)=a$ by regularity of $a$. The stationary partition argument of Solovay, as in [WDR §5][W], gives
$$
         s=\{\beta<b:T_\beta\cap\theta
                    \text{ is stationary in }\theta\}.
 \tag{8}
$$

Indeed the continuous increasing function $\xi\mapsto\sup h\,''\xi$ on nonzero limit ordinals below $a$ has club range in $\theta$. The preimage of any club in $\theta$ contains a club of such limit ordinals. For $h(i)$ meet that club with $S_i$ and use continuity of $h$ there. Conversely a point of countable cofinality on the displayed club is $\sup h\,''\xi$ with $\operatorname{cf}(\xi)=\omega$, since the increasing sequence has the same cofinality as its limit index. Thus it is $h(\xi)$ and belongs to a piece indexed by an element of $s$. The club and preimage arguments use only well-ordered sets of ordinals and remain valid in ZF.

Return to the ground. Define a binary relation $F_0\subseteq a\times a$ by its fibers
$$
  (F_0)_\zeta=\{i<a:p\Vdash \dot S_i\cap\zeta
        \text{ is stationary in }\zeta\}
$$
for limit $\zeta<a$ of uncountable ground cofinality, with the other fibers empty. We may also use the forcing test for every limit ordinal. Since $\theta$ has ground cofinality $a$, (8) and the transferred definition give
$$
                           h(F_0)_\theta=s.
$$
In particular this is one fixed condition deciding all the required tests at $\theta$. The graph coding by pairs of ordinals keeps $F_0$ in $V_{a+1}$.

Let $X$ consist of those fibers $(F_0)_\zeta$ of order type $r$. They are bounded in $a$ by regularity. This is a well-orderable subset of $I$, by taking least indices. The transferred fiber test yields $s\in h(X)$, since the order type of $s$ is $a=h(r)$. The usual ground seed formula
$$
                  A\in U\quad\Longleftrightarrow\quad s\in h(A)
                        \qquad(A\subseteq I)
$$
gives the ultrafilter of §5.1, with the tagging proof of §3, carried out directly in ZF. Here $r$ is an uncountable cardinal by elementarity and the critical point argument, and $a$ is regular. The measure and enumeration have rank below $b$, even though the original graph need not be in $V_b$. This proves the local theorem.

## 6. Consequences of the second route

Let $Z$ be the [choiceless theory $T_{\rm measure}$][K]. In addition to other clauses, it gives arbitrarily high $a$ with arbitrarily high $b$ satisfying the coverage assumption of §5. Let $Z^-$ add that **every** pair $a<b$ of rank-inaccessibles with $\operatorname{Cov}^+(a,b)$ satisfies $\neg\operatorname{SmallSplit}(b)$. Then the local theorem and the proof-disjunction argument give
$$
 \mathrm{PA}\vdash R(Z)\ \longrightarrow\ R(H)\lor R(Z^-).
$$
The previous proposed reflection bound from F therefore supplies this disjunction too. Failure of $R(H)$ under F would give **both** $R(Z^-)$ and $R(T_*+\neg\mathrm{HH})$. We make no claim of simultaneous realizability in one universe.

In the actual forcing construction one can also see why an ordinal-definable splitting is relevant. Use the ground pair $(\kappa,\lambda)$ of [K §3][K], the final ZFC model $M$ of [F §5][F] and tail homogeneity with a prescribed prefix from [the iteration paper, §8.1][D]. If $M$ has a splitting at $\lambda$ definable from ordinals and a parameter in $M_\lambda$, choose a bounded prefix $Q_\xi$, $\xi<\lambda$, containing a name for that parameter. Increase $\xi$ to a successor with the dependent choice and tail closure bounds above $\omega$. The splitting, coded as a relation on $\lambda$, is already in the prefix extension. For each pair of indices, tail homogeneity reduces its membership decision to the prefix, using the definition relativized to $M$ in the unrestricted forcing. The prefix has the same countable sequences of ordinals and every club there is still club later, so the relation already splits there. This gives $\operatorname{SmallSplit}(\lambda)$ in the ground. The observation uses the earlier iteration proofs and is unnecessary for (1)–(2) or the local theorem. Compare [Goldberg, Theorem 2.10][G] on the availability of OD partitions above a strongly compact cardinal under HH.

## 7. What remains

The two proofs use different ways of dealing with Choice. Under HH the covering maps of (3) restrict to the right two HOD levels and become internal by (4). A splitting in the ground or in a small extension makes the endpoint measure concentrate on an enumerated set. Neither argument supplies its own extra premise in general.

* The strongest open case for this approach is to obtain $R(H)$ from the failure side of (2), or to exclude that side using additional features of the F construction. A proof in $T_*+\neg\mathrm{HH}$ of $R(H)$ would suffice. One local alternative is to force $\operatorname{Split}(b)$ by a poset of rank below $b$ for just one covered pair in the choiceless construction. The ordinary ZFC partition from a full direct limit at $b$ can use a forcing of rank at least $b$.
* Another finite approach would enlarge the paired source of [F §§2–3][F] far enough to include the first successor collapse. In that paper's notation the comparison with action $P\triangleright Y$ moves the threshold $Ps$ past $PU$. But $PU$ has only the weakened edge at the needed place. It cannot simply be used as an ordinary eligible cell for Collection. Replacing $Y$ by $Y^2$ moves the bound past the whole present chain by [F (7)][F]. I do not have the required intermediate cell.
* For review of (1), check the successor-rank agreement (5) before applying the internalization argument. Checking just the elementary open ranks would omit the arbitrary subsets used by the measure. For §5, the crucial choices are the second critical point above the forcing and the use of one fixed forcing condition at the ordinal $\theta$. The two arguments do not depend on each other.

**Prior work and decision.** The main tools are the published weak extender model characterization, universality argument and stationary partition calculation in [WDR][W], and the project’s [higher truth comparison][T] and [choiceless coverage][K]. The adaptation to the two different rank computations of HOD and the two-embedding small-forcing criterion are the parts to check here. No priority claim is made. **Continue** with the original finite question. No logical certificates have been added to its witnesses, and neither direction changes the previously established conditional upper comparison with the Laver period benchmark.

[T]: ../columns-and-reflection/F-truth-above-the-image.md
[K]: ../columns-and-reflection/F-coverage-and-endpoint.md
[F]: ../columns-and-reflection/F-full-rank.md
[D]: ../exact-structural-reflection/F-super-A2.md
[bare]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[W]: https://www.math.cmu.edu/users/math/math/eschimme/Appalachian/WoodinDavisRodriguez.pdf
[O]: https://jonathanosinski.github.io/dissertation.pdf#page=53
[G]: https://arxiv.org/abs/2107.00513
