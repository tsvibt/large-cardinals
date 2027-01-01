> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-exact-structural-reflection, commit 2b086f618514, path jobs/2026-12-27-f-exact-structural-reflection/F-almost-huge-with-extendibles.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# Keeping the almost huge tower while recovering extendibles above it

27 December 2026 · Theoretical lower-bound supplement for independent review

**Proposed theorem.** Let $T_{\rm ext}$ be ZFC plus “there is an almost huge tower of height $\lambda$ and an extendible cardinal strictly above $\lambda$”. With $R$ denoting uniform arithmetic $\Sigma^0_1$ reflection, I get
$$
                    \mathrm{PA}+F\vdash R(T_{\rm ext}).
 \tag{1}
$$
Using also the correctness argument of [D §9][D], the resulting rank has a proper class of $C^{(n)}$-extendibles for each positive numeral $n$, above the same tower. See §6 for the stronger formulation. The basic claim (1) does not require D §9.

The new contribution is a change of rank in the two-cutoff argument, followed by a second application of the bounded lifting proof with a prescribed initial forcing. This gives a single model of Choice containing both kinds of witnesses. It strictly improves the earlier recursive scheme with finitely many measurables above the target, under the usual consistency assumption. It leaves open whether F implies reflection for a huge cardinal or for $A_2$ with Choice.

**Status.** This is a new paper argument. The inputs are [D][D], the [almost-huge supplement H][H], their [first][RD] and [second][RH] reviews, and [Hu §§15–16][Hu]. In particular I use H through §5 and its tower verification in §6. The reviews concern those inputs. Neither the new extension lemma in §2 nor its combination with §3 has had an independent review.

## 1. Unchanged problem and the two pairs

For each $k$, F asks for a finite table with identity on the left $e*x=x$, $x*e=e$, left distributivity $x*(y*z)=(x*y)*(x*z)$ and total preorder $x\le y$ iff $L_x^3(y)=e$, where $L_x(y)=x*y$. Let $\delta(x)$ be the quotient level and $x(i)$ the action on levels. Mark $k$ distinct levels below $\delta(e)$. Every increasing marked triple $a<b<c$ must have a row with $\delta(x)=a,x(a)=b,x(b)=c$. For each increasing marked quadruple $a<b<c<d$ some such row must send **all** levels $i<c$ below $d$.

In the size-32 classical table on residues, delete label 1 and mark valuation levels $0,1,2,4$. The four triples use $17,13,3,2$ in lexicographic order, with 17 witnessing the interval too. See [S §1][S]. The [triple-only control][P] is elementary. The interval is what lets the finite proof transport an entire old configuration twice, since $x^2(i)<d$ for all $i<b$. The second pair below uses another nested configuration of this very same kind.

Use D §10.1 with **two recorded pairs and one further envelope**. In the outer ZF interpretation $N$ obtain two instances of
$$
 A=V_\kappa\prec B=V_\lambda\prec C=V_\theta,\qquad
 j:B\to C\text{ elementary},\quad
 \operatorname{crit}(j)=\kappa,\quad j(\kappa)=\lambda,\quad
 \theta=\sup j\,''\lambda .
 \tag{2}
$$
Here $\kappa,\lambda$ are strongly inaccessible in the rank sense used in D. For the second pair add primes to the letters. In particular
$$
                  \theta<\kappa'.
$$
Indeed the first ordinal-image sequence of length $\lambda<\kappa'$ has values below the later critical point by nesting, and $\kappa'$ is regular. The primed pair will be used only to ensure existence of one sufficiently high rank in §3.

For the first pair additionally retain the ambient comparison in the surrounding Zermelo interpretation $W$ from [L §7A][L] and H (2),
$$
         W\models \varphi(\kappa,a)\leftrightarrow\varphi(\lambda,a)
                    \qquad(a\in A).
 \tag{3}
$$
Only two fixed formulas are used below. Every $W$-subset of a member of $N$ belongs to $N$. No new parameter from either graph or the envelope may appear in (3).

## 2. A continuation of the collapse iteration

Define a fixed first-order assertion $\Phi$ in ZF. It says that for each set forcing $P$, ground ordinal $d$ and ordinal bound $b$, if $P$ forces that $d$ is infinite regular and $\mathrm{DC}_{<d}$ holds, there are ordinals $b<\zeta<\eta$ and a $P$-name for a set forcing $R$ such that

1. $P$ forces that $R$ is $<d$-closed and adds no sequences of ordinals of length $<d$.
2. $P*R$ forces that $V_\eta$ satisfies ZFC and regards $\zeta$ as extendible.

Use ordinary set satisfaction for $V_\eta$. “No new short sequences” is expressible over the prefix by asking, for every ordinal range and every length below $d$, that the forcing add no new functions of that type. The assertion includes all names in the prefix extension. No preservation above this range is required.

**Lemma.** In the setting of (2), $C\models\Phi$, and hence $A\models\Phi$. The same conclusion holds for the primed pair.

**Proof.** It suffices to solve the problem in $C$ for arbitrary parameters $P,d,b$ in $A$ satisfying the antecedent there. Indeed $A\prec C$ then reflects existence to $A$ for every such tuple, and transfers the resulting universal sentence back up. The antecedent is the same in both structures by this elementarity. In $C$ we will use $\zeta=\kappa,\eta=\lambda$.

Use the recursion of D §8.1 in $C$ with
$$
                    Q_0=P,\qquad d_0=\gamma_0=d.
$$
At the first successor, as at every successor, take the least qualifying strong inaccessible above the previous height from Hu Lemma 15.1 and perform the same partial-function collapse. That lemma is available throughout $C$ by D §8.1, using the bounded restrictions of $j$. Choose names, supports, direct limits at strongly inaccessible suprema and inverse limits elsewhere exactly as in Hu §16. Keep the initial forcing as a separate prefix. In particular it appears in every later stage, and the restriction to stage zero is the projection to $P$.

Here are the checks on changing the start.

* The invariant of Hu (16.1) at zero is exactly the antecedent. The first successor bounds the rank of $P$ and $d$ below the new inaccessible. The directed-tail union and support arguments of Hu §§16.1–16.2 use this same rank bound at the first step. The counting of possible supports over the initial prefix uses the ground function on $\mu\times P$ for a decided length $\mu<d$. All later successor and limit verifications are unchanged. In particular the quotient from stage zero to $\lambda$ is a set forcing in the prefix extension, on concrete ground tails with the prefix-dependent order. Its definition gives a $P$-name without choosing names for existential witnesses. Closure and the initial dependent choice give item 1.
* The recursion now uses the two fixed parameters $P,d$ in $A$. Both are fixed by $j$. The inclusions of $A,B,C$ are elementary, so the stages below $\kappa,\lambda$ are computed there with all their data bounded in the respective ranks. The increasing height sequence has supremum $\kappa,\lambda$ at these indices, and the direct limits have individual conditions in the corresponding ranks. At $\kappa$ the initial condition from $P$ is fixed as well. Hu Lemma 16.2 applies at both heights. In particular $\lambda$ stays regular and the rank of height $\lambda$ in the $Q_\lambda$ extension satisfies ZFC.
* For clarity, the reflection for extendibility uses **no external parameters** in its existential assertion other than the stage parameters $P,d$ and the old arguments of D §8.3. Given $p\in Q_\lambda$ and $\kappa<\alpha<\lambda$, strengthen $p$ and choose a successor $\xi$ above its support and above $\kappa$, below $\lambda$, with $V_{\alpha+\omega}$ small relative to $d_\xi$ already in the prefix extension. By elementarity $j(Q_\xi)=Q_{j(\xi)}$. The restriction $j|Q_\xi$ is a set in $C$. The prefixes of the image conditions at $\lambda$ are the original prefixes at $\kappa$, including the $P$ coordinate. At each direct limit above $\lambda$ the support bounds for all $q\in Q_\xi$ are jointly bounded by strong inaccessibility there. In the $Q_\lambda$ extension the set $Q_\xi$ has size $<\lambda$ by stabilization. Hu Lemma 16.1 therefore gives the bounded master tail, exactly as in D §8.2.
* Lift $B[G_\xi]\to C[G_{j(\xi)}]$ and use the restriction to the stabilized source rank. Thus $C$ satisfies the following statement. At some successor stage there is a condition extending $p$ forcing a rank embedding from $V_\alpha$ into some $V_\beta$ with critical point $\kappa$, image $\delta>\alpha$, and the size bound on $V_{\beta+\omega}$ at that stage. The actual ordinals used are $j(\xi),j(\alpha),\lambda$ for the stage, target and image. The map is a set by pairing bounded names, as in [RD §4][RD]. The statement refers only to the recursion with $P,d$ and to $p,\alpha,\kappa$. Reflect it into $B$ and transfer the forcing test for the resulting witnesses back to $C$. The reflected ordinals are below $\lambda$, and the size bound protects both ranks through stage $\lambda$. This proves density for each $\alpha$. It gives item 2 with the advertised ordinals.

This establishes the lemma by the two elementarity steps at the start of the proof. The role of (2) is to prove the fixed sentence in a rank. The sentence itself mentions no embedding of the form (2).

## 3. Getting enough dependent choice in a much larger rank

This is the second new step. In $W$ let $g(\tau)$ denote, when defined, the least strongly inaccessible $\Delta>\tau+\omega$ such that
$$
                            V_\Delta\models\Phi .
 \tag{4}
$$
Use the rank form of strong inaccessibility, and require the hierarchy through the proposed height. Since $\Phi$ is fixed, the satisfaction test in (4) may simply be written by relativization. The definition is parameter-free. Comparing two supplied hierarchy sequences uses least disagreement on their common domain. No global recursion in $W$ is assumed.

We have
$$
  \tau<\theta\ \Longrightarrow\ g(\tau)<\theta,\qquad
  \theta<\Delta_*=g(\theta)\le\kappa'.
 \tag{5}
$$

For the first claim, for every $\tau<\kappa$ the structure $C$ can use $\kappa$ in (4) by §2. Reflect existence to $A$, then transfer the resulting assertion for **all** ordinals to $C$. Thus there are unboundedly many qualifying heights below $\theta$. For the second claim use $A'=V_{\kappa'}$ from §2 and the strict separation of the pairs. These tests agree with $W$. The candidate functions testing strong inaccessibility at each relevant height have rank bounded by that height plus finite overhead, and hierarchy sequences supplied by $N$ remain correct by ambient subset closure. In particular the least height selected in (5) is also computed in $N$.

Now use the **original** parameter-free iteration for the first pair, starting with the trivial forcing, as in H §§1–2. Write its stages as $Q_\xi,d_\xi$, independently of the variable-initial-forcing proof in §2. In $N$ I claim for every successor $\xi<\lambda$,
$$
             Q_\xi\Vdash \mathrm{DC}_{<d_\xi}
                              (\check V_{\Delta_*}).
 \tag{6}
$$
The checked set is a ground set. New histories and rules on that set are allowed.

Use the test $D((Q,d),\sigma)$ of H §2, or the equivalent bounded Boolean test of [RH §2][RH], meaning that some condition forces a failure of $\mathrm{DC}_\mu(\check V_\sigma)$ at some $\mu<d$. Use
$$
                D'(y,\tau)\ \equiv\
         g(\tau)\text{ exists and }D(y,g(\tau)).
$$
The test for $D$ uses names for subsets of $\mu\times V_\sigma$ for histories and solutions, and a further power-set step for the rule. Equivalently it records Boolean values on these domains. All the needed sets and tables for $\tau\le\theta$ exist in $N$ by (5) and agree with $W$ by subset closure. At $\tau<\theta$ and the stage parameters below $\lambda$ they also exist in $C$. Indeed $g(\tau)<\theta$ and $C$ is a full ZF rank. Thus $D'$ is false at all those earlier indices by the ordinary choice assertion forced in $C$.

For $t=\kappa,\lambda$ let $S(t)$ consist of the successor pairs $(Q_\xi,d_\xi)$ computed inside $V_t$ for $\xi<t$. Define $m(t)$ partially in $W$ as the least $\tau$ for which some $y\in S(t)$ satisfies $D'(y,\tau)$. This uses Separation below any supplied witness. If (6) fails, then
$$
                    m(\lambda)=\theta,\qquad
                    \operatorname{cf}(m(\lambda))=\lambda .
$$
The cofinality follows from (2), regularity of $\lambda$ and agreement on candidate cofinal maps. The index minimized here is **$\tau$**, not $g(\tau)$. This is why passing to the much larger rank has preserved the argument.

Apply (3) to “$m(t)$ exists with cofinality $t$”. It gives $m(\kappa)$ with cofinality $\kappa$. Choose $y\in S(\kappa)$ attaining this minimum. That particular $y$ belongs to $A$. Now apply (3) to “the least $\tau$ with $D'(y,\tau)$ exists and has cofinality $t$”. The same ordinal would have two distinct least cofinal lengths. This proves (6). Neither the function $j$, the ordinal $\theta$, the selected height $\Delta_*$ nor any primed parameter was used in the two formulas. In particular $g$ was defined by (4) alone.

## 4. The first forcing and its full choice assertion

Let $X=V_{\Delta_*}^N$. Perform the forcing of H through §5, consisting of $Q_\lambda$ followed by the set $\mathbb P$ of bounded tails below the coherent masters. Write $P_*$ for a small ground presentation of the two steps. It belongs to $V_{\Delta_*}$.

Here are explicit checks on using this forcing in the larger rank.

* The hierarchy through $\theta$, the original $j$ and all stages of length below $\theta$ are available in $V_{\Delta_*}$. The graph of $j$ has rank at most $\theta$ plus fixed finite overhead. All the individual master tails are in $V_\theta$. For the second forcing use pairs of a prefix and a decided eligible ground condition, as in H §7, with the comparison forced below the stronger prefix. The eligibility and comparison names can be bounded as names for subsets and relations on $V_\theta$. Thus the presentation, its ordering and its projections are in $X$.
* After $Q_\lambda$ we have $\mathrm{DC}_{<\lambda}(X)$ externally in $N[G]$. For a length $\mu<\lambda$ choose a successor $\xi<\lambda$ with $\mu<d_\xi$. Apply (6) to pairs of a ground tail condition and an entry of $X$ in $N[G_\xi]$. The tail through $\lambda$ is $<d_\xi$-closed since every sequence testing closure has rank below $\theta$ in the prefix extension. At each stage of a legal history allow an extending condition forcing its chosen entry to solve the next step of the named rule. Closure and density give a legal next move. At the end take a lower bound. This is H §2 with the larger ground set, still closed under pairing.
* In $N[G]$ the forcing $\mathbb P$ is $<\lambda$-closed by H §§3–4. For a short decreasing sequence pad all entries to one bounded common length with the corresponding master suffix, then take a lower bound in the one bounded quotient. Each condition is coded in $V_\theta^N\subset X$. Apply exactly the preceding decision-and-pairing proof again to preserve $\mathrm{DC}_{<\lambda}(X)$ through $\mathbb P$. For both steps malformed histories can be given a default move. No sequence of choices of lower bounds is required in advance.
* The same argument deciding short sequences preserves regularity of $\lambda$ and its rank as in H §4. In the final outer extension the rank $V_\lambda$ is the stabilized ZFC rank of the first step, with each individual lower rank of size $<\lambda$. H §5 gives the coherent tower $\vec U$ on the subsets in this rank. The **sequence** $\vec U$ belongs to the outer extension and has rank below $\lambda+\omega$. It need not belong to $V_\lambda$.

By strong inaccessibility of $\Delta_*$ and small forcing, for a generic $J$ for $P_*$,
$$
              X[J]=V_{\Delta_*}^{N[J]} .
$$
This is the usual bounded-name calculation, including power sets, as in D §8. The fact that $X$ is a set in $N$ is useful here. We do not assert that the ground set $X$ belongs to the model $X[J]$.

**Full dependent choice inside the selected rank.** Let a set $Y$ and a rule on it of length $\mu<\lambda$ belong to $X[J]$, with $Y$ nonempty. In $N[J]$, $Y$ is the image of the ground set $X$ under a surjection. Use a name for $Y$ from $X$, sending active member names to their values and all other inputs to one default member. Alternatively allow any ground name from $X$ whose value belongs to $Y$. Every relevant history on $Y$ has rank below $\Delta_*$ and belongs to $X[J]$. Pull the rule back along the surjection and apply $\mathrm{DC}_\mu(X)$ in $N[J]$. Its projected solution also has rank below $\Delta_*$ and belongs to $X[J]$. Regularity of $\lambda$ holds there as well.

Consequently, using the forcing theorem for the two ground structures,
$$
  X\models P_*\Vdash
   \text{“}\lambda\text{ is infinite regular and }\mathrm{DC}_{<\lambda}\text{”.}
 \tag{7}
$$
If a condition in $X$ forced a counterexample, forcing below that very condition over $N$ would contradict the preceding argument. This promotion from choice on a ground set to the full assertion **inside the rank** is needed for §2.

## 5. One rank with both witnesses

In $X=V_{\Delta_*}$, apply $\Phi$ to $P_*,d=\lambda,b=\lambda+\omega$ using (7). It yields a tail $R$ and ordinals
$$
                      \lambda+\omega<\zeta<\eta<\Delta_*.
$$
Over $X[J]$ use this tail. The resulting $V_\eta$ satisfies ZFC with an extendible $\zeta$. We verify that it still has the almost huge tower with target $\lambda$.

The tail adds no sequences of ordinals of length $<\lambda$, so $\lambda$ remains regular. At every lower rank the existing small enumeration codes any new subset by such a sequence. Inducting up the hierarchy gives the same $V_\lambda$. The tower sequence itself belongs to $X[J]$ by its rank and remains a set in the final $V_\eta$. Each individual $U_\gamma$ on $P_\kappa\gamma$, for $\kappa\le\gamma<\lambda$, and every subset, projection, function and short sequence used to test the tower are below $\lambda$. The exact-target clause from H (9) says that for every such $\gamma$ and every $f:P_\kappa\gamma\to\kappa$, some $\delta<\lambda$ and $\rho<\lambda$ with $\rho>\max(\delta,\gamma)$ satisfy
$$
  \{x\in P_\kappa\rho:
        f(x\cap\gamma)=\operatorname{otp}(x\cap\delta)\}\in U_\rho.
$$
It still holds, since all candidates for $f$ were present and the witnesses persist. Strong limit follows from the preserved size bounds. Thus H §6's ZFC direct-limit proof gives almost hugeness with exact target $\lambda$. There is no need to preserve the full power set of $\lambda$.

For precision about the universe of the last forcing, the desired conclusion is set truth about a rank **of the extension of $X$**. Use generics over the outer universe for the relevant set posets, and take the indicated name values over the inner set structures. Elementarity of the inclusion of these extensions is unnecessary. A satisfaction computation on the resulting transitive set is absolute. We never infer that the tail has the same closure against arbitrary histories outside $X[J]$.

This proves the model assertion for (1). In particular the well-order coding into $L[z]$ used for the isolated H conclusion is dispensable here.

## 6. Optional correctness strengthening

Replace $\Phi$ by the fixed stronger assertion $\Phi^+$ requiring additionally that the final set structures satisfy
$$
   V_\zeta\prec V_\eta,\qquad
   V_\eta\models\text{“}\zeta\text{ is inaccessible”},
$$
and that $V_\eta$ regards $\zeta$ as $C^{(n)}$-extendible for every positive integer $n$. For this last test use the external set satisfaction of $V_\eta$ and the recursive sequence of formulas with $\zeta$ as parameter. As in [Bagaria][Bag], the image of the critical point must be $\Sigma_n$-correct. There is no unbounded truth predicate for the ambient universe in $\Phi^+$.

Here is the additional verification for §2 assuming D §9. Use D's translation from formula codes to the forcing predicates for bounded-stage names, now with $P,d$ as two further parameters throughout. The base case uses a common stage containing the names and condition, including any initial coordinate from $P$. Atomic truth is invariant under further extensions by factorization. Negation ranges over all stronger bounded-stage conditions. The existential clause uses density of such conditions with bounded-stage witness names, available by stabilization. The two parameters belong to $A$, so agreement between $A,B$ on each translated formula gives the full elementary inclusion of the two stable ranks.

For the correct-image test enlarge the existential forcing assertion in §2 by requiring the candidate image height to be strongly inaccessible in the ground, to compute the same earlier iteration with these two parameters, and to agree with the ambient ground on the translations of the universal $\Sigma_n$ formula and its negation. The actual height $\lambda$ passes in $C$ by $B\prec C$. Require the height to contain $P,d$ as well. Reflect, and use the agreement on translated formulas to verify correctness in the stabilized extension, exactly as in D §9. The recursion on codes and agreement on set satisfaction are uniform as detailed in [RD §5][RD]. Thus the single sentence $\Phi^+$ holds in both applications of the lemma. In §3 use this same fixed sentence in the definition of $g$. Nothing else changes.

Write $T_{\rm ext}^+$ for ZFC with the tower and extendible above it, together with the proper-class scheme for $C^{(n)}$-extendibles and the assertion that an inaccessible rank above the tower target satisfies the entire proper-class scheme and ZFC. In the resulting $V_\eta$, for any bound below $\zeta$ use $\zeta$ as a $C^{(n)}$-extendible above the bound. Reflect to $V_\zeta$, then transfer the resulting proper-class sentence back up. This holds uniformly for all the codes, so the extra rank axiom follows with witness $\zeta$. This gives the proposed $R(T_{\rm ext}^+)$ as well. The assertion concerns the definable scheme. I do not infer a full arbitrary-predicate Vopěnka assertion from this step.

## 7. Calibration and uniformity

Let $T_{\rm fin}$ be ZFC with one axiom per numeral $r$ asserting an almost huge tower with at least $r$ measurable cardinals above its target, as in [RH §6][RH]. Then
$$
                 T_{\rm ext}\vdash R(T_{\rm fin}).
$$

Indeed for an extendible $\zeta$ above the target, $V_\zeta$ satisfies ZFC, contains the whole tower and verifies it by rank absoluteness. There are unboundedly many measurables below $\zeta$. For any bound $b<\zeta$, use an extendibility embedding from a rank above $\zeta+\omega$ into a rank of height above the image of $\zeta$. Its derived normal measure on $\zeta$ belongs to the target rank, since its rank is below $\zeta+\omega$ and the target is a full rank. There $\zeta$ is measurable between $b$ and the image of $\zeta$. Transfer back and use absoluteness of measurability at these lower ranks. Consequently $V_\zeta$ satisfies all the axioms of $T_{\rm fin}$, with the same tower, by induction on $r$. This gives the asserted reflection by the rank model.

Thus over PA the new reflection bound implies the previous one by the ordinary proof translation. A reversal would imply that $T_{\rm ext}$ proves its own consistency, impossible if it is consistent. This establishes a strict improvement over the whole recursive union, even without §6.

For the proposed implication from F the number of recorded pairs is fixed. Use D §10.2 with two and an envelope, retaining (3) on the first. The extra choice assertion (6) is a single fixed statement in $N$, justified by two fixed comparisons in $W$. The arguments of §§2–5 are ordinary first-order set arguments over the indicated structures. They produce, by set forcing, a transitive set with the required satisfaction assertions. Proof-line induction for the final theory uses the same bottom naturals, and set forcing does not change arithmetic. The satisfaction of ZFC by the forced rank uses the uniform rank verification in D §8. The additional uniformity from D §9 is needed only for §6. Apply the PA interpretation and halting-proof verification of [A, final L3][A]. This proves the claimed form of arithmetic reflection conditional on those imports.

## 8. Where to check the new argument

| Check | Potential mistake to exclude |
|---|---|
| Variable initial forcing | The small prefix has to be fixed by the embedding used in the proof of $\Phi$. This is why the proof first handles parameters from the smaller rank and then transfers the whole sentence. |
| The larger rank in the minimum argument | The cutoff comparison applies to the least **input ordinal** of the new test. The selected inaccessible itself has a different cofinality. |
| Promotion to full dependent choice | The surjection from the ground set of names is used externally. Only the projected solution is required to be inside the selected rank extension. |
| Final preservation | Sequences of length $\lambda$ can change. The exact-target criterion must only test individual functions at bounded stages. |

The closest methods are [Hu §§15–16][Hu], D's bounded lifting, and H's minimum argument. The new point is the rank in which the last forcing can be restarted. The lower proof uses none of the proposed changes to the upper bound. It makes no claim of priority or implication to LT.

**Decision — continue with F.** The same short finite question supports both arguments. One unresolved step toward $A_2$ with Choice is to preserve the higher ranks of the lifted target itself. The later forcing here is free to change those ranks after the almost huge tower is secure.

[D]: F-bounded-embedding.md
[RD]: F-bounded-embedding-review.md
[H]: F-almost-huge.md
[RH]: F-almost-huge-review.md
[L]: ../full-domain-triples/drafts/F-two-copies-Mahlo.md
[S]: ../full-domain-triples/drafts/F-all-finite-subtleties.md
[A]: ../full-domain-triples/reports/F-lower-bound-audit.md
[P]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[Bag]: https://arxiv.org/pdf/1908.09664

