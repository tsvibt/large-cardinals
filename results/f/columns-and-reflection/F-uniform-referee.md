> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-columns-and-reflection, commit 8a0b2425228a, path jobs/2026-12-27-f-columns-and-reflection/F-uniform-referee.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 7 links remapped. Not peer reviewed.

# Referee note on the recursive union and the first missing degree

27 December 2026 · Review of [F and the recursive union of the exact reflection bounds](F-uniform-reflection.md), called U below

**Verdict.** I find the new proof transformations of U §§3–5 supported on paper, conditional on the imported finite interpretation and forcing lemmas. In particular the quantifier on the proof code in the proposed reflection bound can range over the arithmetic doing the construction. The same argument does not range over all the integers of the selected set model. Sections 5–6 below give a more precise test for this remaining problem and a limitation on attempts to solve it by controlling every integer.

I read the [project criteria][criteria] before the review. The finite object remains F. The interpretation, forcing and proof codes in this report concern its consequences only.

## 1. Scope

Use $R(T)$ for uniform arithmetic $\Sigma^0_1$ reflection. The proposed result over PA is

$$
 F\ \Longrightarrow\ R(G)
 \ \longleftrightarrow\ R(E_{\rm sch})
 \ \longleftrightarrow\ R(T_{<\omega}).
$$

Here $G$ is the Zermelo ambient theory with a subset-closed transitive ZF set, two separated pairs and the comparison schemes of U §2. The assertion $e(m)$ asks for inaccessible $p<q<d$, $q<t<d$ and an elementary map $i:V_q\to V_t$ with critical point $p$, $i(p)=q$, $\sup i\,''q=t$ and
$$
 V_p\prec V_q\prec V_t\prec_{\Sigma_m}V_d.
$$
The ZFC extension $E_{\rm sch}$ takes one axiom per positive numeral. The extension $D_\omega$ takes the single internal universal sentence. The $T_m$ are the [fixed-pair diagram theories][ESR] with the same constants for critical point, next inaccessible and measure across the union.

I checked the new arguments against [B §§2–6, 10][B], [D §§1–4, 8.1, 10.3][D], [the fixed-degree argument §§1–5][ESR], [the earlier referee report §§1–2][ref] and [the lower audit L3–L5][audit]. I have not independently reconstructed the full label enumeration and graph recording, the general collapse iteration, the master lemma, or the unrestricted ESR theorem. The conditional statement in U §7 is separate from the equivalences under review. No kernel check is claimed.

The first arrow is an import with an extra uniformity obligation. The special graph record is for one fixed bisimilarity test. Other matrices in a proof of $G$ require the paired comparison on their translations. This does not require making a new graph record at every complexity. Starting from the two signs for a supplied code, compute the prohibition and the maximum rank over those tests and their bindings. The [paired comparison in B §3][B] and compression argument in [L4 of the lower audit][audit] use that maximum and an edge cost computed by recursion on depth. These operations, translation of the parameters and taking the maximum for a supplied list have PA proofs of totality. The record, pairing and envelope need to coexist in one selection, as in B §10.2. This checks the additional use of variable matrices, conditional on the earlier closure and satisfaction proofs.

## 2. Generating proofs for a finite list

The key minimum test has two roles that must stay distinct. A formula defining $Y$ is evaluated separately in each of $A=V_\kappa,B=V_\lambda,C=V_\theta$. The test $P(y,t)$ for success is evaluated in the ambient $W$. All fixed parameters of either test are from $A$.

For $\kappa<\xi<\lambda$ the section $S_\xi=Y^B\cap V_\xi$ belongs to $B$ and its image is $Y^C\cap V_{j(\xi)}$. These images cover $Y^C$. A success in the image of a section transfers back to the section by the second comparison, and hence to some old argument by the first. Separation below one success gives the least old success and an old attainer $y_0$. Transfer the statement
$$
 \forall y\in Y^{V_u}\ \forall t\
 \big(P(y,t)\ \to\ \exists v\le t\,P(y_0,v)\big)
$$
from $u=\kappa$ to $u=\lambda$. Restrict to each $S_\xi$ and transfer the restricted assertion to its image. In this last transfer there is no parameter naming $\lambda$. Thus the old minimum is the global minimum. It cannot be $\theta$, since the least success for this one $y_0$ would have cofinality $\lambda$, separating $\kappa$ from $\lambda$. The computation of cofinality uses regularity, the cofinal graph and agreement on subsets of products of the ordinals in the transitive ZF set.

For each existential formula, the induction hypothesis gives an ambient representative of its matrix on $C$. Take $Y$ to be the tuples on which the existential is false. The test for a witness to the representative in a candidate rank has no success before $\theta$. The preceding argument supplies an interval containing $\theta$ on which there is still none. One flag and an optional old attainer describe the interval even in the absence of any success. Insisting on an actual hierarchy sequence in each rank test matters since $W$ has no assumed global rank recursion. Positive witnesses all appear below $\theta$.

The derivation generator never computes an attainer. It binds the old-parameter slots existentially and proves their joint existence by appending these templates in subformula order. Duplicating earlier formulas can enlarge the derivation, but all the rewritings are primitive recursions on finite expressions. PA verifies the output proof checker by syntax induction, without a truth definition for arbitrary formulas of $W$.

For a list $\Gamma$, the last $Y$ tests absence of a suitable map correct for the actual formulas in the evaluating universe. The ambient success predicate compares a candidate rank to the representatives. Below $\theta$ both tests use identical maps and satisfaction data, since the graphs and all set computations for smaller heights have rank below $\theta$. At $\theta$ the ambient test succeeds on $(\kappa,\lambda)$. Thus that pair is absent from $Y^C$. In the resulting assertion inside $C$, quantify out the critical point before pulling the assertion back by $j$, keeping just the domain height as moving parameter. The resulting map $h:V_\kappa\to V_r$ has $r<\lambda$ and $V_r\prec_\Gamma V_\lambda$. No agreement with a prescribed part of a lifted graph is required.

## 3. Splicing and the singular forcing translation

The fixed recursion formulas should include the graph of the stage construction with its proposed output as an argument, as well as existence and uniqueness. If $V_r$ supplies the stage data, agreement on this graph identifies them with the actual data below $r$. This sidesteps an appeal to closure at a singular ordinal. The map $h$ supplies cofinality from $\kappa$ and $\kappa<r$, so $r$ is an inverse-limit stage. The collapse through $\theta$ is the same one for every list, with the least inaccessible bound of [D §10.3][D].

For the smaller master, restriction at $\kappa$ of the image of a source condition is $h(q|p)=q|p$ by the direct limit at $p$. At each intermediate direct limit $\rho$ the function assigning a support bound has domain in the lower rank of height $\kappa$, hence is bounded in $\rho$ by rank-inaccessibility. At a coordinate $\tau<r$ in the tail, choose $\xi<\kappa$ with $\tau<h(\xi)$. The coordinate comes from the restriction at $\xi$, whose possible ground values form a set collapsed to size below $\kappa$ before stage $\kappa$. These are the two hypotheses on supports and coordinate values of [D §4][D]. The inverse limit at $r$ needs no final boundedness argument.

There is room to pad the small master to the direct limit at $\lambda$ because $r<\lambda$. The master for $j$ accepts this prescribed prefix. This use of two disjoint intervals is simpler than the need to recover a particular agreement of lifts in the previous proof. Lower rank stabilization at $r$ uses the cofinal image stages and the size bounds of [D §4.1][D]. Later tails add no shorter sequences, so subset coding by a short injection preserves these ranks. The resulting graph $H:M_\kappa\to M_r$ lies in $M_\theta$, since its rank is bounded by $r$ plus a finite margin. The lower cardinals are inaccessible at the direct limits, and the two elementary inclusions also follow by restriction and transfer of the lift.

There are two separate uses of homogeneity.

1. A full decision on names from a given earlier stage projects to that stage. Otherwise a contrary extension with compatible prefix would contradict the weak homogeneity fixing that prefix.
2. Coverage of the rank by bounded-name values, initially available below a master, must hold at the top to justify the formula translation. Evaluating a name involves the generic. The required invariance follows because the prefix maps of [D §8.1][D] commute with restriction and each prefix map and inverse are coded in the bounded rank. Translation of a name there gives a bounded name there, in both directions, and corresponding intermediate extensions agree.

With those imports the four forcing clauses work as stated. For negation project a possible full counterdecision above the prescribed bounded condition and every parameter stage. For an existential forced by a bounded condition, below any bounded extension first get a local witness by coverage. Decide which bounded name is used after strengthening if necessary. Project above its stage and the given extension. Conversely a full counterdecision projects to a bounded one contradicting density of the bounded witnesses. The proof needs no maximum principle in the choiceless ground and no density of bounded conditions in the inverse limit.

One can generate the needed partial-truth formulas by coding quantifier blocks as tuples. Use the same convention for the complexity classes as in the target axioms, or supply the finite normalization proofs. At each node of the forcing translation append the corresponding proof clause with its child derivations. Equivalently verify these recursions on codes in the surrounding ZF set, using satisfaction for set structures. Both polarities of the chosen universal test must be in $\Gamma$. The projected smaller generic then contains a bounded decision which the same ground translation at $\lambda$ verifies in the larger generic. This gives the desired correctness of $M_r$ in $M_\lambda$. The choice of $\Gamma$ precedes the choice of $r$.

Taking the greatest degree of the proof is legitimate only after this uniform construction. A generator can use one forced rank to verify the finite proof at that degree, then pass the numeric conclusion back by absoluteness. This proves the claimed arithmetic transformation from $E_{\rm sch}$ proofs to $G$ proofs under the stated imports.

## 4. The two converse translations and the barrier

**The rank model for diagrams.** A sufficiently high $e(b(m))$ reflects to the cofinal target the request for a map extending a bounded restriction, with the same critical point and image, height above a given bound and correctness of degree $m$. The original map witnesses the request in the larger rank. The restriction used as parameter belongs to the smaller target by the bounded image rank. A syntactic upper bound on $b(m)$ suffices, including all relativizations and the partial truth formula. The ground ranks in this calculation have Choice.

For the resulting model $V_t$, the parameters $p,q,U$ are shared. The derived measure belongs to $V_q$ by rank. For $A\subset V_p$, the image test at $p$ uses $i(A)\cap V_p=A$ and a reflected map agreeing with $i$ on $A$. This gives the measure-one conclusion for the acceptable smaller critical points. Decode rank-$p$ diagrams in $V_q$ with an invalidity flag. At $p$ in the image one gets the actual rank-$q$ target, hence the set of indices with valid decodings satisfying the given class formula has measure one. Class membership transfers up by $V_q\prec V_t$. The pointwise restriction of the smaller map preserves all truth tags by correctness on the single diagram definition. This argument quantifies over code and assignment, so the outer class scheme is checked by set satisfaction, with the same constants for every degree through $m$. Conversely the empty predicate in $T_m$ gives $e(m)$. This checks the recursive union with shared constants.

**Reconstructing $G$.** Include in the complexity budget the missing-configuration request both with the two indicated parameters and in its existential closure, and all matrices in the proof. In the notation of U §5, reflection to $V_t$ gives the upper configuration with prescribed critical point $p$ and image $q$. Reflecting the parameter-free sentence by $V_p\prec V_t$ gives the lower configuration in $V_p$. Its agreement on the listed formulas with $V_p$ gives agreement with $V_t$. The assertion of unboundedly many inaccessibles follows first in $V_p$ by using $p$ in $V_q$ above each given bound, then in $V_t$. The chosen inaccessible above both configurations provides a transitive ZF rank with subset closure. Each comparison factors through an elementary inclusion, an elementary embedding and agreement at the target on the matrix, using only parameters in the prescribed domains. A named upper cutoff in the matrix of the lower comparison would invalidate this calculation.

The operations on a supplied proof are finite list extraction, formula construction, complexity bounds and generation of the rank verification. All are uniform on the input codes. A fixed finite increase in the number of separated pairs can be met by repeating the same finite reflection argument. This verifies the limitation on using only $R(G)$ as input. If a consistent recursive extension $S$ of ordinary set theory proves $R(G)$, a reversal over PA to $R(S)$ would give $S$ its own consistency. In particular $D_\omega$ handles the required variable degree by the universal axiom and the set-rank calculation just checked.

For the barrier on a proposed old-parameter formula in U §7, include that formula and the corresponding unique-existence assertion in the reflected list. A unique ordinal then lies in the lower critical rank. A proposed definable test for cofinally many elementary ranks below that critical point would define its own truth there by the first sufficiently high passing rank. This uses the full parameters of the diagonal argument, including the particular old tuple. The obstruction concerns what the isolated comparison scheme can prove, and says nothing about extra relations of the finite table.

## 5. One fixed forcing and the first missing degree

Here is a useful refinement of the quantifiers in U §4. Retain one choice of the selection and its interpreted $G$ structure. In its ground rank $X$ the forcing $Q_\theta$ and the rank name $M_\theta$ do not depend on the degree. Let $e^*(m)$ denote the test for $e(m)$ in that forced rank with $q=\kappa,d=\lambda$ fixed. The smaller critical point and target height may vary. Set
$$
               P(m)\quad\equiv\quad
            1_{Q_\theta}\Vdash M_\theta\models e^*(\check m).
$$
All the parameters here are ground data and the test on the rank is via set satisfaction. Take degree zero to be trivially successful.

For each degree supplied to the proof generator, U §4 yields a condition forcing this test, by the two masters. Weak homogeneity at the empty prefix gives $P(m)$, since its statement is about the resulting rank with fixed ground ordinal parameters, independent of the generic used to present it. The master for the smaller map can vary. There is no need for one condition carrying all the smaller masters.

Write $I$ for the cut of the selected bottom arithmetic consisting of the images of the numerals of the arithmetic doing the construction. In a nonstandard model of PA these source numbers include all its own nonstandard integers. The cut is external to the selected set interpretation, but the relation between source numerals and selected names is available in the surrounding PA argument. Initiality follows by induction on the source number, using the successor and predecessor laws of the selected arithmetic. Name substitution and proof-line soundness for the same selection give
$$
              \forall m\in I\quad P(m)
$$
in this external sense. The internal test $P$ itself is downward closed in degree, by inclusion of the correctness classes. If it has a first failure in the selected ground, that failure lies strictly above every element of $I$.

Consequently one sufficient new result would be the following **specific** bound in the PA construction. If the selected ground sees any failure of $P$, its first such failure is at most the image of some source numeral. Alternatively it suffices to bound a first failure for the weaker test using $e(m)$ with no prescribed ordinals. The latter statement alone would also suffice, though the two bounds need not be equivalent as properties of arbitrary structures.

Indeed there would be no failure in the selected ground. The forcing adds no natural numbers, so the universal axiom would be forced. In detail, a condition forcing a failure can be strengthened to force a failure at some ground natural number, by the forcing theorem for the checked set $\omega$. The same argument from the outer master and homogeneity gives the ZFC assertion for the rank. Thus the selected structure verifies arithmetic reflection for $D_\omega$ by rank soundness and forcing absoluteness. For a supplied $D_\omega$ proof code in the surrounding arithmetic, its numeral is recognized as a proof in the selection by the bounded check. The selected halting witness passes back by common realization of the bounded computation test, as in [L3 of the audit][audit]. This would give $\mathrm{PA}+F\vdash R(D_\omega)$. No argument here supplies the first-failure bound.

## 6. Why bounding all the selected numbers cannot work

There is an independent incompleteness check on this approach. Put $T=\mathrm{PA}+F$, and write $F=\forall k\,\exists u\, B(k,u)$ with a bounded finite certificate test, using ordinary sequence coding and exponentiation. Let the selection have the uniform arithmetic satisfaction, proof-line soundness and bounded-numeral agreement used in [the audit][audit]. Assume $T$ is consistent.

Then $T$ cannot prove that every selected natural is bounded by a source numeral. Otherwise, by initiality, every selected natural would equal some source numeral. For each source $k$, use $F$ and send the actual finite certificate $u$ into the selection by its numeral. Bounded agreement gives the selected $B$ assertion. The proposed bound now implies that the selection satisfies the **whole** sentence $F$. As the selected arithmetic already satisfies PA uniformly on axiom codes, the same proof-line induction would prove $\operatorname{Con}(T)$ in $T$. This contradicts second incompleteness.

In fact it is enough for this contradiction to bound the least selected input with no selected F certificate, whenever there is one. A proposed transfer from arbitrary assigned numerical values must therefore exploit something specific to the new target. The numerical support construction does give a long chain at a fixed height for a named number. The [arity descent][arity] uses a fixed finite list of commands there. That argument alone gives no height bound covering a new syntax tree whose depth is the value assigned to the name.

**Decision — continue.** The recursive union strengthens the fixed degrees under the stated imports. Seek a descent for the particular failure in §5 using additional table interactions, or a comparison over a larger segment. The general numeral-bounding strategy is ruled out. The finite witness need not be changed.

[criteria]: ../../../method/criteria.md
[B]: ../exact-structural-reflection/F-bounded-embedding.md
[D]: ../exact-structural-reflection/F-super-A2.md
[ESR]: ../exact-structural-reflection/F-exact-structural-reflection.md
[ref]: ../exact-structural-reflection/F-ESR-referee.md
[audit]: ../full-domain-triples/reports/F-lower-bound-audit.md
[arity]: ../full-domain-triples/drafts/F-all-finite-subtleties.md
