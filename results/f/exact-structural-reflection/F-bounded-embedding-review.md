> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-exact-structural-reflection, commit 2b086f618514, path jobs/2026-12-27-f-exact-structural-reflection/F-bounded-embedding-review.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 6 links remapped. Not peer reviewed.

# Referee report on the bounded-embedding lower bound for F

27 December 2026 · Review of [F-bounded-embedding.md][D], version 0, 397 lines

**Verdict.** I would accept the extendible bound as a paper argument after the clarifications below, conditional on the earlier interpretation and Hu's local forcing lemmas. I found no fatal error. I also find the stronger scheme in §9 supported, subject to the uniform argument in part 5 below. The main new risk shared by all these bounds is the passage from a retained pair to a single legal record that handles arbitrary future inputs. I checked that passage in detail. No Lean verification was performed.

There is a shorter independent comparison with the old bound. **One seed and one membership record already give the measurable bound.** One measurable suffices to get a rank satisfying every old axiom, even the proper-class statement at $\omega^2$. Thus the strict improvement does not depend on nested seeds, full internal elementarity, forcing, or the earlier restart proof. It still depends on the new record argument. See part 6.

Write $R(T)$ for uniform arithmetic $\Sigma^0_1$ reflection with the proof conventions in [A, final L3][A]. In parts 2–4, $K$ before a test denotes its rejection at all permitted images, $\preceq$ is the reading preorder at a fixed cell, and a finite implication costs a uniform number of chain edges at sufficient height. A closure is a finite implication of contradiction. The base throughout is PA. The results below are implications from F.

| Claim | Assessment | Critical dependency |
|---|---|---|
| $R(\mathrm{ZF}+E)$ for (7) of the draft | Supported | One simultaneous interpretation, a graph admitted by the label filter, and transfer of set satisfaction |
| $R(\mathrm{ZFC}+\exists\text{ a measurable})$ | Supported independently of (7) | The restricted recording argument in part 6 |
| $R(\mathrm{ZFC}+\exists\text{ an extendible})$ | Supported given (7) | A master condition for one bounded source and reflection by inclusion |
| $R(T_{\rm corr}+\exists\tau\,(\mathrm{Inacc}(\tau)\land V_\tau\models T_{\rm corr}))$ | Supported with the uniformity details in part 5 | Recursion on codes outside the three ground ranks |
| $R(\mathrm{ZFC}+A_2)$, almost hugeness with Choice, or a Vopěnka cardinal | No such inference here | The argument gives individual lifts and correctness for formulas. Coherence of a full lift or control of arbitrary predicates would need more. |

Here $T_{\rm corr}$ adds to ZFC one proper-class axiom for $C^{(n)}$-extendibles for each positive numeral $n$, using [Bagaria §3][Bag]. Equation (7) has the shape of [Solovay, Reinhardt and Kanamori §8, p. 110][SRK] with the domain height equal to the image of the critical point. The base of (7) is ZF.

## 1. Scope and tests against the finite statement

I used the [project criteria][guide], the drafts [L][L], [S][S], [I][I] and the [lower report A][A] at commit 4407ff324c48cb16f221b3a9e9e639b0b52ed21a, and [Hu §§5–9, 15–16][Hu]. I checked the interfaces with L1–L4 and the proof templates of A. I did not independently formalize all of A or re-audit the separate upper bound.

For $L_x(y)=x*y$, F asks, for every $k$, for a finite left-distributive table with $e*x=x$, $x*e=e$ and a total preorder $x\le y\iff L_x^3(y)=e$. Mark $k$ quotient levels below the top. Every increasing triple $a<b<c$ of marks has a row at $a$ sending $a\mapsto b\mapsto c$. For every $a<b<c<d$ a row witnessing that triple can be chosen to send every level below $c$ below $d$. It may depend on $d$.

For a quadruple witness, $i<b$ gives $x(i)<c$ and $x^2(i)<d$ even for levels created in earlier steps. This is what keeps a whole old configuration visible. The elementary [triples-only construction][P] is the relevant control. All extra records are built in the proof. The question places no demand on the finite witness to supply them.

**Independent small check.** I generated the classical 32-element table in residue notation by descending rows, removed 1, and checked closure, left distributivity and the preorder against valuation. The marks $0,1,2,4$ work with rows $17,13,3,2$ in lexicographic order. Closing the identity under left composition gives 31 transformations on the remaining elements and 25 actions on levels. On all 961 ordered pairs I checked raw intertwining and the transported maximal initial fixation bound for a chosen word. A useful failure test is $L=L_{16}$, $p=5$, $t=4$. Then $L$ fixes all levels below 4, the orbit of row $p$ starts $0,1,3$, yet $Lp=21$ and $5*5=6\ne22=21*5$. This calculation tests the algebra. It cannot test the full label construction at that height.

## 2. The earlier row, the late pair and the two signs

**Slot law, lines 42–94.** Using only the quotient action as a raw index fails the preceding test. With the full table monoid, choose one word for each ordinary action, and keep the actual element $p$ for the distinguished row. The special update is $p\mapsto Jp$. The important equalities are equalities of transformations on the original table. Their equalities on labels follow by slot composition whenever defined.

Suppose $L$ fixes below $t$. In comparing the two profiles, $K$ is allowed to kill $t$ while preserving the old prefixes. The coordinate domains are identical because $L$ fixes the old coordinates. For $I=K\triangleright L$, factorwise transport gives $IK=KL$ and fixation below $Kt$. Both $KO_0$ and $KD_0$ are strictly below $Kt$. Even when $Kt$ is the top, $I$ therefore fixes **every auxiliary label** at those times by the self-slot rule. For arbitrary $u$ at $KO_0$,

$$
L_{KLp}u=L_{I(Kp)}(Iu)=I(L_{Kp}u)=L_{Kp}u.
$$

Proving this only on $u$ of the form $Ku_0$ would leave a gap. No surjectivity is available. Enumeration first and recognition of a record afterwards are consistent. The filter sees the two finite reading tables, bits and future indices. It never calls a semantic test for being the intended graph.

**Late pairing, lines 100–120.** For a last column $E$, the position-seven witness $Q$ from $O$ to $E$ fixes the cell of $x$ since its entire support is below $p_d=O_0$. At $QO$ take the extension of the original $x$ to $E_0$. Its qualification uses agreement through index six. The new source is $Qx$ and the new row is $L_{Qp}$. The fixed-cell inequality and the edge $QD\to QT$ give the pair. The same action preserves all older pairs. This fails at the endpoint $d$ itself. A test or record that kept the *old numeric value* of $d$ here would be invalid.

For (4), use a new position witness from $O$ to the current $T$. At time $IT_0=QD_0$, for $I=Q\triangleright P$, one has $Ix\preceq I(Qu)=Q(Pu)$. Extension to $QT_0$ gives the comparison with $Qx'$. Arguments held constant must be strictly below $c$, where both images lie below their common extension. This is exactly where the two different range hypotheses enter.

**Opposite answers, lines 124–153.** This is the part I would keep as a separate lemma. On a chain with an actual pair $(x,x')$, a putative witness to $A^\epsilon$ supplies a second image $x''$ and a qualified $z\succeq y$. Raise the opposite ordinary sign at $y$ to $z$. Use the two images, in the appropriate order, in

$$
\chi(v,w)=\exists z\,(\phi(v,z)\land\neg\phi(w,z)).
$$

The positive sign on the images follows because at every allowed image of the prefix the transported witness refutes the inner denial. On $(x,x)$, introduce a temporary qualified $z$. The rejections of the two opposite constituents close by ordinary complementarity. Compress to obtain the negative conjunction, then abstract $z$ against its rejection to obtain the negative existential. Equation (4) now closes the original premises. Holding $z$ fixed in (4) would have been illicit.

For clarity the four implications needed on fully qualified in-range inputs reduce to

$$
A^\epsilon,\ D_\phi^{-\epsilon}(x',y)\ \Longrightarrow_{\rm fin}\bot,\qquad
D_*^\epsilon,\ D_\phi^{-\epsilon}(x',y)\ \Longrightarrow\bot .
$$

The first gives $D_\phi^\epsilon\Rightarrow_{\rm fin}D_*^\epsilon$ by compression, the second uses $z=y$. Branch on the ordinary signs to close both clashes for the new signs. Without a pair, first move the entire offending realization by the one-edge operation. The original premises persist. This also explains why no assertion of pointwise bivalence at a prefix is needed.

## 3. Admission of the record and the graph

**Lines 155–184.** In both reading commands the visibility guard is $Jt_2<s$, including when the natural rank of one sign is smaller. Use the endpoint filter and the changed first bit of L §6B throughout. Low qualification alone suffices on the temporary pairs in the command. All three labels, including the recorder, must be fully qualified for the final filter test.

* In the first closure, take $W$ from the record origin $U$ to the last column $F$ at position two. A failed reading witnessed by $J$ leaves $JWT^N_H<JWF_0\le JF_2<s$. Thus the entire part on which complementarity is needed, with both seeds, still exists. At $JWT$ the first comparison is $JWu\preceq Ju\preceq u_1$. Only the ends of this composite comparison need low qualification. The final rejection passes from $JWV$. This is a genuine contradiction on a long retained chain.
* In the reverse closure, put $C'=WV_{\le r}$ and take $Q$ from $U$ to $T$ at position $r+1$. Now $QC'_r<QT_2\le T_{r+1}$. Write $I=Q\triangleright W$. Since $Q$ extends the parameter at $U_0$, the identity $I(Qh)=Q(Wh)$ gives the required parameter at the common time. Transport the rejection by $I$ and pass it on the two prefixes. The witnesses $Q,I,Q\triangleright Q$ give low qualification of $Qu\preceq u\succeq Iu$ after extension. This violates the command directly. It would be an error to demand complementarity on the possibly truncated prefix $QC'$.

Abstracting the fresh inputs in these closures is legitimate with the old seeds retained. Pairing demands are imposed on names in the eventual selection. They are never prerequisites on new command variables. The two closures and storage now give a single selected $Z$ for all subsequent names, hence (6). For bisimilarity use (4) with two equal sources to remove ambiguity of pairing, then with equivalent sources to descend to classes.

**Where the set comes from.** Membership $N_d\in N_b$ uses the row of all well-founded representatives below $d$, coded at $d<b$. Likewise $N_b\in N_f$. Thus $N_d\times N_b$ belongs to $N_f$. Use *ambient label comprehension* on representatives of this product with the existing $Z$ as parameter, followed by ambient subset closure. Applying Separation inside $N_f$ directly with the external pairing schedule would be unjustified. Neither $Z\in N_f$ nor $N_d\prec N_b$ is required.

The simultaneous seeds fit the available levels. The inner configuration starts at the same marked $S$ before the outer fresh step. Bound all of it below the new first image. Applying $P^2$ transports its base to $D$ and its critical cell to $b$. For the other seed, compose $S\to PS\to PU^0$ and apply $P$ once, and apply $P^2$ to $S\to U^0$. These give the two required edges to the common present. The final move off the base is simultaneous. No third application to the old chain occurs.

## 4. Internal elementarity and the forcing argument

**Lines 186–231.** External agreement one formula at a time would not suffice. Use the fixed predicate for satisfaction of a set structure on a code and assignment. Rank sequences in each segment are absolute up to its height because all ambient subsets of its sets are present. Finite assignments and partial satisfaction tables for a rank are bounded by products and power sets of sets in the segment. Their uniqueness and agreement use induction on codes with the same natural numbers. For an assignment $s$ of length $n$, transfer evaluation at every $i<n$ with $i$ fixed. This gives $j(s)(i)=j(s(i))$ even for internal lengths. One may restrict all intermediate rank tests to heights above $\omega$.

A cofinal function from a lower rank into $\kappa$ would belong to $V_\lambda$. Its image has the same domain and values but must be cofinal in $\lambda$. Transfer the no-map assertion in the ranks of heights $\kappa+\omega$ and $\lambda+\omega$ to get the analogous property at $\lambda$. These ranks contain all candidate graphs.

For a subformula-closed list in the surrounding ZF, bound the least ranks of witnesses in $B$ for parameters from each bounded input rank. The no-map property at $\lambda$ bounds the values. Iterate the bound through $\omega$. This yields cofinally many reflecting heights, uniformly for internal formula lists. Pairwise agreement on the list transfers between the image ranks by a larger bounded rank test. Induction on subformulas gives agreement with their union $C$. Finally transfer by $j$ the relativized agreement of $A$ with $B$ to get $B\prec C$. This uses no elementarity between the middle original segments.

**Precision correction to lines 222 and 249.** In fact $j\notin C$. Its ordinal images are cofinal in $\theta$, whereas every member of $V_\theta$ has bounded rank there. In contrast, if $X\in B$ and $X\subseteq V_\alpha$ for $\alpha<\lambda$, the graph $j\!\upharpoonright X$ is bounded in rank by $\max(\alpha,j(\alpha))$ plus a fixed finite overhead, and belongs to $C$. The distinction persists in the argument with names.

**Lines 247–266, compared with Hu Lemma 15.1.** The only use of the whole ground graph in Hu's restriction argument can be localized. For a name $\sigma$ for a set on the left, take the restriction to its set of potential member names. Pair their values with the values of their image names and restrict to $\sigma^G$. Repeat at the second lift, using the first restriction argument on the new set of names. All these functions on individual sets belong to the appropriate right-hand model.

The split collapse has the same lower factor on both sides. The larger collapse well orders the bounded set of potential names. The tail adds no shorter histories under the available dependent choice, and the small-forcing calculation identifies the left model with the rank of height $\lambda$ before the tail. Thus the original rule can be followed on the right, and the restriction just obtained maps that sequence to a solution of the image rule. This recovers Hu's increase of dependent choice. The subsequent iteration and stabilization use Hu §§16.1–16.2 and Lemma 16.2 **inside** $C$. The choice of a further inaccessible above the entire image in Hu §16.3 is neither available nor needed.

**Lines 270–302.** I would add the following details when writing this as a proof.

1. Use stabilization at $\alpha+\omega$ to choose an arbitrarily late successor $\xi<\lambda$, above $\kappa$ and a stage supporting $p$, with the size assertion about the **prefix extension**. Decide the ordinal by strengthening. If desired, project that strengthening to $\xi$. Any incompatible decision about this prefix fact could be spliced with the discarded tail. There is no need to choose one $\xi$ uniformly for all generics.
2. In $C$ use the externally identified element $j\!\upharpoonright Q_\xi$. For $q\in G_\xi$, $j(q)\upharpoonright\lambda=j(q\upharpoonright\kappa)=q\upharpoonright\kappa$ by direct support at $\kappa$. In particular the prefix is in $G_\lambda$. A common strengthening in $G_\xi$ witnesses directedness of the tails.
3. For a direct limit $\rho>\lambda$ the map on all $q\in Q_\xi$ giving the bound of the support of $j(q)$ below $\rho$ is a ground set in $C$. Its domain has rank below $\lambda$, so its range is bounded in $\rho$. Separately, in the $Q_\lambda$ extension the entire $Q_\xi$ has size below $\lambda$ by stabilization. Hence each coordinate family is small enough in all later extensions. These are the two distinct hypotheses of Hu Lemma 16.1.
4. In the resulting lift the size bound transfers to $j(\alpha)+\omega$. The source rank of height $\alpha$ stays fixed by tail closure. The restricted graph exists by the bounded-name argument. Thus $C$ satisfies the **existential forcing assertion** in lines 293–294. Its free parameters are just $p,\alpha,\kappa$. Reflect by inclusion, then apply the same inclusion upward to the forcing predicate with the reflected witnesses. The new graph has rank below $\lambda$, and the new size bound protects both ranks through the tail. Density for each $\alpha$ suffices by deciding any name for an offending ordinal.

All references to generic extensions here can be read using set forcing over the surrounding ZF. The rank used for the conclusion is $(C[G_\lambda])_\lambda$. No identification of $C[G_\lambda]$ with the whole outer rank of height $\theta$ is required.

## 5. The correctness scheme and uniform proof codes

**Lines 310–332.** In the following display $V_\zeta[G_\zeta]$ is always read as the stable rank $W_\zeta$ of the extension. The usual small-forcing lemma does not apply to the entire direct limit at its own height. The strongest assertion needs a single induction in the surrounding ZF. Here is a precise statement to insert. For an eligible height $\zeta$ in §9.1, put $M=V_\zeta$, $W_\zeta=(C[G_\zeta])_\zeta$. For every internal formula code $e$, a condition $p\in Q_\zeta$ and bounded-stage names $\vec\sigma$ from $M$, prove

$$
\operatorname{Sat}(M,F_e,(p,\vec\sigma))
\quad\longleftrightarrow\quad
p\Vdash_{Q_\zeta}^{C}
 \operatorname{Sat}(\dot W_\zeta,\check e,\vec\sigma^{\,G}).
$$

On the right this is forcing for a single set-satisfaction formula, with names translated to the larger forcing. On the left $e\mapsto F_e$ is the syntactic operation of §9.1. The display is evaluated outside $M,C$.

* Atoms are decided by forcing at a common bounded stage, by factorization and absoluteness of the recursion on names. Conjunction is immediate. For negation, all stronger conditions belong to bounded stages since the limit is direct.
* For existence, below any extension forcing existence, strengthen to obtain a witness name, bound its rank below $\zeta$, then strengthen to obtain a stabilization stage and a name at that stage for its value. The name can be taken in $M$ by the bounded-name hierarchy. Each choice is local below a condition. Conversely a dense family of such instances forces existence. This proves the induction step without a maximum principle.
* To transfer a decision use both $F_e$ and $F_{\neg e}$ on the smaller condition and its name tuple. The projection of the larger generic meets the deciding dense set. Stabilization keeps the smaller rank fixed. For $\Sigma_n$ agreement one can use codes for a universal $\Sigma_n$ predicate and its negation, with assignments as parameters.

For each internal $n$, construct the actual code of the enlarged existential assertion of §8.3, inserting the finite agreement formulas by syntactic relativization. Satisfaction in the set structures $B,C$ verifies this transformation by induction. The witness $\delta=\lambda$ works in $C$ since $B\prec C$. Reflect the enlarged assertion. The resulting $\delta<\lambda$ has the required agreement with $B$. Neither the truth predicate of $C$ inside $C$ nor one ordinal correct for every $n$ is required.

The same induction applied to the ground $A\prec B$ gives $W_\kappa\prec W_\lambda$. For each bound below $\kappa$ the larger rank witnesses existence above the bound using $\kappa$. Reflect down, universally quantify there, and transfer the resulting sentence back up. This works uniformly for the scheme codes. The set $W_\kappa$ belongs to $W_\lambda$, which computes its satisfaction correctly. Thus the extra rank-model axiom follows. The scheme concerns definable classes. This proof gives no arbitrary-predicate Vopěnka assertion.

**Lines 340–369.** Finite multiplicity is compatible with the nesting argument. For proof checking one can first take the maximum requested multiplicity and use that many seeds plus a final envelope. The argument supplies no infinite internal sequence. For the main bound the seed count is fixed. A history is a finite code with a fixed arithmetic realization predicate. Computing the action profiles and the two new tests after label enumeration adds no truth oracle. PA uses induction for least open extensions and for common realizations of finite lists, including nonstandard lists. The original bottom induction applies only to ordinary formulas. The extra assertion $E$ is fixed, and the set-forcing proof uses satisfaction of set models. For the final implication one can use a fixed universal halting formula and the PA-verifiable translation of proof checks in A. Merely obtaining a separate external theorem for each standard $n$ would leave the single rank-model claim unjustified.

## 6. A shorter route to a strict improvement

This is an additional argument. It isolates how much of the draft one needs before any forcing.

### 6.1. Obtain a measure without the full graph

Keep only the first seed of L §6A. Write $O=PS$, $D=PO$, $d=Pc$, and retain the original comparison of [S §3][S] for inputs **at $c$**. Work with $N_c\prec N_d$ and the ambient Zermelo interpretation of [L §7A][L]. Put $\kappa=\mathrm{Ord}\cap N_c$ and $\lambda=\mathrm{Ord}\cap N_d$. Then $\kappa\in N_d$ and $\kappa<\lambda$.

Use exactly the row profile of the draft, restricting the new test to $\operatorname{cell}(x)=\operatorname{cell}(y)=c$. Record at $d$, which is already eligible. This choice only needs the two input cells to be strictly below $d$ and the profile to precede the record origin. The extra space above the target cells in the draft was for recording arbitrary image representatives. Take $\phi(v,z)$ to say that both are well-founded and $[z]\in[v]$. This change is legitimate. The range test is covariant and reflected, the two arguments lie strictly below the recording cell, the two candidate images of $x$ lie at $d$, and the comparison via $\chi$ uses only two pairings at $c$. The formula inside the test may quantify over the full auxiliary structure. The record's input restriction does not constrain the image argument of that formula. Request pairings only for names at $c$.

Every ambient set all of whose elements belong to $N_c$ has a representative at $c$. Use comprehension on the well-founded labels strictly below $c$ with the desired membership predicate. In particular choose $k$ there representing $\kappa$. Every $X\subseteq\kappa$ in $N_d$ likewise has a representative $x$ at $c$. Define

$$
X\in U\quad\Longleftrightarrow\quad
\exists x\text{ at }c\ \big([x]=X\ \land\ R(Z,x,k)\big)
\quad\Longleftrightarrow\quad \kappa\in [x']
$$

where the last evaluation uses any such $x$ and any retained partner $x'$. The equality transfer in (4) makes it independent of both choices. The **first** definition is an ambient label formula, hence gives an ambient subset of $\mathcal P^{N_d}(\kappa)$. Subset closure puts $U$ in $N_d$. The last evaluation is a proof device, with no quantification over the external schedule inside the model.

Transfer with $c$ becoming $d$ takes the ordinal height $\kappa$ to $\lambda$ and fixes every individual ordinal below $\kappa$. Consequently complementation relative to $\kappa$ transfers to complementation relative to $\lambda$. The full set is in $U$, the empty set and singletons are out, and finite intersections transfer.

For the important completeness step, a family $\langle X_i:i<\alpha\rangle$ in $N_d$, $\alpha<\kappa$, need not itself have a representative at $c$. Instead code it by

$$
S=\{\langle i,\beta\rangle:i<\alpha,\ \beta\in X_i\}.
$$

Every ordered pair here belongs to $N_c$, so $S$ has such a representative. Pair that single representative and one for the intersection. For each $i<\alpha$, comparison with $i$ held fixed transfers the section equation to $S'_i=X'_i$ on classes. The defining equation for the intersection transfers with the same $\alpha$ and with $\lambda$ as upper bound. If every $X_i\in U$, the point $\kappa$ belongs to every section of $S'$ and hence to the image of the intersection. Universally quantifying over a single arbitrary named index avoids choosing an internally long sequence of partners. It proves completeness in $N_d$. Similarly a regressive graph on a measure-one set is coded by pairs from $N_c$. Its image value at $\kappa$ is below $\kappa$ and is fixed. The corresponding fiber is measure one. This gives normality. A bijection with a smaller ordinal is excluded by completeness applied to singleton complements, so $\kappa$ is an uncountable cardinal.

Finally use the predicate hierarchy $L[U]$ inside $N_d$ as in §7. The trace on constructible subsets of $\kappa$ is a set there by bounding their entry stages and using the predicate at a later stage. For uniform proof translation use A's final L3, step 5, with the unary predicate restricted at each level. In the reflection construction the least witness stages are definable in ZF with $U$ as a set parameter. At the defining level the predicate is available by construction, and the canonical definitional order gives Choice. This yields $R(T_m)$, where $T_m=\mathrm{ZFC}+$ “there is a measurable cardinal.”

### 6.2. One measurable suffices for the old proper-class scheme

Work in $T_m$ and let $U$ be a normal measure on $\kappa$. Write $P_\xi$ for [I §1][I], starting with stationarity and iterating homogeneous refinement for every list. Every $Y\in U$ satisfies $P_{\omega^2}(\kappa,Y)$. At a successor, decide each coordinate by the measure and diagonally intersect the resulting sets with $Y$. At limits use induction.

To turn the local observation in §7 into a proper-class result, reflect this fact **below** $\kappa$. Take the normal ultrapower $i:V\to M$. Every $X\subseteq\kappa$ belongs to $M$ since $X=i(X)\cap\kappa$. The same restriction works for subsets of $\kappa\times\kappa$, hence for lists. The clubs, candidate homogeneous subsets and all tests in the recursion agree. Induction through $\omega^2$ therefore gives $M\models P_{\omega^2}(\kappa,\kappa)$. This does not require $U\in M$. Also $\kappa$ is inaccessible in $M$. For

$$
S=\{\rho<\kappa:\rho\text{ inaccessible and }P_{\omega^2}(\rho,\rho)\}
$$

we have $\kappa\in i(S)$, hence $S\in U$. Equivalently one may use the well-founded set ultrapower of $V_{\kappa+\omega}$ for this fixed calculation. Lists, the relevant subsets, and the sequence of positive families through $\omega^2$ require only finitely many ranks above $\kappa$.

Thus $V_\kappa$ satisfies ZFC and the proper-class axiom at $\omega^2$, so it satisfies the entire old recursive scheme by monotonicity, uniformly in the numeral. Write $T_o$ for that old scheme over ZFC. We have $T_m\vdash R(T_o)$ and over PA, $R(T_m)\Rightarrow R(T_o)$ by proof translation. A reversal provable in PA could be used inside $T_m$, giving $R(T_m)$ there and hence $T_m\vdash\mathrm{Con}(T_m)$, impossible if $T_m$ is consistent. This compares reflection principles. It does not separate F itself from the new lower bound.

## Recommendation

**Continue with F.** The first target I would formalize is the signed membership record on a single cell, followed by the section argument in part 6. It tests the main new finite mechanism and already proves a strict improvement. For the full result I would next isolate the bounded-name restriction lemma in part 4 and the satisfaction identity in part 5. No change to F is needed. This review establishes neither priority nor a reversal to LT.

[D]: F-bounded-embedding.md
[guide]: ../../../method/criteria.md
[L]: ../full-domain-triples/drafts/F-two-copies-Mahlo.md
[S]: ../full-domain-triples/drafts/F-all-finite-subtleties.md
[A]: ../full-domain-triples/reports/F-lower-bound-audit.md
[I]: ../full-domain-triples/drafts/F-iterated-ineffability.md
[P]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[SRK]: https://math.bu.edu/people/aki/d.pdf#page=38
[Bag]: https://arxiv.org/pdf/1908.09664
