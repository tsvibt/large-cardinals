> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-hugeness-literature-review, commit 3a5bfc742c2e, path jobs/2026-12-27-f-hugeness-literature-review/F-hugeness-literature-review.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 7 links remapped, 3 private links replaced by links to the imported notes. Not peer reviewed.

# Has anyone already proved F?

**Full-domain triples, finite left-distributive algebras and fixed degrees of hugeness**  
Literature review and mathematical comparisons · 27 December 2026

## Finding

I found **no earlier statement of F, no published calibration of its full-domain clause, and no earlier proof I could identify of the uniform principle from a fixed degree of hugeness**. There are important qualifications. The underlying algebra has a name, the method of realizing all triples predates F by decades, and the positive answer under sufficiently strong hypotheses can be extracted quite directly from old work. The following are different priority questions.

| Question | Best answer I found |
|---|---|
| Has the underlying finite algebra been studied? | **Yes.** It is exactly a finite reduced permutative LD-system with fourth right powers equal to the left identity, before imposing the marked configuration. See §2. |
| Has someone asked for finite systems with long prescribed critical-point inequalities? | **Yes.** Van Name asked such a question in 2019 and proposed a broader large-cardinal calibration program. His particular long-chain condition fails inside the class used by F. |
| Has someone realized all triples and more? | **Yes.** Dougherty realizes every finite increasing subsequence of a critical orbit. A finite version followed by a cut proves F in special subalgebras of ordinary Laver tables under LT. See §3 for the deduction. |
| Is F thereby an old theorem with the same hypothesis? | I found the ingredients. I did not locate an earlier statement of the cut-down problem. Using a long single orbit spends a hypothesis the project is trying to avoid. |
| Are there unrelated finite principles at roughly this large-cardinal scale? | **Yes.** Friedman has several families of finite combinatorial claims concerning a whole hierarchy of huge cardinals. The distinction between consistency and arithmetic soundness changes even the direction of possible implications. See §§5–6. |
| Is there an established natural finite analogue calibrated to one almost huge, one huge or one 2-huge that settles this comparison? | I found no close match. There are fixed-level results on *single instances*, on finite **lengths of sequences of infinite objects**, and on computations with restricted proof budgets. These answer different questions. |

**Best claim to investigate for priority.** Arbitrarily large marked sets in finite permutative systems of uniformly bounded one-generator size, with a row for each triple that acts below the next mark on the *whole* initial segment. The most consequential potential result is a lower bound for that one extra condition together with a uniform upper proof using a fixed amount of closure. Priority remains open.

## 1. What the statement asks for

I used the [project definition][F] and checked the [project criteria][guide]. In a finite multiplication table with distinguished $e$, put $L_x(y)=x*y$. Require

$$
e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z).
$$

Require $x\preccurlyeq y\iff L_x^3(y)=e$ to be a total preorder. Let $\delta(x)$ be the class of $x$, let $\infty=\delta(e)$, and write $x(i)=\delta(x*y)$ for $\delta(y)=i$. This is well-defined. Mark $k$ distinct classes below $\infty$.

1. For each marked $a<b<c$ there is a row $x$ with $\delta(x)=a$, $x(a)=b$ and $x(b)=c$.
2. For each marked $a<b<c<d$ there is such a row with $x(i)<d$ for **every realized level $i<c$**.

F asks for such a table for each $k$. It is arithmetic $\Pi^0_2$ with a primitive recursive test. P drops the second rule. Only the least subsequent mark $d$ needs testing for a given triple. The final triples still need rule 1. The row chosen for one triple need have no relation to the row for another beyond their coexistence in the algebra.

**Small example, rechecked.** Use the classical Laver table $A_5$ on residues modulo 32 with left identity 0, delete 1, and use 2-adic valuation for the levels, assigning 0 the top level. With marks $0,1,2,4$ the following are valid choices. The first three columns after the triple show labels.

| Triple | $x$ | $x*x$ | $x*(x*x)$ | Size of $\langle x\rangle$ |
|---|---:|---:|---:|---:|
| 0,1,2 | 17 | 18 | 28 | 16 |
| 0,1,4 | 13 | 14 | 16 | 8 |
| 0,2,4 | 3 | 12 | 16 | 8 |
| 1,2,4 | 2 | 12 | 16 | 8 |

Row 17 sends the entire segment below 2 to levels 1 and 2, both below 4. Here the extra test is automatic because both inputs are already specified. §4 gives an example where it has real content.

**The extra information.** For $i<b$, strict increase gives $x(i)<c$. Rule 2 then gives $x^2(i)<d$. An entire earlier configuration, including unmarked parameters created by multiplying rows, can be transported twice without reaching the top. The first test alone allows the second copy to disappear. The [project construction of P][P] gives minimum ordinary widths starting $2,3,5,17,65537$ for $k=2,3,4,5,6$, with recursion $b_{k+1}=1+2^{b_k-1}$. Thus even striking growth and all marked triples together have a direct finite explanation. The new demand controls the intervening levels forced by that growth.

## 2. The closest earlier finite algebra

### 2.1 Van Name's language gives an exact restatement

Joseph Van Name, [*Generalizations of Laver tables*][VN] (2018), Definitions 2.7, 2.12–13, 2.18–19, 2.24 and Theorem 2.21, develops permutative left-distributive systems, critical points, and the action on them. In the reduced case the left identity is unique. Write $x^{[1]}=x$, $x^{[r+1]}=x*x^{[r]}$.

**Comparison proved here.** The unmarked tables of F are precisely the finite reduced permutative LD-systems satisfying

$$
                     x^{[4]}=e\quad\text{for every }x.
$$

Their critical orders and actions agree. Thus F can be posed entirely in the existing terminology by adding the two marked conditions. The following verifies both directions.

* From F, reflexivity gives the power identity, and any left identity must be $e$ by that identity. For the level facts, use the [project's cut argument][U]. Put $U_x=L_x^3$. An endomorphism $T$ fixing $e$ satisfies $TL_x=L_{T(x)}T$, hence preserves order and ties. The top is a singleton. We have $U_xL_x=U_x$, $U_x^2=U_x$, and $a\preccurlyeq b$ iff $U_aU_b=U_a$ by transport and evaluation at $b$. For $a\prec b$, $w=U_b(a)$ is nonidentity and fixed by $U_b$, so $w\prec b$. Thus $U_w=U_wU_b=U_bU_a$. Evaluating at $a$ gives $w\preccurlyeq a$, and $U_a(w)=e$ gives the reverse comparison. In particular $U_b$ fixes lower **levels** and kills the rest. When $T(a)\ne e$, $U_{T(b)}T(a)=T(w)\ne e$. This proves strict increase up to saturation. Finiteness makes the action extensive. Consequently $L_x$ fixes all levels below its own and raises every ordinary level at or above it.
* In Van Name's Fibonacci recursion a consecutive pair evolves by $(p,q)\mapsto(q,q*p)$. While both are ordinary, if $\delta(q)\le\delta(p)$ the maximum level strictly increases. Otherwise the two levels swap and the next step increases the maximum. Finiteness forces a left identity. The left-ideal condition follows from $x*e=e$. This verifies permutativity.
* Conversely the defining left ideal with a unique left identity gives $x*e=e$. Van Name's critical order compares $x$ with $y$ by eventual arrival of $L_x^r(y)$ at the identity. Theorem 2.21 gives a linearly ordered set of critical levels and the monotone action fixing lower levels. Three applications kill the level of $x$ by the power identity, hence all higher levels. They cannot kill a lower one. This gives exactly the three-step comparison.

Passing to a quotient by a maximal congruence keeping $e$ a singleton preserves the test, because a product equals $e$ in the quotient exactly when it did before. Levels and their action are unchanged. Thus one may even ask for critically simple witnesses in the sense of [Van Name's quotient question][simple]. None of this requires identifying two labels merely because they act alike on levels.

### 2.2 A sharp bound on single generators

By A. Drápal, [*Finite left distributive algebras with one generator*][Dra], Theorem 2.6, a finite monogenerated left-distributive groupoid with a left identity is a classical Laver table. In our case every nonempty singly generated subalgebra contains $e=x^{[4]}$. In a nontrivial classical table its generator has to be residue 1, since 1 cannot be obtained as a product without already having 1 as the right input. In $A_5$ the right powers of 1 begin

$$
                     1,\quad 2,\quad 12,\quad 16.
$$

The last is nonzero. Every larger classical table projects to $A_5$. In $A_4$ the same list reduces to $1,2,12,0$, and smaller tables are projections. It follows that

* **every one-generated part of an F witness has at most 16 labels**, with equality in the example above,
* a row witnessing an ordinary triple generates exactly $A_3$ or $A_4$, since its third right power is nonzero, and
* the identity survives subalgebras and quotients, excluding even an $A_5$ subquotient.

Conversely, within finite reduced permutative systems, if every cyclic subalgebra is a classical table of size at most 16, its generator has fourth right power equal to the ambient $e$ whenever it contains $e$. Permutativity applied to $(x,x)$ supplies $e$ in every cyclic subalgebra, so this is also an equivalent size formulation. A row's action on other generators can still see many levels. A reduction to LT would have to exploit interactions or construct a different table.

### 2.3 What was actually asked before

Van Name's questions are exceptionally close as a research program. They deserve prominent citation even if the current bounds hold.

| Source | Earlier problem | Specific difference |
|---|---|---|
| [MathOverflow 323968][moLC] (2019) | Associate a large-cardinal assertion to a finite system by asking for a realization from elementary embeddings. Compare strengths as the system varies. | The finite algebra is supplied. F asks which finite configurations exist internally, without an embedding-realization predicate. |
| [MathOverflow 323943][moOrd] | Calibrate systems by ordinal strength, respecting subalgebras and quotients and testing constructions. | §4 gives a direct obstruction to using the maximum F mark count as a monotone score on individual systems. |
| [MathOverflow 324454][moSeq] | Find arbitrarily long strictly increasing critical-point strings of terms $x^{[i]}*y$ in finite systems. | In F the fourth term is $e*y=y$, whose level is at most the first term's. Even four such successive terms starting at $i=1$ cannot strictly increase. F varies the row. |
| [MathOverflow 322023][moExt] and [326024][moFib] | Extension questions and identities involving Fibonacci terms. | Related ways of measuring what survives increasing the algebra. Termination for a pair, allowing the pair to vary, differs from simultaneous control of all inputs below a specified level. |
| [Generalizations][VN], Theorem 7.21 and Problems 10.2–4 | Multigenerator inverse limits and freeness, and how much hugeness such results require. | The proposed calibration lies in the same field. Freeness and separation of arbitrary terms are much less restricted than F's fixed right-power identity. |

A related observation in [Van Name's paper][VN], Theorem 1.17, concerns a universal implication in finite tables under a hierarchy of huge-cardinal assumptions. Universal identities or implications on given finite tables typically give $\Pi^0_1$ sentences. See §6 for why that change matters. I found no source asking for the specific initial-segment test together with simultaneous triple coverage.

## 3. How close the old embedding results come to a proof

### 3.1 The pattern predates F

[Laver][Lav] analyzes elementary embeddings under application and the finite quotients behind the tables. The particularly relevant passage is [Dougherty, *Critical points in an algebra of elementary embeddings*, §2, pp. 3–4][Dou]. Given a single critical sequence, **any finite increasing subsequence** can be the beginning of the critical sequence of a suitable term in the same algebra. His subsequent constructions use overlapping strings of points and amplify the number of intervening critical points. See also his [second paper][Dou2].

[Renrui Qi, *Notes on Laver Tables*][Qi], Definitions 2.2, 2.6 and 2.9, Lemmas 2.3 and 2.11, and Theorem 2.25 with Remark 2.26, is a closer modern comparison than a search for “almost huge” alone suggests. It studies subdivided chains, shared trajectory data, agreement and realizations of basic Laver patterns using critical sequences. These patterns are useful models for the rows in a proof. F discards the common generating embedding and the need for a specified derivation of each row, imposes a universal bound on right powers, and puts a test on every intermediate input of the resulting algebra.

### 3.2 A finite deduction from the old results

Here is an explicit way to answer **“already proved?”** in the corollary sense. For the classical $A_s$ put

$$
 B_s=\{x\in A_s:L_x^3(x)=0\}.
$$

Let $F_{\rm classical}$ require the entire table in F to be some $B_s$. Then

$$
                \mathrm{PA}\ \vdash\
                \mathrm{LT}\ \Longrightarrow\ F_{\rm classical}
                \ \Longrightarrow\ F.
$$

This is a paper deduction combining [Dougherty–Jech][DJ], Dougherty's subsequence argument, and the finite cut in [the project's U4][U]. I found no statement of this particular corollary in those early papers. It uses no reflection theorem of Hu and no project large-cardinal upper proof.

**Long orbit.** In $A_s$ let $v$ be 2-adic valuation with $v(0)=s$. Write $J_x(v(y))=v(x*y)$. The classical critical-level laws give strict increase until saturation at $s$, fixation below $v(x)$, strict rise on ordinary levels at or above it, and

$$
                  J_{x*y}J_x=J_xJ_y.
$$

These laws follow also from the usual finite-table period and projection laws and left distributivity. [Dougherty–Jech, Theorem 4.4(vii)–(viii)][DJ] gives, under LT, a table where $u_0=1,\ u_{i+1}=1*u_i$ stays nonzero through $u_k$. Thus $t_i=v(u_i)$ gives $t_0<\cdots<t_k<s$.

**Choose any four.** Each $J_{u_h}$ fixes $t_i$ for $i<h$ and sends $t_i$ to $t_{i+1}$ for $h\le i<k$, by induction using the displayed identity. Starting with row 1, replace the row $z$ by $1*z$ repeatedly to make its starting point the desired $t_{i_0}$. More generally $z\mapsto u_h*z$ acts pointwise by $J_{u_h}$ on its critical sequence, by distributivity. When the desired prefix ends at $t_i$ with consecutive tail, replace $z$ by $u_{i+1}*z$ exactly $j-i-1$ times to choose $t_j$ next. This fixes the prefix and shifts the tail. Only the terms needed up to the last chosen index are used. We obtain $z$ with initial trajectory $a\mapsto b\mapsto c\mapsto d$ for any four selected levels, including $v(z)=a$.

**Cut the row.** The set $B_s$ is closed, since every $L_x$ is an endomorphism fixing 0. For $w\in B_s$ three applications kill its own level and therefore all higher levels, and leave lower levels fixed. Thus the new three-step comparison agrees exactly with valuation. For any label $v_0$ at level $d$ take $U=L_{v_0}^{s}$. On levels this fixes everything below $d$ and kills the rest. Put $x=U(z)$. Endomorphism transport preserves the first three levels and kills the fourth, so $x\in B_s$ and $x:a\mapsto b\mapsto c$. For $v(y)=i<c$,

$$
 v(x*y)=v(x*U(y))=v(U(z*y))=J_z(i)<d.
$$

The first equality uses equality of levels. The last uses $J_z(c)=d$ and strict increase. In particular no assertion that $U(y)=y$ as labels is needed. Every level survives in $B_s$ by cutting a label of level $i$ at $i+1$. Alternatively take the label $2^s-2^i$ at level $i<s$, whose square is 0.

**Finish.** Use the first $k$ of $k+1$ marks and use the spare one to cover triples ending at the last retained mark. For $k<3$ thin a three-mark solution. All steps are finite inductions and the equivalence used from Dougherty–Jech is already available in primitive recursive arithmetic. This gives an arithmetic implication, without an independent Lean check here.

**Consequence for attribution.** An earlier sufficiently strong embedding hypothesis proving LT already entails the existence of F witnesses by a short argument. The potentially new upper result is the uniform construction *without* that long-orbit premise. The implication $F\Rightarrow F_{\rm classical}$ is a separate question, as is whether the restricted principle recovers LT.

### 3.3 What a fixed degree bought in earlier work

[Dougherty–Jech, §9, p. 33][DJ9] report a result of Laver relating $k$-hugeness to the existence of a finite table in which $u_k$ survives. This is a genuine precedent for connecting a specified degree of hugeness to finite left distributivity. The index of the hypothesis grows with the requested survival length. A proof of every instance with its own hypothesis does not by itself yield a single fixed theory proving all sizes.

The recent [three-huge-boundary construction][Tree] is especially close in **method**. See §§2–5 and Appendix A for well-founded trees carrying level maps and rules on subtrees, restriction, preserving the visible range and inductive size bounds. It uses almost 3-hugeness for the period-32 threshold $q(5)$. The [two-huge proof-budget analysis][budget] and [related formal investigation][q5] address what short proofs or concrete bounds can establish. They target a fixed computation. A true, fixed, positive $\Sigma^0_1$ existence claim always has some PA proof, which need not fit any remotely accessible budget. These results and F can share a substantial proof construction while having very different logical conclusions. I checked the written repository arguments as comparators, without rebuilding those projects or assigning chronological priority to live files.

[Boyang Hu, *Classical Laver tables and the Wholeness Axiom* (preprint)][Hu], Theorem A and §§5–16, supplies the closest lower-bound machinery. The finite trials, columns, graph and sign tests, and passage to Choice are relevant even when the final finite principle has no syntax. The triples in §§10–11 serve the reconstruction. They do not state F's marked covering requirement. Hu's [formalization repository][HuLean] is an additional source for exact axiom conventions. In particular §14.1 compares adjacent orders of rank embeddings and huge measures. Matching an index by name alone can lose a whole step.

## 4. Two finite tests of the distinction

These computations are part of this review. Reproduction code is at the end.

### 4.1 Adding six labels destroys the property

In $A_{17}$ take $S=\langle131053,14\rangle$ and $S'=\langle131053,14,131064\rangle$. Write the ordinary levels using the ambient valuation even when there are gaps. Both satisfy every unmarked table axiom. Use marks $0,1,4,16$.

| Table | Labels | Ordinary levels | Number of four-mark sets satisfying F |
|---|---:|---|---:|
| $S$ | 28 | 0, 1, 4, 5, 16 | 1 |
| $S'$ | 34 | 0, 1, 3, 4, 5, 7, 12, 16 | 0 |

In both tables all four triples have the **same unique** rows, in lexicographic order $131053,65533,65295,14$. For the first row, the only inputs below 4 in $S$ have levels 0 and 1. In $S'$ an extra level 3 occurs and

$$
               131053*131064=0,\qquad v(131064)=3.
$$

The critical input now reaches the top. There is no alternate first row and no alternate four-set in the extension. Consequently the maximum number of F marks in a given algebra can **decrease** under extension, even when both algebras belong to the same bounded class. This separates F from tests that only ask for positive configurations among marked points. It does not separate the two uniform existence statements over PA.

### 4.2 The first five-mark problem in classical tables

For each $x$ in the whole $A_s$, record the three ordinary levels of $x,x*x,x*(x*x)$ if all three are ordinary. The first count below uses no fourth-power restriction and no full-domain test. The second takes only rows in $B_s$. The last also checks the full-domain rule inside the whole $B_s$.

| $s$ | Labels in $B_s$ | Four-sets in $A_s$ with all triples | Four-sets in $B_s$ with all triples | Four-sets in $B_s$ passing F | Five-sets even in first test |
|---:|---:|---:|---:|---:|---:|
| 17 | 122,337 | 30 | 30 | 29 | 0 |
| 23 | 7,829,246 | 69 | 69 | 62 | 0 |

So **no subalgebra of any $A_s$ for $s\le23$ supplies even five marks for P**. Indeed, in any such candidate reflexivity forces it into $B_s$ and its levels have to agree with valuation. Projection from $A_{23}$ to smaller tables lifts every ordinary triple of levels by choosing a preimage of the generating row. Thus the last zero covers every smaller table as well. The full-domain counts alone would not give this inference, as §4.1 shows.

The calculation concerns a restricted search space. The project's direct P construction already achieves five marks at width 17. Failure in one family of classical tables cannot be used as evidence for independence or even as a lower bound on arbitrary F table size.

## 5. Beyond the Laver family

### 5.1 Friedman's finite combinatorics

Harvey Friedman's work decisively rules out a broad firstness claim for finite problems inspired by huge-cardinal embeddings. His strongest close analogues use finite sets of tuples or finite sequences of moves, with copying, partial self-embeddings or shifts constraining the solution. Their proofs and publication status need separate assessment.

| Reference and status | Finite mechanism and comparison |
|---|---|
| [*Finite functions and the necessary use of large cardinals*][Ann], Annals of Mathematics (1998), Proposition B and Theorems 3.14, 4.18, 5.91 | Published precedent for local regularity and few regressive values on a finite grid. The calibration runs through a hierarchy of subtle-type assumptions. This is the appropriate methodological baseline for F's earlier lower bounds. It does not supply an almost-huge calibration. |
| [FOM 406, Set Equation Tower Theory 3][F406] (2010), Proposition 3.3 and Theorem 3.4 | **Closest non-Laver structural analogue I found.** A finite tower of sets of tuples obeys reduction equations. For each $n<m<s$ from a field, a section at $s$ must give a self-embedding below $m$ extending the section at $n$, with a common least critical point. The announcement claims equivalence over SEFA to consistency of HUGE. Here the extension agreement is explicit and the critical point stays fixed. In F the starting point varies, and compatibility comes from multiplication in a single table. |
| [*Order Invariant Relations and Incompleteness*][F14] (2014), §§11–12 | Proposition 11.1 asks for a finite independent sequence closed under three specified companion transformations, with each new input selected using earlier entries. Theorem 11.2 states equivalence to consistency of HUGE over EFA. The author explains a reduction to $\Pi^0_1$. The template discussion explicitly considers each fixed HUGE$[m]$. Failure of a uniform template claim at each fixed $m$ does not give a finite equivalence for a specified $m$. |
| [FOM 761, Large Cardinals and Emulations/41][F761] (2017), §6 | FUGE/2 asks for a finite greedy emulation with an upper shift on a bounded region and a matching section. Theorem 6.1 announces equivalence to consistency of HUGE over EFA and mentions an a priori size bound. The bounded-region clause makes this a useful comparison with F. The image of an F row has to interact with the entire multiplication table, and its endpoint is selected by the marks. |
| [*Computational Confirmation of Consistency*][F18] (2018), Theorem 3.2 | Arbitrarily long finite executions of a nondeterministic construction on dyadic rational tuples. The author states equivalence over EFA to consistency of HUGE and gives a decision-procedure route to $\Pi^0_1$. This is a particularly clear warning about apparent $\forall n\,\exists w$ form. |
| [*Tangible Incompleteness*][F20] (2020), §3.2, Theorem 3.2.2 | A set-containment variant with a shift and a consistency-of-HUGE claim over $\mathrm{WKL}_0$. Useful for tracing the development of the shift idea. Check the domain and base before classifying a version as purely finite. |

The 1998 paper has a different evidential status from the FOM announcements, extended abstracts and reports. I use the latter as evidence of prior **formulations and claimed strengths**. I did not locate complete, independently checked proofs for all those versions. The [project's earlier search][prior] and [Friedman comparison draft][ff] are useful pointers, with their earlier strength estimates superseded by later project work.

**Three traps in citing the announcements.** The most enticing claim for this question is [FOM 386][F386] (2010), Theorems 3 and 7, which mentions **1-consistency** of HUGE for a finite open-thread condition. In the literal displayed rules choose length two, both vectors zero. No even step satisfies $2\le2m\le n-1$, the down-clique set is a singleton, and the first thread entry already ends an open thread since $2^1\le2$. Even imposing the stronger displayed mixed-arity rules leaves this degeneracy. The post itself warns about its preliminary status. I would seek a corrected formulation before using the calibration.

Two other literal readings merit similar caution. In [FOM 653][F653], Proposition 4.2, the empty relation forces the zero vector into the basis, while a finite set containing it and closed under the unrestricted upper shift cannot exist. In [FOM 944][F944], the displayed ALGUSH test with empty relation, initial zero tuple and the proposed $C$ forces a nonempty answer, then fails by taking an arbitrarily high constant tuple in $C$. These objections are to the displayed versions only. In particular they do not address bounded-shift variants or subsequent repairs.

### 5.2 Fixed-level set theory and the almost-huge endpoint

For an elementary $j:V\to M$ into a transitive class with critical point $\kappa$, write $\lambda=j(\kappa)$ and $\nu=j(\lambda)$. The closure conventions used here are $<\lambda$ for almost huge, through $\lambda$ for huge, $<\nu$ for almost 2-huge and through $\nu$ for 2-huge. Formal theories use corresponding set witnesses.

* **Coherence versus the correct target.** [Barbanel, *Almost hugeness and a related notion*][Bar], p. 257, and [Cox–Zeman, Definition 5.3 and Fact 5.4][CZ], give the relevant tower tests. A coherent family of normal fine measures on $P_\kappa\gamma$ below $\lambda$ must also control which ordinals are below the direct-limit image of $\kappa$. Every one of those ordinals has to be accounted for below $\lambda$. This is the substantive check on the proposed almost-huge lower bound. The tower characterization itself has clear priority in set theory.
* **Short sequences can already measure hugeness.** [Bagaria–Lücke, *Huge Reflection*, corrected version][BL], Lemma 8.1, Corollary 8.2 and Proposition 9.3, relate exact structural reflection to almost huge and finite degrees of hugeness. For instance weak parametric 1-exactness for a target yields stationarily many almost huge cardinals below the source with the source as their target. An $n$-huge embedding yields a version of weak parametric 1-exactness for a sequence of length $n$. Here the models and structures are infinite even when the image list is finite.
* [Nai Chung Hou, *Higher Structural Reflection*][Hou], §6.2, especially Proposition 6.2.7, compares the rank-embedding condition $A_2$ with almost huge and huge. The source rank reaches the first critical image. This is relevant for the project's earlier rank-embedding stage. One must check the ambient axioms and whether the relevant ranks and graph survive passage to Choice. $A_2$ is distinct from almost 2-hugeness.
* [Foreman, *Smoke and mirrors*][For] gives substantive calibrations for principles about small cardinals, including decisive ideals and a strengthened Chang-type assertion. These provide precedents for lower and upper bounds near huge or 2-huge. They quantify over infinite sets and ideals. A small cardinal, a finite signature or a finite list of consecutive cardinals does not make the principle a decision problem on finite objects.

I found considerably more literature on **how to recognize an almost huge target in an infinite system** than on finite combinatorics isolating its strength. The former supplies useful checks on a proposed proof of the latter.

## 6. What the strength comparisons actually say

Put $R(T)=\mathrm{RFN}_{\Sigma^0_1}(T)$, uniform arithmetic soundness for existential computation assertions. Write $H_\omega$ for ZFC with an axiom asserting the existence of an $n$-huge cardinal for each positive numeral $n$, in [Hu's convention][Hu]. Distinguish the recursive scheme from one axiom quantifying internally over all $n$. Several Friedman sources use rank embeddings whose domain height is the $k$th critical image. Hu §14.1 relates versions with shifts in the index. Translating a whole scheme and translating one fixed level are distinct tasks.

### 6.1 Project status, separated from the literature

* **Upper proof reviewed on paper.** The [upper audit][U] supports $\mathrm{ZFC}+H(2)\vdash Q$ and $\mathrm{PA}\vdash Q\to F$ for all sizes. A single embedding with critical trajectory $\kappa,\lambda,\nu,\ldots$ and closure through $\nu$ lets the target contain the graph of a whole new tree rule. One appends a further overlapping window to the old list inside that target and reflects existence back. Induction reuses the hypothesis. Restriction, finite generation and a cut then give the finite witness. This is the step that avoids assuming one arbitrarily long surviving orbit in an ordinary table.
* **Sharper upper draft.** A concurrent project note, *Full-domain triples from an almost 2-huge cardinal* (F-almost-2-huge-upper.md, 27 December 2026), §§2–7, proposes first an almost 2-huge bound, then a weaker sufficient rank-embedding condition $B$. It fixes a row's prefix through the information needed below the third mark before choosing extensions for the finitely many realized inputs. Its $B$ asks for inaccessibles $\kappa<\lambda<\alpha<\nu<\beta$ and $u:V_\alpha\to V_\beta$ elementary with critical point $\kappa$, images $\lambda,\nu$ of $\kappa,\lambda$ and $\sup u''\lambda<\alpha$. In $V_\beta$ there must also be rank embeddings on inaccessible source heights cofinal in $\nu$, with these images and one common restriction to $V_\lambda$. The note places $R(\mathrm{ZFC}+B)$ between reflection for huge and for almost 2-huge, and proposes it implies F. This is a sufficient condition. The argument here does not require that refinement.
* **Lower proof under review.** The [original lower audit][L], [bounded-embedding draft](../../results/f/exact-structural-reflection/F-bounded-embedding.md), [almost-huge supplement](../../results/f/exact-structural-reflection/F-almost-huge.md) and [review](../../results/f/exact-structural-reflection/F-almost-huge-review.md) lead to the proposed $\mathrm{PA}+F\vdash R(T_{\rm fin})$. Here $T_r$ is ZFC plus an almost-huge tower with $r$ distinct measurables above its **target**, and $T_{\rm fin}$ has a separate axiom for each numeral $r$. There need be no common tower across the axioms. For each fixed $r$ the last additional measurable in $T_{r+1}$ gives a rank model of $T_r$. The review supports the new steps conditionally on earlier reconstruction and forcing lemmas. In particular it calls for strict endpoints $\omega<\kappa<\lambda$, a single code for the measures, and uniform handling of proof codes when the maximum requested numeral varies.
* **Further unreviewed proposal.** The concurrent note *Keeping the almost huge tower while recovering extendibles above it* (F-almost-huge-with-extendibles.md, 27 December 2026) proposes reflection for ZFC with an almost huge tower and an extendible above the same target. I use none of this further claim below.

The proposed lower proof turns the two transports of §1 into rank maps with enough bounded agreement to lift them and identify one tower in a model of Choice. The exact-target issue in §5.2 is why the second transport matters beyond mere coherence. I used the project arguments to identify the comparisons, without independently verifying their full chains. I have not checked an end-to-end Lean proof. **Neither comparison between F and reflection for one huge cardinal follows from these bounds.**

### 6.2 A useful logical separation from the Friedman comparisons

The following short arguments are deductions of this review. They do not require accepting any particular Friedman announcement.

**Lemma.** Suppose $\mathrm{PA}+F\vdash R(T)$ for a recursively axiomatized theory $T$ supporting PA, with the usual internal interpretation of arithmetic. If $\pi$ is arithmetic $\Pi^0_1$ and $T+\pi$ is consistent, then $T+\pi\nvdash F$.

Indeed, in $T+\pi$, a proof of contradiction from $T+\pi$ would yield a $T$-proof of the $\Sigma^0_1$ sentence $\neg\pi$. Reflection for $T$ together with $\pi$ rules that out. Thus a proof of F would give $T+\pi$ its own consistency, contrary to the second incompleteness theorem.

Apply this first just with $T=\mathrm{ZFC}$, using the much weaker part of the proposed lower bound. A consistent $\mathrm{ZFC}+\mathrm{Con}(H_\omega)$ cannot prove F. In the other direction, if $S=\mathrm{ZFC}+H(2)$ is consistent and proves F, a PA proof of $F\to\mathrm{Con}(H_\omega)$ would give $S$ its own consistency since $S$ is included in $H_\omega$. Hence, subject to these hypotheses,

$$
 \mathrm{PA}\nvdash\mathrm{Con}(H_\omega)\to F,\qquad
 \mathrm{PA}\nvdash F\to\mathrm{Con}(H_\omega).
$$

The same conclusion transfers to a finite principle actually equivalent over PA to that consistency assertion. For versions using different axioms one needs the corresponding formal consistency translation. **Greater large-cardinal height in a consistency claim does not automatically place a finite principle above F.**

In contrast, [Hu, Theorem A][Hu] identifies LT over PA with $R(H_\omega)$ and with the corresponding Wholeness Axiom reflection statements. Section 3 already gives $\mathrm{LT}\to F$. With Hu's theorem and the reviewed upper bound, consistency of $S$ rules out the reverse over PA. This is a conditional strict separation from LT, independent of the almost-huge lower draft.

**Consequence for search bounds.** Subject to the lower implication with $T$ and arithmetic $\Sigma^0_1$ soundness of $T$, no $T$-provably total algorithm can bound the least witness code for every input. Otherwise the true assertion “for every halting computation on $k$ with output $b$, some code at most $b$ passes the test for $k$” is $\Pi^0_1$ using a primitive recursive bounded check. Adding it preserves consistency by soundness, and totality would give F, contradicting the lemma. The same argument works for a bound on the number of labels since the remaining search is finite. This does **not** establish eventual domination of every such function by the least-witness function.

## 7. Scope of the search and next test

I searched for formulations using left distributivity and self-distributivity, critical sequences, permutative systems, Laver-like and multigenerator tables, critical-point inequalities, linked and overlapping sequences, subalgebras and quotient strength. I checked claims about finite combinatorics, invariant maximality, emulations, finite reductions, order-invariant graphs, set equation towers, and consistency or 1-consistency under huge, almost huge, $n$-huge and rank-embedding hypotheses. I compared the project archive, primary papers, preprints, FOM posts, MathOverflow and current formalization repositories. This is a targeted review of accessible sources. It cannot exclude a differently named theorem, unpublished argument, unindexed post or a repair in another version.

**First unresolved comparison.** Can every sufficiently large F configuration be replaced, with a controlled loss of marks, by one in some $B_s$? Section 4 rules out the simplest argument of just enlarging a given subalgebra while retaining the marks. A plausible first test is to look for a finite configuration of rows that is forced by the full-domain rule and fails uniformly in classical tables, or a representation result for the generated rows that controls all newly realized levels. This asks about the finite operation itself. It does not add a representation certificate to F. Independently, the sharp set-theoretic question is whether one huge cardinal suffices uniformly, or F already implies reflection for that theory.

## Appendix. Reproducing the finite checks

Compile the following as C++17 with GCC or Clang, optimization enabled and assertions active. The $s=23$ run uses roughly 1.5 GB of memory. For each row the code stores a single period starting with entry zero, using $x*(y+1)=(x*y)*(x+1)$. It counts complete sets of triples by pruning a partial choice whenever a required triple is missing. For each triple in $B_s$ the minimum image of $c-1$ suffices because every valuation occurs. The smaller generated tables are checked separately on all realized levels, with an exhaustive check of distributivity and the preorder.

~~~cpp
#include <algorithm>
#include <cassert>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U = unsigned;
void check(int n) {
    U N = 1u << n;
    vector<U> start(N), period(N), data;
    data.reserve(42ull*N);
    auto mul = [&](U x, U y) {
        if (!x) return y & (N-1);
        return data[start[x] + (y & (period[x]-1))];
    };
    auto v = [&](U x) { return x ? __builtin_ctz(x) : n; };
    auto f = [&](U x, int i) { return v(mul(x,1u<<i)); };
    bool seen[24][24][24] = {};
    int best[24][24][24] = {}; // 0 absent, otherwise minimum image + 1
    U sizeB = 1;
    for (U x=N-1; x; --x) {
        start[x] = data.size();
        data.push_back(0);
        for (U y=(x+1)%N; y; y=mul(y,x+1)) {
            assert(y>x);
            data.push_back(y);
        }
        period[x] = data.size()-start[x];
        assert(!(period[x] & (period[x]-1)));
        int a=v(x), b=f(x,a), c=f(x,b), d=f(x,c);
        sizeB += (d==n);
        if (c==n) continue;
        seen[a][b][c] = true;
        if (d==n) {
            int &p = best[a][b][c], t=f(x,c-1)+1;
            if (!p || t<p) p=t;
        }
    }
    cout << n << " B size " << sizeB << endl;
    for (int k : {4,5}) {
        int A=0, B=0, F=0;
        vector<int> h;
        auto search = [&](auto &&self, int lo)->void {
            if (int(h.size())==k) {
                ++A;
                bool capped=true, full=true;
                for (int l=2;l<k;++l) for (int j=1;j<l;++j)
                    for (int i=0;i<j;++i) {
                        int p=best[h[i]][h[j]][h[l]];
                        capped &= (p!=0);
                        full &= (l==k-1 || p<=h[l+1]);
                    }
                B+=capped;
                F+=capped && full;
                return;
            }
            for (int c=lo;c<=n-k+int(h.size());++c) {
                bool ok=true;
                for (int a:h) for (int b:h)
                    if (a<b && !seen[a][b][c]) ok=false;
                if (!ok) continue;
                h.push_back(c);
                self(self,c+1);
                h.pop_back();
            }
        };
        search(search,0);
        cout << k << " marks: " << A << " " << B << " " << F << endl;
    }
    if (n!=17) return;
    for (bool extend : {false,true}) {
        set<U> S={0,131053,14};
        if (extend) S.insert(131064);
        size_t old;
        do {
            old=S.size();
            for (U x:S) for (U y:S) S.insert(mul(x,y));
        } while (old!=S.size());
        assert(S.size()==(extend?34:28));
        set<int> levels;
        for (U x:S) {
            if (x) levels.insert(v(x));
            for (U y:S) {
                assert((mul(x,mul(x,mul(x,y)))==0)==(v(x)<=v(y)));
                assert(v(mul(x,y))==f(x,v(y)));
                for (U z:S) assert(mul(x,mul(y,z))==mul(mul(x,y),mul(x,z)));
            }
        }
        auto rows = [&](int a,int b,int c) {
            vector<U> out;
            for (U x:S) if (v(x)==a && f(x,a)==b && f(x,b)==c) out.push_back(x);
            return out;
        };
        assert(rows(0,1,4)==vector<U>{131053});
        assert(rows(0,1,16)==vector<U>{65533});
        assert(rows(0,4,16)==vector<U>{65295});
        assert(rows(1,4,16)==vector<U>{14});
        assert(mul(131053,131064)==0);
        int good=0;
        for (int a:levels) for (int b:levels) if (a<b)
        for (int c:levels) if (b<c) for (int d:levels) if (c<d) {
            if (rows(a,b,d).empty() || rows(a,c,d).empty() || rows(b,c,d).empty()) continue;
            for (U x:rows(a,b,c)) {
                bool pass=true;
                for (int t:levels) if (t<c && f(x,t)>=d) pass=false;
                if (pass) { ++good; break; }
            }
        }
        cout << S.size() << " labels, F four-sets " << good << endl;
        assert(extend ? good==0 : good>0);
    }
}
int main() { check(17); check(23); }
~~~

**Decision — Continue.** The witness has a direct algebraic description. The classical and nonclassical parts of the literature isolate the likely contribution quite sharply. The strongest case for novelty is the uniform bounded-order problem with the whole initial segment tested, and its possible strength at a fixed level of hugeness. Treat priority and the proposed exact strength as open.

[F]: ../../results/f/full-domain-triples/README.md
[guide]: ../../method/criteria.md
[P]: ../../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[U]: ../../results/f/full-domain-triples/reports/F-upper-bound-audit.md
[L]: ../../results/f/full-domain-triples/reports/F-lower-bound-audit.md
[prior]: ../woodin-hugeness/woodin-hugeness-prior-art.md
[ff]: ../../results/f/full-domain-triples/drafts/F-and-Friedman.md



[VN]: https://arxiv.org/pdf/1812.02761#page=19
[Dra]: https://doi.org/10.1016/S0022-4049(96)00071-0
[simple]: https://mathoverflow.net/q/323192
[moLC]: https://mathoverflow.net/q/323968
[moOrd]: https://mathoverflow.net/q/323943
[moSeq]: https://mathoverflow.net/q/324454
[moExt]: https://mathoverflow.net/q/322023
[moFib]: https://mathoverflow.net/q/326024
[Lav]: https://arxiv.org/abs/math/9204204
[Dou]: https://arxiv.org/pdf/math/9205202#page=3
[Dou2]: https://arxiv.org/pdf/math/9503204#page=10
[Qi]: https://arxiv.org/pdf/2501.06733#page=3
[DJ]: https://arxiv.org/pdf/math/9209202#page=14
[DJ9]: https://arxiv.org/pdf/math/9209202#page=33
[Tree]: https://github.com/hzyhhzy/laver-table-results/blob/main/three-huge-boundary/ALMOST.md
[budget]: https://github.com/hzyhhzy/laver-table-results/blob/main/two-huge/README.md
[q5]: https://github.com/apgoucher/q5_bounds
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[HuLean]: https://github.com/Rogerhu12/laver-reflection
[Ann]: https://annals.math.princeton.edu/articles/13028
[F406]: https://www.fomarchive.ugent.be/2010-March/014488.html
[F14]: https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/OrdInvInc090214a-11dg5ov.pdf
[F761]: https://fomarchive.ugent.be/2017-April/020444.html
[F18]: https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/SeqConsGraphs070318-1rwj9yv.pdf
[F20]: https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2020/08/TangibleIncomReport080920.pdf
[F386]: https://fomarchive.ugent.be/2010-January/014282.html
[F653]: https://fomarchive.ugent.be/2016-February/019495.html
[F944]: https://fomarchive.ugent.be/2022-August/023530.html
[Bar]: https://doi.org/10.1305/ndjfl/1093635750
[CZ]: https://www.math.uci.edu/~mzeman/RESEARCH/StatCatch-130727-rev.pdf#page=18
[BL]: https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf
[Hou]: https://diposit.ub.edu/dspace/bitstream/2445/215069/1/TFM_Hou_Nai_Chung.pdf#page=64
[For]: https://www.sciencedirect.com/science/article/pii/S0001870809001406

