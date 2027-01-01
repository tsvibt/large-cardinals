> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-exact-structural-reflection, commit 2b086f618514, path jobs/2026-12-27-f-exact-structural-reflection/F-super-A2.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 5 links remapped. Not peer reviewed.

# A lower bound on F via super $A_2$ cardinals

27 December 2026 · Theoretical proof draft · No change to the finite principle

**Proposed result.** Write $R(T)$ for uniform arithmetic $\Sigma^0_1$ reflection. Let $T_{\rm s}$ be ZFC with one axiom for each positive numeral $n$ asserting a proper class of $C^{(n)}$-super $A_2$ cardinals. I obtain

$$
                       \mathrm{PA}+F\ \vdash\ R(T_{\rm s}).
$$

Here a target $r$ for $p$ is witnessed by an elementary map
$k:V_r\to V_s$ with critical point $p$ and $k(p)=r$. For the super version require arbitrarily large such $r$, and for $C^{(n)}$ require $V_r\prec_{\Sigma_n}V$. These are the rank-embedding conventions used in [Hou §6.2][Hou]. A witness with larger source height can be restricted. In particular the superscript concerns the **first image**. Almost 2-huge concerns closure up to a second image and is a different principle.

There is a stronger single set assertion $L$, given in §7, with

$$
  \mathrm{PA}+F\ \vdash\ R(\mathrm{ZFC}+L),\qquad
  \mathrm{ZFC}+L\ \vdash\ R(T_{\rm s}).
$$

**Strongest version.** Sections 8–10 strengthen $L$ to $L^\dagger$ by requiring copies of the embedding inside its own target, agreeing with any desired bounded restriction and satisfying iterated versions of that same approximation property. The key comparisons are
$$
 \begin{gathered}
 \mathrm{PA}+F\vdash R(T_\dagger),\qquad
 \mathrm{ZFC}+\text{huge}\vdash R(T_\dagger),\\
 T_\dagger=\mathrm{ZFC}+L^\dagger,\qquad
 T_\dagger\vdash R(T_{\rm s})\land R(T_{\rm ext}^+).
 \end{gathered}
$$
Here $T_{\rm ext}^+$ is the previous lower theory. In particular the **lower bound** has moved up strictly and still lies strictly below the huge benchmark in reflection, under the respective consistency assumptions. The position of **F itself** relative to that benchmark is open. Section 9.2 states a consequence for all pairs of points in a measure-one set, with an arbitrary predicate. Section 10.3 gives an alternative proof with fewer imports.

The first two steps can be checked separately.

* The comparison from the finite construction applies to a whole class of stage parameters. It promotes the required dependent choice through **all** successors below the singular height $\theta$. We can use the inverse limit there and lift an entire $A_2$ embedding while recovering Choice.
* Apply that comparison again, this time to pairs for which the target rank lacks an internal copy of the embedding. This supplies copies with the right iteration. Varying the first image gives a dense set above every bound. The calculation is in one generic extension.

**Status and dependencies.** This is a paper argument using the finite interpretation and PA uniformity of [D][D], the bounded forcing tests of [H][H] and [its review][RH], the continuation lemma of [X §§2–3][X], and the iteration of [Hu §§15–16][Hu]. The correctness refinements use [D §9][D] and [its review][RD]. The checks below concern the new reasoning and do not constitute a fresh verification of all those inputs or a Lean proof. No consistency or reversal is assumed in the forward arrows.

## 1. Finite statement and inputs

For each $m$ ask for a finite nonempty table with
$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z).
$$
Require $x\le y$ iff $L_x^3(y)=e$, where $L_x(y)=x*y$, to be a total preorder. Use $\delta$ for quotient level and $x(i)$ for the induced action of $L_x$ on levels. Mark $m$ distinct levels below $\delta(e)$. Each marked $a<b<c$ must admit a row with
$\delta(x)=a,\ x(a)=b,\ x(b)=c$.
For each marked $a<b<c<d$ some such row must also satisfy $x(i)<d$ for **all** levels $i<c$. This is F.

In the size-32 classical Laver table on residues delete 1 and mark valuation levels $0,1,2,4$. The lexicographic triple witnesses are $17,13,3,2$, with 17 handling the interval as well [S §1][S]. The [triple-only version][P] admits a direct elementary construction. The interval gives two successive transports on the old configuration because $x^2(i)<d$ whenever $i<b$. All the additional uses of elementarity below are in the proof.

Use two recorded pairs and an envelope as in [X §1][X]. In the resulting ZF structure $N$ we have
$$
 A=V_\kappa\prec B=V_\lambda\prec C=V_\theta,\quad
 j:B\longrightarrow C\text{ elementary},\quad
 {\rm crit}(j)=\kappa,\quad j(\kappa)=\lambda,\quad
 \theta=\sup j\,''\lambda.                                      \tag{1}
$$
The cardinals $\kappa<\lambda$ are strongly inaccessible in the ZF rank sense. In particular every function from a lower rank to the cardinal has bounded range. There is another such configuration with $\theta<\kappa'$. For now all ranks are ground ranks. The surrounding Zermelo interpretation $W$ has the same subsets of every member of $N$. Retain both ambient comparisons for fixed formulas and parameters $a\in A$, allowing finite tuples,
$$
\begin{split}
 W\models \psi(\kappa,a)&\ \longleftrightarrow\ W\models\psi(\lambda,a),\\
 W\models \chi(x,a)&\ \longleftrightarrow\ W\models\chi(j(x),a)
                                       \qquad (x\in B).       \tag{2}
\end{split}
$$
The first is [L §7A][L] as used in H and X. The second is [D (4), §§3–6][D] on paired inputs, omitting the cell argument and keeping old parameters. For sets, use their well-founded extensional codes and the ordinary fixed interpretation of the displayed formula on the codes. In (2) we never compare formulas with $j,N,\theta$ or the primed pair named on both sides. Only finitely many fixed formulas in $W$ will be needed.

## 2. A minimum attained on an old parameter

Let $Y$ be a class defined by a fixed formula with parameters in $A$, evaluated separately in $A,B,C$. Write $D(y,t)$ for any fixed ambient test in $W$ with old parameters, where $t$ ranges over ordinals of $W$.

**Lemma.** If some $y\in Y^C$ passes the test at any ordinal, there is $y_0\in Y^A$ whose first passing ordinal is least among those for all of $Y^C$. That least ordinal cannot equal $\theta$.

**Proof.** For $\kappa<\xi<\lambda$ form in $B$
$$
                  S_\xi=Y^B\cap V_\xi .
$$
By elementarity $j(S_\xi)=Y^C\cap V_{j(\xi)}$, and these sets cover $Y^C$. Given a witness, choose one such set containing it. Apply the second comparison to the assertion that a member of the supplied set passes at some ordinal. This gives a witness on $S_\xi$. Now use the first comparison with the definition of $Y$ relativized to $V_u$, for $u=\lambda,\kappa$, to get a witness on $Y^A$.

Minimize the ordinal there and fix an attainer $y_0$. Separation below a supplied witness suffices. The following formula of $u,y_0$ holds at $u=\kappa$,
$$
 \forall y\in Y^{V_u}\ \forall t\
 \bigl(D(y,t)\ \longrightarrow\ (\exists v\le t)\,D(y_0,v)\bigr).
$$
Transfer to $u=\lambda$. Restrict the quantifier on $y$ to $S_\xi$ and use the second comparison with $y_0$ fixed. This proves the same dominance over $j(S_\xi)$ for each $\xi$, as desired. The cutoff is gone from the formula used in this last transfer.

Finally ${\rm cf}^W(\theta)=\lambda$ by (1), regularity and agreement on maps between these ordinals. If the minimum were $\theta$, “the least ordinal passing for $y_0$ has cofinality $u$” would hold at $\lambda$ and fail at $\kappa$, contrary to (2). This proves the lemma.

**Consequence.** If there is no passing pair before $\theta$, there is none at $\theta$. We can also specify an initial interval $I$ of the ordinals of $W$, containing $\theta$, on which no member passes. Use everything before the first success of $y_0$, or all ordinals if there is no success anywhere. Thus $I$ is defined using only a flag and possibly one member of $A$. We need no set collecting the class of successes and no uniform truth predicate in $W$.

## 3. All successor stages work in a common larger rank

Let $\Phi$ be [X §2][X]. For every forcing $P$, ground ordinal $d$ and bound $b$, if $P$ forces regular infinite $d$ and ${\rm DC}_{<d}$, there are $b<\zeta<\eta$ and a name for a $<d$-closed tail adding no ordinal sequences of length below $d$, such that the two steps force $V_\eta$ to satisfy ZFC with $\zeta$ extendible. Use $\Phi^+$ from X §6 to include $V_\zeta\prec V_\eta$, inaccessibility of $\zeta$ and its $C^{(n)}$-extendibility for all positive $n$ in the latter structure. These tests are on set structures. Either version works for the lifting proof.

Let $g(t)$ be the least rank-strongly-inaccessible $\Delta>t+\omega$ with $V_\Delta\models\Phi^+$, requiring the hierarchy to exist. By X (5),
$$
  t<\theta\Rightarrow g(t)<\theta,\qquad
  \theta<\Delta_*=g(\theta)\le\kappa'.
$$
The primed pair is used here. The tests agree between $W$ and $N$ in this range by the bounded rank of the hierarchy and candidate cofinal functions. Put $X=V_{\Delta_*}$ in $N$.

Run the parameter-free recursion of [D §8.1][D] inside $C$, starting with trivial forcing. At each successor $\xi$, the pair $y=(Q_\xi,d_\xi)$ consists of a poset and a ground ordinal. Use the fixed test
$$
 D_1((Q,d),t)\ \equiv\
 g(t)\text{ exists and some condition in }Q\text{ forces failure of }
 {\rm DC}_\mu(\check V_{g(t)})\text{ for some }\mu<d .
$$
Use the bounded test from H §2 or RH §2. Histories and solutions are subsets of a product, and the rule admits a further bounded coding by Boolean values. New histories and new rules are included. For **any** $Q,d\in C$ of the indicated types and $t<\theta$ the test agrees in $C,N,W$. The needed sets and Boolean computations belong to the full ZF rank $C$, with all subsets the same. At $t=\theta$ agreement is needed only for $N,W$.

Take $Y$ in §2 to be the successor pairs of this recursion. For $y\in Y^C$ and $t<\theta$ the test is false by the full dependent choice assertion forced in $C$. The lemma gives
$$
 \forall\,\xi<\theta\text{ successor},\qquad
 N\models Q_\xi\Vdash {\rm DC}_{<d_\xi}(\check X).              \tag{3}
$$
Keep the interval $I$ for $D_1$ from §2. In X (6) only indices below $\lambda$ were covered. The use of $S_\xi$ removes that restriction.

For each of these forcings $Q$ and generic $H$ over $N$, the bounded name hierarchy gives $X[H]=V_{\Delta_*}^{N[H]}$. Every nonempty set in $X[H]$ is a surjective image of the old set $X$ externally, by evaluating member names and sending unused inputs to one default member. Pull a rule back along this surjection. Proper histories and the projected solution have rank below $\Delta_*$. Thus (3) gives **full** ${\rm DC}_{<d_\xi}$ in the rank extension. This transfer to forcing over $X$ works below every condition, as in X §4.

### 3.1. Agreement of the least choices

Let $V_s$ be a full ZF rank inside a ZF universe $M$, carrying the recursion through all its ordinals. Suppose all its chosen successor forcings force the corresponding full dependent choice in $M$. Then $M$ computes the same recursion below $s$. This applies to $(C,X)$ and to smaller ranks in $C$.

For $P\in V_s$, we have $V_s[H]=V_s^{M[H]}$ for an $M$-generic $H$. For each lower ordinal the bounded names for that rank are computed inside $V_s$, with the same power sets. Conversely each name in $V_s$ has bounded name rank there. This does not use regularity of $s$.

Induct on the common stages, using the concrete conventions of Hu §16.1, including fixed bounded-name levels and canonical ordinal names.

* At a successor, ground rank tests and the strong inaccessibility of a candidate below $s$ agree. So do the collapse conditions, order, bounds on the preceding $d$, and regularity tests in the extensions. All these tests use ranks below $s$. For the selected candidate full dependent choice holds by hypothesis. If an earlier candidate was rejected because a condition forced a failure of dependent choice, then in an extension through that condition there is a counterexample rule in the smaller rank. All possible histories and solutions on that set still have rank below $s$, so it is a counterexample in the larger extension as well. A witness to failure can be taken locally below a strengthening. Thus the least successful candidate agrees.
* At a limit below $s$, the support rule and the conditions are computed from the common set of earlier data. Direct versus inverse depends on a bounded strong-inaccessibility test. In the inverse case the successor cardinal used for $d$ agrees, since the smaller extension already has an ordinal below $s$ for it and every comparison map up to that ordinal belongs to the smaller extension. The individual membership decisions in the canonical ordinal name therefore agree. The closure and limit arguments of Hu §§16.1–16.2 establish the invariant in $M$ by induction. No global supply of successors in $M$ past this length is required.

Thus $X$ can form the iteration through $\theta$. The stage heights $\gamma_\xi$ are strictly increasing and below $\theta$ for $\xi<\theta$, so $\gamma_\theta=\theta$. In $X$ the sequence from (1) witnesses singularity. Take the **inverse limit** $Q_\theta$.

The tail arguments of Hu §§16.1–16.2 now apply, including to tails ending at $\theta$. Each earlier successor's regular cardinal and dependent choice survive. Hence $\theta$ remains a singular cardinal with ${\rm DC}_{<\theta}$. The least length of failure of dependent choice would be regular. It follows that ${\rm DC}_{<\theta^+}$ holds, and $\theta^+$ is regular by the same successor argument as in Hu §16.2. This successor is computed in the extension.

## 4. One master condition through the singular height

Work in $X$. By (1) and agreement of the recursion,
$j(Q_\xi)=Q_{j(\xi)}$ for $\xi<\lambda$, with the restriction maps. Both $\kappa,\lambda$ are direct limits and $Q_\lambda\subseteq V_\lambda$. In the extension by $Q_\lambda$ with generic $G_\lambda$ consider the tails from $\lambda$ of
$$
                          j(q),\qquad q\in G_\lambda .
$$
Each image is a bounded-stage condition, padded to $\theta$. Its prefix at $\lambda$ is $j(q\upharpoonright\kappa)=q\upharpoonright\kappa\in G_\lambda$. Common strengthenings in the source filter witness directedness in the quotient order.

Apply [Hu Lemma 16.1 and §16.4][Hu] with the top prefix. Check both bounds.

1. For every direct limit $\lambda<\rho<\theta$, the function on $Q_\lambda\subseteq V_\lambda$ assigning to each image its individual support bound below $\rho$ has bounded range by ground strong inaccessibility of $\rho$. There is no bounded-support requirement at the top inverse limit.
2. At $\lambda\le\tau<\theta$ take $\xi<\lambda$ with $\tau<j(\xi)$. The name there is determined by $q\upharpoonright\xi$. The old $Q_\xi\in V_\lambda$ has size below $\lambda$ after $Q_\lambda$, by a later collapse below $\lambda$. The injection persists and $d_\tau\ge\lambda$. This bounds the number of possible values at that coordinate even in the longer prefix extension.

The lemma gives one ground tail $m$, with empty prefix, such that
$$
                  m\Vdash j\,''G_\lambda\subseteq G_\theta.       \tag{4}
$$
Any prefix condition can be spliced before it. The entire family need not be small. Neither an expression $j(Q_\lambda)$ nor membership in a filter inferred from all bounded projections occurs in the proof.

### 4.1. The whole lift

Work below $m$. Write $M_a=V_a^{X[G_\theta]}$. Both direct limits $\kappa,\lambda$ remain regular and their ranks stabilize as in Hu Lemma 16.2, with all individual lower ranks well-orderable of size below the corresponding height. In particular $M_\lambda\models{\rm ZFC}$.

For each $a<\lambda$ take a successor $\kappa<\xi<\lambda$ at which $V_{a+\omega}$ has stabilized with size less than $d_\xi$. We can take arbitrarily late such witnesses. Lift on names at this stage,
$$
            j_\xi:B[G_\xi]\longrightarrow C[G_{j(\xi)}].
$$
This is valid by (4) and restriction. Both sides are the full ranks of their respective heights in the indicated prefix extensions by the bounded-name argument. The source sees the injection witnessing smallness since its graph has rank below $\lambda$. The target sees the transferred bound for $V_{j(a)+\omega}$ by $d_{j(\xi)}<\theta$. The tail to $\theta$ adds no shorter sequences of old elements. Induction on rank, coding subsets by short sequences, shows that this target rank also stabilizes. In particular **every** $M_b$ with $b<\theta$ has size below $\theta$, by cofinality of the images. Regularity at the target height would be an invalid shortcut here.

For $\xi<\xi'<\lambda$ the two lifts agree on values of names from the earlier prefix. The canonical translation of an earlier name along the complete inclusion maps under $j$ to the translation along the image inclusion. Evaluation in the two projected generics agrees. Thus the restricted elementary maps
$$
                  M_a\longrightarrow M_{j(a)}
$$
fit together. Their union $J$ is a set in $X[G_\theta]$. One can take the relation of all relevant pairs of evaluations, using the sets of stage names in $B$ and the original graph $j$. No simultaneous choices of stabilization stages are needed.

For completeness, to pass to elementarity of the union, take a finite list of formulas closed under subformulas. Cofinally many $a<\lambda$ reflect the list in $M_\lambda$. This works uniformly on codes by bounding least witness ranks on each lower rank, then iterating the bounds through $\omega$, using regularity and the sizes just established. Agreement on the list between two such ranks transfers via a still larger restricted map to their two image ranks, using set satisfaction. The latter ranks exhaust $M_\theta$ and agree with their union on the list by induction on subformulas. This is the argument of D §6. We obtain
$$
 M_\kappa\prec M_\lambda\prec M_\theta,\qquad
 J:M_\lambda\longrightarrow M_\theta,\quad
 {\rm crit}(J)=\kappa,\quad J(\kappa)=\lambda,\quad
 \sup J\,''\lambda=\theta .                                     \tag{5}
$$
Indeed the first inclusion follows by restriction at $\kappa$, since $J$ fixes $M_\kappa$ pointwise by rank induction. The second follows by transferring the first inclusion formula by formula. The ordinal action is that of $j$.

### 4.2. Passing to a model with Choice above the graph

In $X$ strengthen $m$ to decide the value $d=(\theta^+)^{X[G_\theta]}$. Use $P=Q_\theta$ below that condition and this ground $d$ in $\Phi^+$, with $b>\max(d,\theta+\omega)$. The hypothesis holds by §3.1. The continuation adds no ordinal sequences of length below $d$. Every $M_a$ for $a<\theta$ has an injection into an ordinal below $\theta$, so the same rank induction as above preserves $M_\theta$, including the source and both lower ranks. Regularity of the two lower heights persists. The graph $J$ and its tests have rank below $\theta+\omega$. Thus the final ZFC rank $V_\eta$ contains (5) and regards $\zeta>\theta+\omega$ as extendible. This already gives an $A_2$ bound with Choice, independently of the second use of the lemma.

## 5. Obtaining compatible embeddings inside the target

Use $E(p,r,s,k)$ for (1) written with $p,r,s,k$ in the roles of $\kappa,\lambda,\theta,j$. Include rank-inaccessibility of $p,r$, cofinality of the images, both elementary inclusions, the ZF rank tests and existence of the parameter-free iteration at every ordinal of $V_s$. These are set tests on the supplied structures. The last requirement follows in (1) by D §8.1.

In any of the ground ZF ranks under consideration define $\mathcal R(p,r)$ to mean
$$
 \exists s,k\ \bigl[E(p,r,s,k)\ \land\
   \text{the iteration in }V_s\text{ agrees below }s
   \text{ with the ambient iteration}\bigr].
$$
Agreement includes the actual stage data, names and restriction maps. This is one fixed first-order formula. It contains no reference to the interval $I$.

**Claim.** $C\models\mathcal R(\kappa,\lambda)$.

Apply §2 again. Let $Y$ consist of ordinal pairs $(p,r)$ for which $\mathcal R(p,r)$ fails in the structure evaluating $Y$. For the ambient test $D_2((p,r),s)$ require some $k$ with $E(p,r,s,k)$, and require
$$
 \text{for every successor pair }y\text{ computed in }V_s
             \text{ and all }t\in I,\qquad \neg D_1(y,t).
$$
This is an allowed formula of $W$ since the definition of $I$ has only old parameters. At $s=\theta$ it holds for $(\kappa,\lambda)$ by the original graph and the choice of $I$.

Suppose it holds at some $s<\theta$ for a pair from $C$. The graph and its bounded tests lie in $C$ since both endpoint ranks are below $\theta$. For each chosen successor pair $(Q,d)$ in $V_s$, nonfailure holds at every $t<\theta$. Within $C$ this gives forced dependent choice of all lengths below $d$ on the ground sets $V_{g(t)}$, cofinal in the ranks of $C$. This use of $D_1$ is valid **before** we know that $Q$ is a stage chosen in $C$. The bounded test was absolute for any such poset.

Consequently $Q$ forces full ${\rm DC}_{<d}$ over $C$. A name for any nonempty set is bounded in rank, and some $V_{g(t)}$ contains all its member names. Pull back a rule as in §3. This reasoning works in $C$ for all names using the forcing theorem. By §3.1, $C$ computes exactly the stages used in $V_s$. This proves $\mathcal R(p,r)$ in $C$, excluding the pair from $Y^C$.

There are thus no successes on $Y^C$ before $\theta$. By §2 there are none at $\theta$ either. Since $D_2((\kappa,\lambda),\theta)$ holds, the claim follows.

The same proof works with an additional lower bound on $s$ and a prescribed partial graph to extend, included in the varying tuple in $Y$ and the test. Taking $j\upharpoonright V_\xi$ for $\xi<\lambda$ is allowed since this graph belongs to $C$. Thus such copies in $C$ exist arbitrarily high and can match any one prescribed bounded restriction. We use only the unqualified claim. Separate masters for copies with the same first image need not be compatible.

## 6. Unbounded targets in one extension

Here is the short density argument suggested in the adversarial review. Fix $b<\lambda$. We have
$$
 C\models\exists r>b\ \mathcal R(\kappa,r)
$$
using $r=\lambda$ by §5. Reflect into $B$ by $B\prec C$, with $\kappa,b$ as parameters. Thus in $B$ there are suitable $r$ arbitrarily high below $\lambda$.

For the correctness strengthening fix a positive $n$ and include in that existential statement the following additional requirement on $r$. The rank $V_r$ agrees with the evaluating universe on the forcing translations of the universal $\Sigma_n$ formula, its negation, and the fixed stage and name definitions of [D §9.1][D], with all parameters in $V_r$. Include agreement of the earlier stages as well. These are first-order conditions for the chosen list. The actual $r=\lambda$ satisfies them in $C$ by $B\prec C$. The same reflection therefore gives such $r$ in $B$. Agreement just on the original $\Sigma_n$ formulas would not justify this step.

Given any $q\in Q_\lambda$, increase $b$ to bound its support and rank first. Choose one such reflected $r>b$ and witnesses $s,k$ in $B$. We have
$$
        \kappa<r<s<\lambda,\qquad {\rm cf}(s)=r .
$$
Since the recursion in $V_s$ agrees with the one in $B$, and the recursions in $B,C,X$ agree below $\lambda$, the proof of §4 applies to the actual prefixes through $s$ in $X$. More explicitly, $V_r\prec V_s$ gives the common earlier recursion and the map $k$ gives its image rule. The two lower limits are direct, and the one at $s$ is inverse. The full dependent choice invariant at the stages in $X$ was proved in §3. Append the master starting at $r$ to $q$ and pad it to $\lambda$. This extends $q$ and forces a lifted map $V_r\to V_s$ with critical point $\kappa$ and image $r$. Both ranks persist through $\lambda$, since each lower rank below $s$ was made small and the tail from $s$ adds no sequences shorter than $d_s$. Its graph lies in the rank of height $\lambda$.

By D §9.1 the translated agreement gives $M_r\prec_{\Sigma_n}M_\lambda$. To recall why, every parameter in the smaller stable rank is locally represented by a bounded-stage name. Every prefix condition deciding the formula on these names transfers its decision, of either sign, by agreement on the corresponding translation. The projected generic meets the deciding dense set. The translation computes the actual forcing relation for the stable rank by induction on formulas, since both limits are direct and every rank member has such a name locally. This uses no class-forcing truth predicate.

We have proved density for each bound and each $n$ in the **same** forcing $Q_\lambda$. In particular it holds in the projection of the generic below (4) and below the further decision in §4.2. There is no need to choose a common master for different specified $r$'s. This gives, uniformly in the final model,
$$
 \forall n\in\omega\setminus\{0\}\quad
       M_\lambda\models\text{“}\kappa\text{ is }C^{(n)}
                                  \text{-super }A_2\text{”.}    \tag{6}
$$
Uniformity is a statement about satisfaction of sets in the surrounding ZF argument. For each internal $n$, construct the formula code for partial truth, both translations and the agreement formula by recursion on syntax. Use $B\prec C$ on this code, and the set-satisfaction induction of D §9 and RD §5 for the forcing translations. The two uses of the ambient lemma involved only fixed formulas. They do not require (2) on a sequence of growing complexity.

For each $n$, use $\kappa$ in $M_\lambda$ above any bound in $M_\kappa$. By $M_\kappa\prec M_\lambda$ the proper-class assertion holds in $M_\kappa$, hence in $M_\lambda$ and $M_\theta$ as well. This verifies the entire scheme on one and the same set structure.

## 7. A single stronger set assertion

In the final model drop the $M$ notation and write $V_a$ for its own ranks. Use the following single first-order sentence $L$ over ZFC.

1. There are inaccessible $\kappa<\lambda$, a height $\theta>\lambda$, and a cofinal elementary $J:V_\lambda\to V_\theta$ with critical point $\kappa$, $J(\kappa)=\lambda$ and $V_\kappa\prec V_\lambda\prec V_\theta$.
2. In the set structure $V_\lambda$, $\kappa$ is $C^{(n)}$-super $A_2$ for every positive integer $n$, by set satisfaction for the recursive family of formulas.
3. There is an inaccessible $\zeta>\theta+\omega$ which is extendible, and $V_\zeta\models T_{\rm ext}^+$, where the latter theory is as in X §6.

Explicitly, $T_{\rm ext}^+$ consists of ZFC, the proper-class scheme for $C^{(n)}$-extendibles, and the existence of an almost huge tower with an extendible above its target and an inaccessible rank above its target satisfying ZFC and that entire scheme. The two cardinals above the target may coincide.

For clause 3, $\Phi^+$ gives $V_\zeta\prec V_\eta$ and the uniform correctness assertion on $\zeta$ there. Thus both ranks satisfy the proper-class $C^{(n)}$-extendible scheme, by reflecting existence above each bound from the larger rank using $\zeta$, then transferring the universal assertion back. The larger rank has an almost huge tower at $\kappa$ with target $\lambda$. Indeed for each $\kappa\le\gamma<\lambda$ use the seed $J\,''\gamma$ in
$$
    U_\gamma=\{Y\subseteq P_\kappa\gamma:J\,''\gamma\in J(Y)\}.
$$
Every source test is below $\lambda$, including the individual subsets being measured. Fineness, normality, completeness and projection follow by evaluation. For $f:P_\kappa\gamma\to\kappa$, take $\delta=J(f)(J\,''\gamma)<\lambda$ and $\max(\delta,\gamma)<\rho<\lambda$. The identity
${\rm otp}(J\,''\rho\cap J(\delta))=\delta$ gives the exact target criterion H (9). The tower as a sequence is available from the graph. This is the ZFC tower test of H §6, also compare [Hou Proposition 6.2.7][Hou].


The larger rank therefore verifies $T_{\rm ext}^+$, using $\zeta$ for the extendible above the target and for the inaccessible rank satisfying the proper-class scheme. By elementarity $V_\zeta$ verifies each axiom too, including the existential rank axiom. This proves clause 3 without requiring the full universe to have a truth predicate for its own formulas. Clauses 1–2 were (5)–(6).

Let $T_L={\rm ZFC}+L$. Then $T_L$ proves $R(T_{\rm s})$ by $V_\kappa$ or $V_\lambda$, and $R(T_{\rm ext}^+)$ by $V_\zeta$. The improvement over the previous lower theory does not depend on a general comparison of $T_{\rm s}$ with $T_{\rm ext}^+$.

For the implication from F, the finite interpretation uses a fixed number of pairs and the same envelope as X. The new conclusions needed on entering $N$ are (3) and $C\models\mathcal R(\kappa,\lambda)$. They are fixed first-order assertions there. The old-parameter interval used to prove the second one is dispensed with before forcing. The rest consists of set forcing and set satisfaction in ZF. The final rank verifies ZFC by the uniform argument of the continuation lemma and verifies $L$ as above. By proof-line induction for internal proof codes, a proof of a halting assertion in $T_L$ gives that assertion in the forced rank. Set forcing preserves arithmetic and the interpretation uses the same bottom naturals. Apply [D §10.2][D] and [A, final L3][A] to obtain the advertised PA implication.

The ordinary proof translations give the descending implications of reflection statements over PA. If $T_L$ is consistent, neither $R(T_{\rm ext}^+)$ nor $R(T_{\rm s})$ implies $R(T_L)$ over PA, since $T_L$ itself proves each of the former and cannot prove its own consistency. This compares the bounds and leaves reversal to F open.

## 8. Approximating the lifted map inside its own target

There is a further strengthening. The new ingredient here is a weak homogeneity argument suggested by the referee. Sections 1–7 are independent of this section.

Let $L^*$ be $L$ with the following additional demand on the **same** $J$. For any $a<\lambda,\ b<\theta$, there are $b<s<\theta$ and an elementary map
$$
 K:V_\lambda\longrightarrow V_s,\qquad
 {\rm crit}(K)=\kappa,\quad K(\kappa)=\lambda,\quad
 \sup K\,''\lambda=s,\qquad K\upharpoonright V_a=J\upharpoonright V_a.    \tag{7}
$$
Require the two elementary inclusions for this configuration too. The graph of $K$ belongs to $V_\theta$. The assertion permits different maps for different requests. One graph in $V_\theta$ cannot agree with $J$ everywhere.

### 8.1. Homogeneity with a prescribed prefix

For the concrete iteration $Q_\eta$ above, take a cut $\beta\le\eta$. For two conditions $u,v$ with compatible prefixes at $\beta$, there is an automorphism modulo mutual extension fixing the prefix forcing and making the image of $u$ compatible with $v$. This holds also at an inverse limit. Here are details since the background is ZF.

First strengthen both prefixes to a common one. Construct maps in both directions recursively, commuting with restriction, starting with the identity up to $\beta$. Work with concrete representatives for the maps and their names. Inductively they induce inverse order isomorphisms on conditions modulo mutual extension. Thus they transport names and forcing by the recursive translation of the conditions in name pairs. In particular the extensions by corresponding generics are the same sets. Equivalently pass to the quotient posets for this assertion and translate concrete names to quotient names. Translation followed by inverse translation preserves name values by induction on names.

At coordinate $\tau\ge\beta$, after translating the prefix, the ordinal $d_\tau$ is invariant. It is a ground ordinal or the extension's uniquely defined successor cardinal of the ground $\gamma_\tau$. The column forcing in either presentation of that extension is therefore identical. Take the translated name for $u(\tau)$ and the original name for $v(\tau)$. In the prefix extension, at each common input transpose their two output values in the allowed column range. Use identity elsewhere. This defines an involution $T_\tau$ of that collapse, preserving domain and the empty condition. It makes the two indicated conditions compatible upon acting on the first. The rule depends definably on the two names, with no well-ordering of the values.


For any condition translate the coordinate name by the prefix isomorphism and then act by $T_\tau$. In the inverse direction act by $T_\tau$ before pulling back. At both steps use canonical bounded names for the resulting graphs. Given a forced description of a set in a bounded rank, include every bounded member name paired with each condition forcing its membership, using the fixed lower name level for that rank. This is total and represents the description by the bounded-name and truth lemmas. The graph bounds are the same ones as in Hu §16.1. Empty coordinates stay absent. Thus the transformation preserves the order test at each successor, and either composite is the identity modulo mutual extension. At limits take these coordinate lists with unchanged support. All support tests are preserved and restrictions commute by construction. This is a definable recursion on sets.

The transformed $u$ and $v$ have a common extension by their globally forced coordinate unions, using bounded names and the union of two legal supports. The maps fix the prefix inclusion, hence all names from that prefix up to forced equality. It follows that if an extension of a prefix $w$ **with prefix exactly $w$** forces a sentence on prefix names and ground parameters, then $w$ alone forces that sentence. Otherwise some opposing condition with prefix below $w$ would contradict the compatibility assertion. This applies to the unrestricted iteration, before restricting to a particular master cone.

### 8.2. Keeping the map on an entire new rank

Work in $X[G_\theta]$ below (4). Given $a<\lambda,\ b<\theta$, choose the late successor $\xi$ of §4.1 for $a+\omega$, and put $\beta=j(\xi)>\lambda$. Take $\delta<\lambda$ sufficiently high that $V_\delta$ contains $\xi,a+\omega,Q_\xi$, the required restriction data and **the bounded name hierarchy representing the whole rank $V_{a+\omega}$ over $Q_\xi$**. Such a hierarchy exists in $B$ by its ZF axioms. The rank of the poset alone would be an insufficient bound.

By the final observation of §5 choose a ground compatible
$$
                k:V_\lambda\to V_s,\quad
  \max(b,\beta)<s<\theta,\qquad k\upharpoonright V_\delta
                                       =j\upharpoonright V_\delta.
$$
The actual prefix $G_\beta$ already satisfies $k\,''G_\xi\subseteq G_\beta$ by (4). It also sees the smallness bound in the source prefix and the transferred target bound of §4.1. Choose $w\in G_\beta$ forcing these facts. The restriction of the lift on $V_a$ has a $Q_\beta$-name $z$ by pairing the bounded names just specified with their image names. In the actual generic $z$ evaluates to $J\upharpoonright M_a$.


Over $w$ apply Hu Lemma 16.1 to the tails of $k(q)$ from $\beta$ through $s$, for $q\in G_\lambda$. Indeed $G_\lambda$ is already given at this cut, and
$$
        k(q)\upharpoonright\beta=k(q\upharpoonright\xi)\in G_\beta .
$$
The directedness and the two bounds of §4 work with this later starting point, using $\sup k\,''\lambda=s$. Splice the resulting ground tail onto $w$ and pad to $\theta$. This condition with prefix exactly $w$ forces a cofinal lift $K$ through $s$ agreeing with $z$ on $V_a$, by §4.1 and the choice of $\delta$. The tail beyond $s$ preserves the ranks used, by the same smallness bounds.

Apply §8.1 at cut $\beta$ to **existence** of such a map with the specified restriction. All parameters are ground or prefix names. Thus $w$ alone forces it, and it holds in the actual generic. There is no assertion that this generic contains the second master condition. The conclusion persists through §4.2 because the internal witnesses and their tests are below $\theta$. For each request the reasoning can be applied below any condition deciding the relevant ordinals. Equivalently the set-forcing theorem gives (7) for all requests below (4).

This is a ZF argument once the strengthened conclusion of §5 is available. That conclusion also requires just a fixed formula for each of the two transfers in §2, with the extra tuple components quantified. We obtain
$$
                  \mathrm{PA}+F\ \vdash\ R({\rm ZFC}+L^*).      \tag{8}
$$

## 9. What the approximation buys

### 9.1. Strictness and a second route to correctness

In fact clause 1 of $L$ and (7) imply (6) directly in ZFC. In $V_\theta$ the ordinal $\lambda$ is a correct target for $\kappa$ at each complexity, by $V_\lambda\prec V_\theta$ and the existence of an internal $K$. For each $b<\lambda$ reflect existence of such a target above $b$ into $V_\lambda$, using parameters $\kappa,b$. This works uniformly by set satisfaction and the recursive construction of the correctness test. Thus the approximation proof gives another way to obtain the super scheme, independent of the translated correctness argument in §6. The continuation with $\Phi^+$ for clause 3 still uses X §6.

All three ranks $V_\kappa,V_\lambda,V_\theta$ satisfy $T_{\rm s}$ by (6) and elementarity. A $C^{(n)}$-super $A_2$ cardinal is $C^{(n)}$-extendible, by restricting a witnessing map with first image above the requested domain height. Thus $V_\kappa$ satisfies the whole proper-class correctness scheme for extendibles. In $V_\kappa$ choose a small $A_2$ witness with inaccessible target, giving an almost huge tower by §7. For existence, $V_\theta$ has just such a witness by (7) with inaccessible target $\lambda$. Reflect the parameter-free assertion to $V_\kappa$ using the elementary inclusions. The tower persists in $V_\lambda$. In $V_\lambda$, use $\kappa$ itself for the extendible and the inaccessible rank above that tower. Hence $V_\lambda\models T_{\rm ext}^+$.

In $V_\theta$, the image $\lambda$ is extendible by $J$ and (6). Thus above each bound in $V_\lambda$ there exists in $V_\theta$ an inaccessible extendible whose rank satisfies $T_{\rm ext}^+$, using $\lambda$. Reflect to $V_\lambda$, then transfer the resulting universal sentence up to $V_\theta$. Now use any internal $K$ from (7) with height $s<\theta$, and choose such an extendible above $s+\omega$. These witnesses verify $L$ in $V_\theta$. In particular
$$
                 {\rm ZFC}+L^*\ \vdash\ R({\rm ZFC}+L).
$$
This is another strict comparison of reflection bounds under consistency of the stronger theory.

### 9.2. A simultaneous statement for arbitrary predicates

There is a more concrete consequence, suggested by the adversarial review. In the final ZFC model take the single normal measure
$$
                         U=\{Z\subseteq\kappa:\kappa\in J(Z)\}.
$$
For **every** $P\subseteq V_\kappa$ there is $D_P\in U$ such that

* $(V_r,\in,P\cap V_r)\prec(V_\kappa,\in,P)$ for every $r\in D_P$.
* For **every pair** $p<r$ from $D_P$ there are arbitrarily large $h<\kappa$ with cofinal elementary maps
$$
 i:V_r\to V_h,\qquad {\rm crit}(i)=p,\quad i(p)=r,\qquad
                         i(P\cap V_p)=P\cap V_r .                \tag{9}
$$
The map is elementary in the membership language. The extra equality specifies precisely which predicate trace is transported.

Indeed $P\in V_\lambda$. In $V_\lambda$ form $T_P\subseteq\kappa$ consisting of $p$ with such maps to cofinally many heights there, with $r=\kappa$. In $V_\theta$, $J(P)\cap V_\kappa=P$, and the internal maps from (7) can be made to agree on $P$ itself by taking $a>\kappa$. Consequently $\kappa\in J(T_P)$.

In $V_\lambda$ let $D_P$ consist of $r\in T_P$ satisfying the first bullet and the second for all $p\in T_P\cap r$, with the maps required inside $V_\kappa$. Then $\kappa\in J(D_P)$. Indeed $(V_\kappa,\in,P)\prec(V_\lambda,\in,J(P))$ by applying $J$ to the set structure and using fixation of its domain elements. Also $J(T_P)\cap\kappa=T_P$, so the second test at the image is just the definition of $T_P$. This proves both bullets, including the assertion about a single measure for all predicates. The measure-one set can depend on the predicate.

## 10. Iterating the approximation requirement

The argument admits a further uniform strengthening. This section specifies the strongest bound in this note.

For a cofinal configuration $k:V_r\to V_h$ with critical point $p$, $k(p)=r$, the two elementary inclusions and inaccessible $p,r$, define $P_\alpha(k)$ for $\alpha\le h$ by recursion. $P_0$ just requires the configuration. $P_\alpha(k)$ requires it and, for every
$$
                   \beta<\alpha,\quad a<r,\quad b<h,
$$
a configuration $l:V_r\to V_t$ with the same $p,r$, satisfying
$$
       \max(b,\beta)<t<h,\qquad l\upharpoonright V_a=k\upharpoonright V_a,
                   \qquad P_\beta(l).
$$
This recursion is on sets, decreasing the height and the order. Write $P_{\rm full}(k)$ for $P_h(k)$, using the map's own target height. Denote by $L^\dagger$ the assertion $L^*$ with (7) strengthened to require $P_{\rm full}(K)$ for each requested approximant. This implies $P_{\rm full}(J)$ too.

### 10.1. The ground recursion

In the ground variant $P_\alpha^g$ require the ZF and iteration tests in $E$ of §5. At every descent from $h$ to $t$ require the iteration inside $V_t$ to agree below $t$ with the one inside $V_h$. The requirement that the top stage itself agrees with a still larger universe is kept separate. This makes the test on the top graph intrinsic to it and its supplied hierarchy.

For clarity about absoluteness, for a fixed $p,r,h$ all possible smaller graphs are relations between $V_r$ and ranks below $h$. The bounded table of their answers can be computed by recursion on $t<h$, storing orders $\le t$ and testing all shorter candidates by their already stored answers. Compute each level's iteration by set satisfaction for the corresponding rank, and check agreement by comparing stage definitions there. Then test the top graph separately. The whole calculation exists in $N$, and for $h<\theta$ in $C$ as well. All candidate relations of these types are the same by power-set correctness. In $W$ ask for the supplied hierarchy and a table satisfying the recursion. Uniqueness follows by least disagreement on a set. These operations do not require a truth predicate on $W$.

Repeat the final observation of §5 with an extra ordinal $\alpha$ in the varying tuple and require the top graph to pass $P_\alpha^g$, with target height strictly above $\alpha$, in both the internal demand and the ambient test. Still include the prescribed partial graph and lower bound in the tuple. The proof excluding earlier successes is unchanged. The bounded table is absolute at the earlier height, and the interval test supplies agreement with the surrounding iteration. The conclusion is the following single assertion for the actual graph in $N$.

For every $\alpha<\theta$, if $P_\alpha^g(j)$ holds, then for every proper rank restriction of $j$ there are compatible extensions of it inside $C$ at arbitrarily large heights $t>\alpha$ below $\theta$ satisfying $P_\alpha^g$. This is uniform because the order is a variable in one fixed formula. Induction in $N$ gives $P_\theta^g(j)$. Indeed to prove the demand at order $\alpha$ use this assertion separately at every $\beta<\alpha$.

Apply §5 once more, this time testing $P_h^g$ at the graph's **own** proposed height $h$ on both sides. The test passes for $j$ at $\theta$. Thus we get ground approximants of arbitrarily large height $s<\theta$ satisfying $P_s^g$ themselves, with any one bounded restriction prescribed.

### 10.2. Transferring the orders to the lifted maps

In $X$ induct on $h\le\theta$ for all ground configurations agreeing with the ambient iteration below $h$. The assertion is for **every** generic satisfying $k\,''G_r\subseteq G_h$. Such a generic gives the cofinal lift by §4.1, whether or not it contains any particular chosen master. For each $\alpha\le h$ transfer $P_\alpha^g(k)$ to $P_\alpha$ of this lift, dropping the iteration requirements.

For a demand at $\beta<\alpha$ and $a<r,\ b<h$, first choose the stabilized prefix and bound on names as in §8.2. Ask for a ground child agreeing on that larger rank, and of height $t$ exceeding the image of the prefix stage, $b$ and $\beta$, with $P_\beta^g$. The extension formed in §8.2 forces capture of the child's image conditions. By the induction hypothesis at $t$ the child lift then satisfies $P_\beta$. Include this in the **existential** assertion transferred by prefix homogeneity. It is preserved along the remaining tail, since all graphs of lower-height candidates have rank below $t$, the top child graph remains present, and the ranks below $t$ are unchanged. The recursive answer on the same data is unique. This proves the demand in the actual extension, finishing the induction.

Do the same once for the children satisfying $P_t^g$ at their own height. They therefore witness (7) with $P_t$ in the actual extension. All the internal witnesses survive §4.2. We have proved the proposed bound
$$
  \boxed{\ \mathrm{PA}+F\ \vdash\ R({\rm ZFC}+L^\dagger)\ }.     \tag{10}
$$

In ${\rm ZFC}+L^\dagger$ take one child of height $s$ satisfying $P_s$. It satisfies the approximation assertion (7) relative to its own height, by taking $\beta=0$. Use it in the proof of §9.1. Thus $V_\theta\models{\rm ZFC}+L^*$, and ${\rm ZFC}+L^\dagger$ proves $R({\rm ZFC}+L^*)$. This is again strict for reflection assuming consistency of the stronger theory. One must not infer that this particular child itself has arbitrarily high children of their own full order from $P_s$ alone.

### 10.3. An alternative avoiding the continuation

For the final bound one can avoid the continuation lemma and the forcing translations for correctness at the cost of one more fixed comparison. Replace $g(t)$ everywhere by the least strongly inaccessible $\Delta>t+\omega$. The same two bounds follow using $\kappa$ and $A\prec C$ for the smaller inputs, and $\kappa'$ for $t=\theta$. The construction through (5) and the internal comparisons go through. Omit §4.2. The set $M_\theta$ already satisfies ZFC by (5) and the ZFC verification for $M_\lambda$.

Write $D^g(k)$ for the configuration together with the ground requirement that there be arbitrarily high children matching any bounded restriction, each of its own full order. This is one fixed bounded test by §10.1, with iteration agreement on the outermost child edge included. We proved $D^g(j)$ there. Repeat the last comparison of §10.1 with $D^g$ as the requirement on the candidate itself. Obtain arbitrarily high children satisfying $D^g$ in their own right. The argument of §10.2 transfers $D^g$ to the corresponding pure property of a captured lift, so the §8.2 homogeneity argument gives an **internal** child with this pure property in $M_\theta$.

For the outer lift we have (7), so the short argument in §9.1 yields (6) directly and supplies in $M_\theta$ unboundedly many extendibles with the rank property of clause 3. Use the internal child just obtained for clauses 1–2 and the strengthened approximation clause, and take the extendible above its height plus $\omega$. Thus $M_\theta$ itself verifies the theory in (10). All satisfaction assertions here are on set structures in the ambient ZF extension. This variant still uses the input comparisons and the forcing construction through D §8.1. It avoids relying on the extra uniformity of D §9 or $\Phi^+$ for (10).

## 11. A huge cardinal proves reflection for the new lower theory

Write $T_H={\rm ZFC}+$ “there is a huge cardinal” and $T_\dagger={\rm ZFC}+L^\dagger$. Independently of the argument from F we have
$$
                            T_H\vdash R(T_\dagger).              \tag{11}
$$

Use the ordinary huge ultrapower $u:V\to M$, with $\kappa={\rm crit}(u)$, $\lambda=u(\kappa)$, $\nu=u(\lambda)$, and $M$ closed under $\lambda$-sequences. The measure formulation is the one in [Hu §14][Hu] or [Bagaria–Lücke §8][BL]. The cardinals $\kappa,\lambda$ are inaccessible in $V$, the latter by closure and inaccessibility in $M$. We have $V_\lambda^M=V_\lambda$, and $J=u\upharpoonright V_\lambda\in M$ by $|V_\lambda|=\lambda$ and closure. Put
$$
          \theta=\sup u\,''\lambda,\quad A=V_\kappa,\quad
          B=V_\lambda,\quad C=V_\theta^M,\quad D=V_\nu^M .
$$
In $M$, $\nu$ is inaccessible, so $\theta<\nu$ using the image sequence in $M$. In particular $J\in D$.

There is a direct elementary reflection argument. We have $A\prec B$ since $u$ carries the former structure to the latter fixing its elements. Take cofinally many $\alpha<\lambda$ with $V_\alpha\prec B$, by bounding least witness ranks on each lower rank for **all** formula codes using inaccessibility. Then $V_{u(\alpha)}^M\prec D$ for each of these $\alpha$. Their elementary union gives $C\prec D$. Restriction of $u$ to $B$ is elementary into $D$, hence also into $C$. Transferring $A\prec B$ by the cofinal map gives $B\prec C$ as before.

Now all requests for internal copies used in §10 are immediate by $C\prec D$, without the ground iteration or the forcing. Given $a<\lambda,\ b<\theta$, the parameters $\kappa,\lambda,b,J\upharpoonright V_a$ belong to $C$. In $D$ use $J$ itself at height $\theta$ as the witness extending the given restriction above $b$. Reflect existence to $C$. If $P_\beta(J)$ holds for $\beta<\theta$, include $\beta$ and that requirement, and demand height above $\beta$ too. Induction gives $P_\theta(J)$ in $D$. Reflect again requiring the witness to satisfy the order of its own height. The computations on each bounded witness are absolute since every candidate smaller graph has bounded rank. This proves the full approximation clause of $L^\dagger$ for $J$ in $D$.

As in §9.1, the internal copies give (6), and $C$ sees unboundedly many inaccessible extendibles with the required rank property. Transfer this universal statement to $D$ and choose such a cardinal there above $\theta+\omega$. Thus $D\models T_\dagger$. All the reasoning involves set satisfaction and the huge ultrapower. Equivalently transfer back by $u$ to obtain $V_\lambda\models T_\dagger$ in $V$. This proves (11).

**Another check on the step producing internal copies.** The ordinal $\theta$ is outside the range of $u$, since all ordinals below $\lambda$ map strictly below it and the rest map at least to $\nu$. In the notation of §2, if a tuple in $Y^C$ first allowed some witness at height $\theta$ with no earlier successes on $Y^C$, capture it in $u(S_\xi)=Y^C\cap V_{u(\xi)}^M$. In $M$ the least success over that set would then be $\theta$. The set and all fixed parameters are in the range of $u$, hence so is that uniquely defined ordinal, a contradiction. This gives the original comparison by the same method as §5. The direct argument with $C\prec D$ is shorter.

## 12. Calibration, review and decision

Over PA the proposed comparisons are
$$
\begin{gathered}
 R(T_B)\ \Longrightarrow\ F\ \Longrightarrow\
 R(T_\dagger)\ \Longrightarrow\ R({\rm ZFC}+L^*)\
 \Longrightarrow\ R(T_L)\
 \Longrightarrow\ R(T_{\rm s}),\\
 R(T_B)\ \Longrightarrow\ R(T_H)\ \Longrightarrow\
 R(T_\dagger),\qquad R(T_L)\ \Longrightarrow\ R(T_{\rm ext}^+).
\end{gathered}
$$
Here $T_B$ is the local rank-embedding sufficient theory of [U §7][U], below almost 2-huge in reflection. The arrows between reflection statements are strict under consistency of the respective stronger theories, by rank-model soundness and second incompleteness. In particular the new lower theory is itself strictly below huge in this sense. **No arrow between F and $R(T_H)$ follows.** Nor does the proof show that $R(T_\dagger)$ cannot imply F over PA.

The closest comparisons are [Hou, Propositions 6.2.6–7][Hou] for super $A_2$, [Bagaria–Lücke][BL] for exact structural reflection around huge, and [Hu §§15–16][Hu] for the forcing machinery. The review of related finite principles is [here][Lit]. The additional point of (9) is a single normal measure controlling all the pairs for each predicate. The good set depends on the predicate. This is insufficient to claim a fixed pair works for every predicate, as one would want in an exactness argument. No priority claim is intended.

The independent referee checked the new argument in stages including the restricted-prefix homogeneity, the order recursion and the huge comparison. The referee supplied the shorter argument in §6, the symmetry idea of §8.1 and the predicate strengthening of §9.2. The reviews are paper checks under the stated earlier imports. The most useful remaining technical audit is the transfer of the two fixed ambient comparisons all the way from the finite signed tests and the formal verification of the name translations at inverse limits. The claim about arbitrary internal orders is expressed by one bounded table recursion, without asking the finite witness for any additional data.

**Decision — continue with F.** The finite operation and the interval test remain unchanged. The next separating question is whether the dependence of $D_P$ on $P$ can be reduced enough to obtain a fixed pair satisfying a structural reflection principle. For the opposite bound the issue remains the supply of extensions above the first image in U §7. Neither question is settled here.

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
[X]: F-almost-huge-with-extendibles.md
[U]: F-almost-2-huge-upper.md
[Lit]: ../../../literature/f-hugeness/F-hugeness-literature-review.md
[Hou]: https://diposit.ub.edu/dspace/bitstream/2445/215069/1/TFM_Hou_Nai_Chung.pdf#page=65
[BL]: https://arxiv.org/pdf/2106.01462#page=19

