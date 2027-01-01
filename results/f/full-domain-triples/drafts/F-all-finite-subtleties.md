> **Provenance.** Imported 2026-12-31. Source: branch cardinals/full-domain-triples-program, commit 4407ff324c48, path jobs/2026-12-26-full-domain-triples/drafts/F-all-finite-subtleties.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft (status lowered at import: the second reader asked for revisions; the reader was an AI agent, see [the report](../reports/F-lower-bound-audit.md)). Changes at import: 2 links remapped. Not peer reviewed.

# Two copies and all finite degrees of subtlety

26 December 2026 · Conditional proof draft over PA · [Project criteria][guide]

## Result and scope

Let $T_\infty$ be ZFC with the single additional axiom
$$
  \forall\alpha\in\mathrm{Ord}\ \exists\delta>\alpha\
       \forall m\in\omega\setminus\{0\}\quad
           \delta\ \text{is }m\text{-subtle}.
$$
The proposed new bound is
$$
   \boxed{\quad\mathrm{PA}+F\ \vdash\
                \mathrm{RFN}_{\Sigma^0_1}(T_\infty).\quad}             \tag{1}
$$
Reflection means uniform soundness for halting assertions. This draft is conditional on the two-copy interpretation in **F-two-copies-Mahlo.md**, especially its Parts 1–6 and the initial-segment comparison in 7A. It uses neither the iteration of the Mahlo argument nor the choice of a constructible club in that draft. It modifies one finite enumeration in the proof. It adds **no condition** to F. The same argument would work from Q.

The main new point is a finite calculation with labels for sets. It is inspired by the standard use of an elementary embedding to take the last coordinate of a list at its critical point. We can move a code for a list and take this section. We also need to move the new section, and keep the old and new moves consistent with each other. Only two such pairs need be retained at a time during the descent. Here the two codes within one pair are at different cutoffs. The two pairs used together describe successive arities.

The uniformity issue is serious. A rule that can be applied any fixed number of times outside an interpreted structure need not work for all its internal natural numbers. Sections 5–7 implement the iteration **inside a single finite realization**. This is the principal argument to audit, along with §3. The result has not been independently verified or formalized.

## 1. The finite problem and the target

For every $k$, ask for a finite multiplication table with $e$ satisfying
$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z).
$$
Require $x\le y\ \Longleftrightarrow\ L_x^3(y)=e$ to be a total preorder, where $L_x(y)=x*y$. Its classes are levels. Mark $k$ levels strictly below the class of $e$. Write $\delta(x)$ for the level of $x$, and $x(i)$ for the induced action on levels. For every three increasing marks $a<b<c$ require $x$ with
$$
                    \delta(x)=a,\qquad x(a)=b,\qquad x(b)=c .
$$
For every four increasing marks $a<b<c<d$, require such an $x$ with $x(i)<d$ for each level $i<c$. This is F. In consecutive numbering the last test is $x(c-1)<d$. For example, remove label 1 from the classical Laver table of size 32 in residue notation. In the original valuation levels use $0,1,2,4$. The rows $17,13,3,2$ give the four triples in lexicographic order, with 17 giving the extra domain bound.

For the [Baumgartner–Friedman list formulation][sub], an $m$-list on a limit ordinal $\rho$ assigns $f(s)\subseteq\min(s)$ to $s\in[\rho]^m$. A set $H$ is homogeneous if
$$
 f(s)\cap\min(s\cup t)=f(t)\cap\min(s\cup t)
                    \qquad(s,t\in[H]^m).
$$
For $m>0$, $m$-subtlety asks for a homogeneous $(m+1)$-element subset of every club, for each such list. We include a convenience case $m=0$ with a single value $f(\varnothing)\subseteq\rho$ and automatic homogeneity. Write $b_\rho(s)=\min s$ for nonempty $s$, $b_\rho(\varnothing)=\rho$.

## 2. The precise input from the two-copy proof

The imported calculus is the modification of [Hu §§5–9][hu] described in the companion draft. In particular we use its endpoint convention $p_c\le a_c$, its restricted rollback and its modified first bit. Here is the interface so the extra dependencies can be checked.

* A column $T$ of height $H$ is $T_0<\cdots<T_H$ below saturation. An edge $S\to T$ requires $S_H<T_0$ and, at each $1\le r\le H$, a witness $Q$ fixing below $S_0$, with $QS_i=T_i$ for $i<r$ and $QT_{r-1}\le T_r$. Edges compose. The word actions are extensive and strictly increasing before saturation. A transported action $J\triangleright P$ satisfies $(J\triangleright P)J=JP$ and fixes below $Ja$ if $P$ fixes below $a$.
* With fixed base $B$, admissible actions fix through $B_H$. Available columns satisfy $B\to T$. Retain a past available column $O$, a positive cell $c$ eligible there, an admissible action $P$ fixing below $p_c$, and $d=Pc>c$. The available present chain starts at $T$, with $O\to T$ and $PO\to T$. Earlier data can be acted upon simultaneously, changing the action to $J\triangleright P$. The present can advance by composing edges. There is no demand that $PT$ survive.
* F supplies these data at arbitrary simultaneous heights and lengths. In Part 1 of the earlier draft a row $P$ gives a fresh edge $S\to PS$ above a whole chain $S\to U^0\to\cdots$, with $P^2$ still visible on every point of that chain. The crucial inequality for the master row $A$ is $A^2(i)<d_{\rm mark}$ for **all** $i<b$ because $A(b)=c_{\rm mark}$ and $A$ survives below $c_{\rm mark}$. One uses $O=PS$ and $T^i=P^2U^i$, then transports everything once more away from the base. These are the only seed requirements here.
* A label $x$ at time $t$ has images and extensions to later times obeying the slot law (5.3) of Hu. An action fixing below $t$ acts there just by extension. Write $x\preceq y$ for the comparison within a cell given by inclusion of both readings at all slots. Comparison persists under every slot. If $Q$ fixes the cell of $x$, then $Qx\preceq x$ at the common time by Hu Lemma 6.1. Full qualification $G_x$ has rank at most six. We always extend earlier labels to the time of comparison.
* A test of rank $r$ uses a prefix through position $r$. Tests are covariant and pass along edges. The command $[z;\Delta]$ of rank one above the maximum premise rank forbids a tuple satisfying all of $\Delta$ after any permitted action preserving that rank. Write $KA=[\,;A]$. If a family of premises and a fresh tuple satisfying $\Delta$ cannot persist through $b$ edges, the remaining premises imply $[z;\Delta]$ after $b+1$ edges, by [Hu Lemma 5.4][hu]. Full qualification is included when binding labels for ordinary decisions.
* Each fixed auxiliary formula has signed tests $D^+,D^-$. Both signs are increasing in each free label at a fixed cell. With full qualifications, opposite signs close within a fixed number of edges at sufficiently large height. This is [Hu Lemma 6.2][hu]. The test ranks and costs depend on the written formula. A numerical variable does not add a variable number of connectives.
* In the selected structure $\mathcal H$ every true formula on named inputs has its positive sign selected, and analogously for negative signs. A qualified command is selected exactly when no named tuple makes all premises selected. Every finite collection of selected requirements has common realizations on arbitrarily high, long chains. This uses the open-condition construction of the previous Part 4. No pairing of sets is assumed to be definable in $\mathcal H$.
* In $\mathcal H$ let $V$ be the ambient Zermelo interpretation, $N_c\prec N_d$ the transitive ZF interpretations of the two lower segments and $\kappa<\lambda$ their ordinal heights. The three have the same natural numbers. $N_c$ is a set of $N_d$. Every subset in $V$ of a set in either segment belongs to that segment. All these facts are from Parts 5, 6D and 7A. We use them in the satisfaction construction, without an external well-foundedness assumption.

**The one modification to enumeration.** For a full height $H$ use also $h=H-1\ge7$. Check the last label admissibility condition of [Hu §6.1][hu] at both heights. At height $h$ use columns $U$ with $U_0>B_H$ and $B^-\to U$, where $B^-$ is $B$ truncated through $h$. Keep the same set of actions fixing through $B_H$, the same slots, tests, and numbers. Every truncated full available column is available in this sense.

Specifically, at either height forbid two rejections of the readings on fully qualified inputs, and forbid two readings if there is a successor at that height. This is a finite filter on the same enumeration. It preserves the record construction in the earlier Parts 3 and 6B. The verification of legality uses only the eligibility witness through position six and, for the first bit, one successor. At either height simultaneous readings on fully qualified inputs store the first bit at that successor, contrary to the passed rejection of that bit. Both rejections force rejection of the second storage test, contrary to the second bit via eligibility. The restricted rollback and the slot verification are unchanged. Induct downwards on time as before. Qualification and the reading comparison for comprehension are still proved on long **full** chains. No arithmetic or comprehension theorem on a limit of short chains is required.

This modification is important. Applying complementarity on a short column solely on the strength of legality at full columns would leave a gap.

## 3. Copying a newly supplied label

Work at either height. For a qualified $x$ at the present column $T$ in **cell $c$ itself**, say that $x'$ in cell $d$ is paired with it if we have a fully qualified $\bar x$ in cell $c$ at $O$ satisfying at $T_0$
$$
       x\preceq\bar x,\qquad x'=(P\bar x)|_{T_0}.                 \tag{2}
$$
In the right side $P\bar x$ starts at $(PO)_0$. Its qualification passes from $PO$ to $T$. This requirement is external to the auxiliary language. It persists under advancement and simultaneous action by slot composition and transport. Several pairs use the same $O,P$. No compatibility of the underlying representatives beyond (2) is needed.

**Pairing lemma.** At the cost of the last edge of a chain with at least one edge, add a pair for any currently qualified $x$ in cell $c$. All existing tests and pairs survive on the transformed chain.

Let $F_*$ be the last column. Take a position-seven witness $Q$ of $O\to F_*$. Apply $Q$ to the earlier columns, the entire chain **except** $F_*$, and all parameters. The penultimate last entry maps strictly below $Q(F_*)_0\le (F_*)_7$, so the entire retained chain survives. Keep $QO$ as the new anchor and $Q\triangleright P$ as the new action. $QO$ agrees with $F_*$ through position six. Also $Qc=c$ because $c$ is present at $O$.

The new source is $Qx$ at $QT$. As its earlier representative at $QO$ use $x$ extended along the original chain to $F_*$. Qualification there depends only on the common prefix. At time $QT_0$, $Qx\preceq x$ since $Q$ fixes $c$. The new target is the extension of the image of this representative under $Q\triangleright P$ from $QPO$ to $QT$. This gives (2). The new target cell is $Qd$, which may differ from $d$. At no point do we ask $Q$ to fix $d$.

### Agreement on formulas with old parameters

For each fixed formula $\phi(t,\vec x,\vec y)$, with cell parameter $t$, paired tuple $\vec x,\vec x'$ and arbitrary fully qualified old parameters $\vec y$ strictly below $c$, the premises
$$
 D^\epsilon_{\phi(c,\vec x,\vec y)},\qquad
 D^{-\epsilon}_{\phi(d,\vec x',\vec y)}                           \tag{3}
$$
close in bounded length, uniformly over the data. Numerical parameters are bottom labels. In this argument one may quantify over the whole auxiliary structure. No paired label is among the bound old arguments in the comparison commands. Translate label equality by the fixed global interchangeability formula before taking signs. The parameter $t$ and each of the label arguments are free in the formula being compared.

To see this, the second sign gives, after a bounded number of edges, the command
$$
  [\vec v;\ G_{\vec v},\ \vec y\preceq\vec v,\
                  D^\epsilon_{\phi(d,\vec x',\vec v)} ] .         \tag{4}
$$
For any instance, monotonicity would give both signs on $\vec v$. Apply complementarity and compression. Use equality in the comparisons for cell and numerical variables.

Call the new start $T$. Take a position-$r$ witness $Q$ of $O\to T$ for $r$ strictly above six and the ranks of both signs and (4). Put $I=Q\triangleright P$. Then
$$
 Qc=c,\quad Ic=Qd,\quad IT_j=Q(PO)_j\ (j<r),\quad
               QT_{r-1}\le T_r .
$$
In particular $I$ fixes below $p_c$. Act on the first sign by $I$. Pass it from the indicated prefix of $QPO$ to that of $QT$ using the corresponding transported position witnesses of $PO\to T$. For a test of rank $a<r$ all required values are bounded by $QT_a$. We never need $QT$ to survive through its last coordinate.

The additional comparison beyond the previous two-cutoff proof is
$$
                   Ix\preceq I(\bar x|_{T_0})
                       =I(Q\bar x)=Q(P\bar x) .
$$
Here $Q\bar x$ is just extension since $Q$ fixes below $O_0$ and $QO_0=T_0$. At $QT_0$ the right side extended is precisely $Qx'$. This is why (2) needs only the one-sided comparison. For the old parameters we have $I\vec y\preceq\vec y$ and $Q\vec y\preceq\vec y$ at the same final time. The unaltered $\vec y$ is fully qualified at this prefix by $Q\triangleright Q$, which fixes below $T_0$ and takes $T_j$ to $QT_j$ for $j<r$.

Raise the transported first sign by monotonicity to $D^\epsilon_{\phi(Qd,Q\vec x',\vec y)}$. The tuple $\vec v=\vec y$ violates the $Q$-image of (4) at the identity. This proves (3).

**A usable test of agreement.** For a chosen formula impose the two commands, one for each sign, denying (3) with $\vec y$ bound, qualified and in the old range. For an empty old tuple these are unbound commands. By one further compression they hold after a fixed number of edges with (2) retained. Call these ordinary tests $\operatorname{Agree}_\phi$. In the selected structure they imply the actual equivalence for all old arguments, since a discrepancy on names would exhibit the forbidden signs. Conversely on a finite chain we use only the commands, never an assumption that a column evaluates formulas classically.

In the applications, any varying old argument can be taken to be a label or number. The range restriction “cell strictly below $c$” and all cell requirements in commands are ordinary rank-zero tests. For formulas with an unbounded natural number as a parameter one can bind all bottom labels as old arguments. There is no iteration of this comparison indexed by the numerical value.

## 4. The set calculation to be implemented

Work for now in the interpreted structures. A state at a cutoff $t=c$ or $d$ uses a label $x$ of that cell whose well-founded class codes a set $X\subseteq N_t$. We call $Y$ below the reservoir of points still eligible for the homogeneous set. Write $\rho$ for its ordinal height. Use two tags to code a set $Y\subseteq\rho$ and an $m$-list $f$ by the positive entries
$$
      \langle 0,\beta\rangle \quad(\beta\in Y),\qquad
      \langle 1,\langle s,\xi\rangle\rangle
                      \quad(s\in[\rho]^m,\ \xi\in f(s)).
$$
Require no other entries. Use the usual set-theoretic ordered pairs, and the convention for $m=0$ from §1. Every such entry is in $N_t$. Indeed every internally finite set of ordinals below $\rho$ has an old bound, and belongs to $N_t$ by subset closure. Finite pairing remains in $N_t$. In particular the same assertion holds for nonstandard internal values of $m$.

Every required definable selection of entries is represented at the indicated cell by ambient comprehension. Select all raw well-founded representatives below the cell of the desired members. The new row is well-founded by the member criterion. Qualification as a code and all assertions below are fixed formulas of the auxiliary language using the translations into $V$ and $N_t$. For example one can define $f(s)$ by testing its entries, without presupposing a global function produced by Replacement in $V$. Full families of possible entries are bounded by products and power sets of the ordinal and of its finite subsets.

Say two valid codes agree below $\kappa$ if $X'\cap N_c=X$. This follows from the agreement commands for the formula that a well-founded label $v$ represents a member of the coded set, with $v$ ranging over old labels. It gives $Y'\cap\kappa=Y$ and equality of the list entries at all old tuples and old output indices. At arity zero the upper value need only agree when intersected with $\kappa$.

Call a state **bad** if $Y$ has no stationary subset homogeneous for $f$. Here “stationary” in the ambient calculation simply means meeting every closed unbounded subset of the ordinal in $V$. The calculation needs no choice or regularity assumption for this definition. Write **hit** for $\kappa\in Y'$ at the upper state.

### Lowering arity by one

Suppose $m=\ell+1$, $X$ is bad, $X'$ is valid and hits. In the lower segment's coding range define a new list and set by
$$
\begin{aligned}
 g(s)&= f'(s\cup\{\kappa\}) &&(s\in[\kappa]^\ell),\\
 Z&=\{\beta\in Y:\ \forall s\in[\beta]^\ell\
       f(s\cup\{\beta\})=g(s)\cap b_\kappa(s\cup\{\beta\})\}.
\end{aligned}                                                       \tag{5}
$$
For $\ell=0$ the new single value is a subset of $\kappa$. Otherwise it is a subset of $\min s$. Code $(Z,g)$ by $z$ at $c$. Call the first equation **Section** and the second **Update**. Section uses the two cutoffs. Update uses only the lower cutoff and the two lower codes.

The new state is bad. If $H\subseteq Z$ is stationary and homogeneous for $g$, take two $m$-subsets of $H$, remove their maxima, and use Update. Agreement of the two shortened values below the lesser minimum gives exactly the required agreement for the original sets. For $\ell=0$ both values are restrictions of the same set. This contradicts badness of $X$.

Now pair $z$ with a valid $z'$ coding $(Z',g')$ at $d$. Suppose the new codes agree below $\kappa$ and the **upper** Update holds for $x',z'$. Then $\kappa\in Z'$. In fact $\kappa\in Y'$, and for every $s\in[\kappa]^\ell$,
$$
       f'(s\cup\{\kappa\})=g(s)
           =g'(s)\cap b_\lambda(s\cup\{\kappa\}).
$$
This uses Section on the left and agreement on old entries on the right. In the zero case the intersection with $\kappa$ is essential. Thus (5) gives another bad state that hits. Only Update has to be transferred between the two pairs. Transferring Section itself would illicitly require a third cutoff.

### Starting and stopping

Start at a purported list with no stationary homogeneous set, taking $Y=\kappa$. Agreement on the formula “the reservoir is the full ordinal” gives $Y'=\lambda$, hence a hit.

At arity zero, badness gives a club $C\subseteq\kappa$ disjoint from $Y$. Code it at $c$ and pair that code too. Transfer the club property and disjointness from $Y$ jointly. By agreement on old entries the resulting club $C'\subseteq\lambda$ has $C'\cap\kappa=C$. Thus $\kappa$ is a limit point of $C'$ and belongs to it, contradicting the hit. For a club code one can simply use the set of ordinals itself as a subset of $N_c$.

This is still only a calculation for a single reduction. We have no internal operation $x\mapsto x'$ and cannot yet apply induction to that operation in $V$.

### Local numerical check

The companion script **check-subtle-step.py** checks 49,696 instances of (5), with lower ordinal 4, upper ordinal 5 and arities 1 through 4. It enumerates upper lists and lower reservoirs with the extra point in the upper reservoir. For the shorter list it enumerates both possible extra bits at arity zero. At positive shorter arity its values on tuples involving the extra point never enter the check. For each case it verifies retention of the extra point, agreement of the new reservoirs, and preservation of homogeneity for all subsets of the new lower reservoir. Three negative controls show what can break if we drop the intersection in the last step, drop agreement, or fail to shrink the reservoir. This does not test the existence of any paired labels or verify the logical interpretation.

## 5. How to use finitely many logical rules on one chain

This section explains why the set calculation is enough even though the new pairs are constructed **after** choosing a realization. Use only ordinary tests in the following two kinds of rules. Every binding includes full qualification and the displayed sort and cell restrictions. The two distinguished cells are parameters.

* If premises $\Gamma(u)$ cannot all be selected on any named tuple in $\mathcal H$, the command $[u;\Gamma(u)]$ is selected by the decision clause.
* Suppose whenever $\Gamma(u)$ is selected on names there are names $w$ with all of $\Delta(u,w)$ selected. Then
$$
                [u;\ \Gamma(u),\ [w;\Delta(u,w)]]                 \tag{6}
$$
is selected. Otherwise a named $u$ would have all premises and the inner command, in conflict with the named witnesses. This works also with an empty $w$, to obtain new facts about existing names.

Use the ordinary positive sign for a stated fact, the negative sign for its negation, and the literal numerical and cell tests when specified. Keep different desired facts as **separate tests** in the conclusion of a rule. No unwarranted splitting of a signed conjunction at a finite column is needed. The agreement commands from §3 can occur as premises. To verify validity of a rule it suffices that selected agreement commands imply the corresponding equivalences in $\mathcal H$. No direction from semantic equivalence to selection of a particular agreement command is needed.

**Using (6) costs one edge.** Suppose its premises $\Gamma(u)$ hold at the present start of a chain of $L\ge1$ edges carrying (6). They pass to the last column $E$. At the identity there the inner command must fail. If its rank is $r$, there is an admissible $J$ with $JE_r$ visible and witnesses for all of $\Delta$ at $JE$. Take a position-$r$ witness $Q$ from the start $T$ to $E$. For the penultimate column $D$ of height $a$,
$$
             JQD_a < JQE_0 \le JQE_{r-1}\le JE_r .
$$
Act by $JQ$ on the whole chain except $E$ and on all its data. The first $r$ coordinates of $JQT$ are those of $JE$. The transported old parameters there are precisely their $J$-images after extension to $E$, since $Q$ fixes below $T_0$. The new witnesses and tests therefore work at the new start, using ranks strictly less than $r$. This is the witness construction of [Hu Lemma 5.4][hu], used in the direction that produces a chain of $L-1$ edges. It preserves all the outer commands, past columns and previously acquired pairs by covariance. It applies at height $h$ with the unchanged slot domains. A no-instance rule costs zero edges because it can be tested at the identity.

In particular the witnesses in the transformed chain need not have names in the original structure. The selected **outer** command guarantees the step for them as soon as the required tests are present. This distinction is essential when a new state is used as the input to the next reduction.

## 6. The finite list of commands

For specificity, use the following tests and rules. This is a description of fixed formulas, with $m,\ell$ number variables throughout. $x,z$ are labels of cell $c$ and $x',z'$ labels of cell $d$. A club code $w$ at $c$ represents a set of ordinals, and analogously for $w'$ at $d$. All semantic assertions are read in the ambient interpretation. Write $D(A)$ for the positive test of assertion $A$.

* $\operatorname{Valid}(t,x,m)$ means that $x$ codes a state of arity $m$ over the height of $N_t$. $\operatorname{Bad}(t,x,m)$ includes validity and the absence of a stationary homogeneous subset of its reservoir.
* $\operatorname{Full}(t,x)$ says the reservoir of that code contains exactly the ordinals below the height. $\operatorname{Hit}(c,x')$ says the height of $N_c$ is in the reservoir of $x'$.
* $\operatorname{Section}(c,d,x',z,\ell)$ and $\operatorname{Update}(t,x,z,\ell)$ are the two equations of (5). In Update the ordinal used throughout is the height belonging to $t$. $\operatorname{Avoid}(t,x,w)$ says $w$ codes a club in that height disjoint from the reservoir of $x$.
* For a paired state require the tests $\mathcal A(x,x')$ of §3 for Valid at every bottom input, Full, and the formula “the well-founded label $v$ represents a member of the coded set” at all old label inputs. For the club pair only the last test is needed, denoted $\mathcal E(w,w')$. For two state pairs require $\mathcal U(x,x',z,z')$, the tests for Update at all bottom inputs. For the terminal pairs use $\mathcal D(x,x',w,w')$, the tests for Avoid. Every one is a finite list of ordinary commands. In particular none asserts the existence of a row realizing a pair.

Use the following entry conditions, with the actual pairing kept separately as finite data.
$$
 \Gamma_m(x,x')=
  \big(D(\operatorname{Bad}(c,x,m)),\
      \mathcal A(x,x'),\ D(\operatorname{Hit}(c,x'))\big).
$$
A missing primed validity sign is deliberate. For purposes of verifying an outer command in $\mathcal H$, selected source validity and the selected agreement tests imply target validity. We do not infer an additional signed fact at a finite prefix from this observation.

**Rule I, initialization.** Given $D(\operatorname{Bad}(c,x,m))$, $D(\operatorname{Full}(c,x))$ and $\mathcal A(x,x')$, obtain $D(\operatorname{Hit}(c,x'))$. This is (6) with no fresh variable.

**Rule II, reduction.** Given $\Gamma_m(x,x')$ and the numerical test $0<m$, obtain a number $\ell$ and a label $z$ at $c$ with the separate tests
$$
 \operatorname{Succ}(\ell,m),\quad D(\operatorname{Bad}(c,z,\ell)),\quad
 D(\operatorname{Section}(c,d,x',z,\ell)),\quad
 D(\operatorname{Update}(c,x,z,\ell)).
$$
The construction of (5) and comprehension at $c$ justify (6). The witnesses exist in $\mathcal H$ for all named inputs meeting the premises, even if there is no pairing behind those inputs.

**Rule III, transfer of the hit.** Given the premises of II, all four outputs of II, $\mathcal A(z,z')$ and $\mathcal U(x,x',z,z')$, obtain $D(\operatorname{Hit}(c,z'))$. This again uses (6) with no fresh variable. Its semantic justification is exactly the equality at $\beta=\kappa$ in §4. After this rule only the pair $z,z'$ is needed for the next state.

**Rule IV, terminal witness.** From $\Gamma_m(x,x')$ and the numerical test $m=0$, obtain a club code $w$ in $c$ with $D(\operatorname{Avoid}(c,x,w))$. This uses the fact that every subset is homogeneous at arity zero.

**Rule V, terminal obstruction.** Forbid the simultaneous instance of the premises and output of IV together with $\mathcal E(w,w')$ and $\mathcal D(x,x',w,w')$. This is the no-instance command. It is justified by the club argument at the end of §4.

These five commands are all selected, by their justifications in $\mathcal H$. They have no dependence on the value of $m$. In particular the phrase “every $s\in[\kappa]^\ell$” in (5) is one set quantifier with a cardinality test, not a block of $\ell$ fresh variables.

## 7. Paying for the entire descent

Fix a common bound $b\ge1$ on the number of edges needed to obtain all the agreement tests for any of the indicated pairs or pairs of pairs. Parallel agreement tests use the maximum of the costs, since they persist. For example with $q$ the maximum depth of the expanded formulas compared in §3, take $a_0=1$, $a_{j+1}=4a_j+5$ from Hu Lemma 6.2. Then $b=a_q+2$ suffices. The first extra edge gives (4) by compression, and the second abstracts the possible discrepancy to the agreement command. Take a fixed height threshold covering the ranks, comparison arguments and compression at both heights. These constants depend only on the fixed formulas of §6 and the two-copy calculus.

Suppose that in $\mathcal H$ there is an $m$-list on $\kappa$ with no stationary homogeneous subset, $m>0$. Name $m$ and its full-reservoir code $x$ at $c$. Select their badness and fullness tests. Put $K=b+4$ and name the bottom number
$$
                        p=K(m+2).
$$
Use the selected numerical graph facts for this calculation, including the fixed numeral $K$. Take a common full realization of those tests, the five rules, the qualifications and the distinguished pair of cells. Height may be taken as large as needed for the **fixed** threshold. The choice of the full chain length is independent of the value assigned to the name $m$.

In this realization let $n$ be the actual numerical value assigned to the name $m$. Reading the graph facts gives the actual value $K(n+2)$ for $p$. Because $p$ is present at $T_0$, the support lemma of the earlier Part 2 ([Hu Lemma 5.2][hu]) gives a chain of exactly $K(n+2)$ edges of height $h=H-1$ starting at $T^-$. Indeed take a minimizing chain from $B^-$ ending below $T_0$ and act by the position-$H$ witness for $B\to T$. This maps its base to $T^-$ and keeps its last coordinate below $T_H$. Truncate $O,PO$ as well. All required retained edges still hold. All starting tests still hold because their ranks are covered. The same finite label domains are being used. This is a finite auxiliary chain, not a new synchronized trial. Its length can exceed $h$. All local lemmas about it use height only to cover the fixed positions and ranks.

Operate on this one short chain as follows.

| Stage | Operations | Maximum edges spent |
|---|---|---:|
| Start | Pair $x$, get $\mathcal A$, use I | $b+2$ |
| Positive arity | Use II, pair $z$, get $\mathcal A,\mathcal U$, use III | $b+3$ |
| Zero | Use IV, pair $w$, get $\mathcal E,\mathcal D$, use V | $b+2$ |

For the agreement cost simply advance the start by $b$ edges, composing the old edges. Pairing and applications of (6) each remove one edge at the other end after transport. All old tests survive these operations. At a positive step the output number has actual value one less than the input, by the numerical successor test. Simultaneous action preserves numerical values. Zero and positivity are literal numerical tests, so no search for a sign of a complicated formula is needed to choose the applicable rule.

By induction in the **surrounding arithmetic** on steps up to $n$, we reach the impossible terminal stage, since
$$
            (b+2)+n(b+3)+(b+2)<K(n+2).
$$
This is induction on an actual number in a finite realization. It uses neither induction in an expanded language containing a map of labels nor a prior bound on the value of a named number. The finite states and witnesses are searchable by PA in the already constructed finite domains. No trial of lower height has been used to construct a second satisfaction relation.

We conclude that for every positive internal $m$ and every $m$-list in $V$ at $\kappa$ there is a stationary homogeneous set there. The conclusion concerns one list at one arity at a time.

## 8. From the ambient calculation to a large cardinal theory

Consider $L^{N_d}$. The ordinal $\kappa$ is in $N_d$, and hence in its constructible universe. Take any positive integer $m$, $m$-list and club $C$ in this inner model on $\kappa$. The list is still a total list in $V$. For any internally finite subset of $\kappa$, take a bound below $\kappa$ and use the closure under ambient subsets in §2 to put the subset in $N_c$ and $N_d$. Its finite enumeration is there too by the same argument on a product. In $N_d$, every finite set of ordinals is in $L$ by ordinary internal finite induction. The models use the same natural numbers. The club is still closed unbounded, by the ordinal definition.

Apply §7 to obtain in $V$ a stationary homogeneous set. Its intersection with $C$ is unbounded because every tail of $C$ is club. Take the first $m+1$ points of that intersection. This finite selection works in Zermelo theory by finite induction and least ordinals. The selected tuple belongs to $L^{N_d}$ by the preceding argument, and agreement of its list values is absolute. **Only the finite tuple needs to descend to the inner model.** It would be unjustified simply to infer that the stationary homogeneous set belongs to $L$.

Thus $L^{N_d}$ sees one $\kappa$ which is $m$-subtle for every positive natural number there. In particular it is an uncountable regular cardinal by the elementary list characterization in [Friedman §1][sub]. For every old ordinal $\alpha$, this same $\kappa$ witnesses the existence of a larger such cardinal. Relativize to the constructible class in $N_c\prec N_d$, obtaining $L^{N_c}\prec L^{N_d}$. Reflect the single assertion with parameter $\alpha$ including the internal universal quantifier over $m$. This proves the desired proper-class assertion in $L^{N_c}$.

For (1) use the proof transformation of the earlier draft §7E. The [constructible interpretation][L] gives the ZFC axiom codes from ZF in $N_c$ and the extra axiom is the one fixed sentence just proved. For an alleged proof of a false halting assertion translate its formulas into the auxiliary satisfaction construction. Induction on proof lines yields the halting assertion in the bottom arithmetic, contradicting bounded-computation agreement as in [Hu §8][hu]. This is a uniform argument over codes assuming the earlier PA formalization. No model here has to assert its own soundness.

### A further consequence of the same initialization rule

Let $\Theta(\rho)$ be the fixed formula of $V$ saying that $\rho>\omega$ is a limit ordinal and that every positive finite list arity has the stationary homogeneous set property of §7 there. We now have $\Theta(\kappa)$. Re-run the argument with initial reservoir
$$
                  Y=\{\beta<\kappa:\Theta(\beta)\}.
$$
Replace Full in the agreement tests and in I by “the reservoir consists of exactly the ordinals below the indicated height satisfying $\Theta$ in the ambient universe”. This is a fixed formula. At $d$ the upper reservoir now contains $\kappa$ because $\Theta(\kappa)$ holds in that same universe. The rest is unchanged, including the use of an arbitrary subreservoir in II–V. This second run is justified after the first one, with its own fixed rank and length costs. It does not use a truth predicate for a varying formula.

Consequently the finite homogeneous subsets selected in $L^{N_d}$ can even be required to consist of ordinals themselves subtle at every positive finite degree. For a point $\beta$ satisfying $\Theta$, repeat the finite-tuple descent of this section at $\beta$. This observation is supplementary. The statement (1) needs only the first run.

## 9. The Friedman comparison

Let $S^+$ be ZFC with the internal sentence “for every positive $m$ there exists an $m$-subtle cardinal”. The proposed bound (1) implies $R(S^+)$, since $T_\infty$ proves the axiom of $S^+$ and proof conversion is elementary. The quantifier order matters. A proper class of simultaneous witnesses is more than we need here.

By [Friedman's 1998 Theorem 4.18][B], $S^+$ proves the finite Proposition B. For each pair of numerical parameters the conclusion that some finite bound works is a halting assertion by exhaustive finite checking. Instantiate the fixed proof in $S^+$ uniformly. Therefore the new lower bound would give
$$
        \mathrm{PA}\vdash F\to B.
$$
If $\mathrm{PA}\vdash B\to F$ as well, then $S^+$ would prove $F$ and hence its own consistency. Thus, assuming consistency of $S^+$ and the proposed proof, the first implication is strict over PA. This comparison needs no conjectured sharp reversal for B.

The older draft upper proof from one 2-huge cardinal remains separate. This note supplies neither a new upper bound nor a reduction of LT to F. Claims about other Friedman statements at higher levels require their own comparison.

## 10. Audit order and remaining question

1. Recheck the precursor interpretation, especially the endpoint $p_c=a_c$, the first storage bit, the comprehension argument on later inputs and the uniform treatment of arithmetic and axiom codes. Check legality with the two column heights before using the numerical chain.
2. Check that the one-sided comparison in (2) has the right direction at $QT_0$. The target cell is transported. Treating it as fixed would break this argument. No equality on chosen representatives of action words is used.
3. Check the distinction between selecting an outer command in $\mathcal H$ and using it later on unnamed tuples. The reduction must preserve a common start, all active pairs, and every outer command with only a constant loss of chain length. In particular numerical arity must occur as data in the formulas.
4. Check the internal quantifier over the common natural numbers and the descent of finite tuples to $L$. The transfer proves a result about the homogeneous tuple. It does not use downward absoluteness of stationarity.

The prior elementary solution of [the triple-only problem][P] loses the interval control used to generate the second copy. The closest methodological precedents are [Hu's finite calculus][hu] and [embedding and ultrafilter proofs of partition properties][ramsey]. Their theorems do not assert (1). Priority for this adaptation is open.

**Decision — continue with F, beginning with adversarial verification.** The proof gives a finite reduction for each arity, uniform in that arity. A single set homogeneous simultaneously for a coloring of *all* finite subsets would require another idea. The argument constructs neither an internal measure nor a coherent countably infinite series of choices. Those are the next obstacles for a Ramsey or measurable bound.

[guide]: ../../../../method/criteria.md
[hu]: https://hexagonmath.org/pdf/2612.03816v1
[sub]: https://cpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/subtlecardinals-1tod0i8.pdf
[B]: https://www.kurims.kyoto-u.ac.jp/EMIS/journals/Annals/148_3/friedman.pdf#page=34
[L]: https://math.berkeley.edu/~marks/notes/set_theory_notes_4.pdf#page=86
[ramsey]: https://victoriagitman.github.io/files/ramseylikecardinals.pdf
[P]: ../../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
