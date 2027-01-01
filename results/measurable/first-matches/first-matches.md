> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/reading/first-matches.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# First matches

*Research draft · December 24, 2026*

A proposed simplification of the finite graph problem in [unique-path-copying.md](../copying/unique-path-copying.md). The definition and argument below stand on their own.

There is one partial operation. It returns the **first column matching a given pattern on the observed positions**. Use it in two ways.

- On all positions under consideration, make one round of products.
- Start with one observed position and enlarge the observation set by one round of those same products. Look for a row whose first match stays put.

The second rule is repeated below the row it finds. The graph no longer carries any marked pairs, separate candidate ultrafilters, or separately specified families of questions. A finite lookup supplies the first candidate automatically.

I propose that over PA, success at all heights is equivalent to uniform arithmetic $\Sigma^0_1$ reflection for
$$
 T_{\rm fin}=\mathsf{ZFC}+\{\exists\kappa\, (o(\kappa)\ge r):r=1,2,\ldots\}.
$$
Here $o$ is Mitchell order and the axioms are separate for different numerals. This is a research argument. I have not formally verified it or established novelty. Section 8 deals with the passage to arithmetic proofs. Section 9 gives a separate counterexample for the version allowing missing products, independent of the reflection argument.

## 1. Complete finite definition

Fix $n\ge1$. Take a finite ordered simple graph $V$, with first point $0$, a point $h>0$ and
$$
 \{0,h\}\subseteq X_0\subseteq\cdots\subseteq X_n\subseteq V.
$$
The $X_i$ below $h$ are strictly growing initial segments of $V$ below $h$. Write $xEy$ for adjacency with $x<y$, $C(y)=\{x:xEy\}$, $S_{<t}=\{x\in S:x<t\}$ and $W_a=\{z:C(z)\subseteq [0,a)\}$.

**Lookups.** For arguments $x,y$ use the first two entries of each of these lists in vertex order, computed on $V$.
$$
 \{z:xEz\land zEy\},\qquad
 C(x)\mathbin{\triangle} C(y),\qquad
 C(y)\cap[x,\infty).
 \tag{L}
$$
Let $L(S)$ be $S$ together with all actual answers on $S^2$. Put $Y=L(X_n)$, $Z=L(Y)$. Require distinct columns for vertices in $Y$.

**One operation.** A reading on $S$ is the variable $z$, a constant from $S$, or one entry in (L) whose arguments are each $z$ or constants from $S$. No nesting. Fill a missing entry with $\bot$, which has just a loop to itself and no other edges. Denote the extended arrow by $\widehat E$.

For readings $f,g$, a bound $a$, and observation set $H\subseteq Z$, put
$$
 [f,g]_a^H=\min\{v\in Y:
 C(v)\cap H=\{z\in H\cap W_a:f(z)\,\widehat E\,g(z)\}\}.
 \tag{1}
$$
A missing minimum is failure. Write $P(S)$ for the set of all $[f,g]_a^Z$ with $a\in S$ and $f,g$ readings on $S$. It is undefined if any such minimum fails. For a point $p$ write $[p,z]$ for the constant and identity readings.

**Two rules.**

1. Require $P(X_i)$ to be defined and contained in $X_{i+1}$ for $i<n$.
2. Start with $R_n=\{b\in X_n:b>h\}$. Working backwards, keep $b\in R_i$ exactly when $b\in X_i\cap R_{i+1}$ and there exists $p\in R_{i+1}$ with
$$
 \max P((X_i)_{<b})<p<b,
 \qquad
 0<[p,z]_b^{\{b\}}=[p,z]_b^{P(X_i\cup (X_{n-1})_{<p})}\in X_{i+1}.
 \tag{2}
$$

Pass if $R_0\ne\varnothing$. The statement is that for every finite height $n\ge 1$ there exists a passing graph with its nested sets.

All $P$ arguments in (2) are subsets of $X_{n-1}$, so rule 1 covers them. The two readings $p,z$ in (2) are used directly in (1), even though $p$ can be new. No survival sets or choices of $p$ are supplied as data. The entire check is primitive recursive. For example one can take the maximum passing height on at most $s$ vertices, with default zero, and ask whether this function is unbounded.

## 2. What the equality measures

For $b\in X_i$, $b\in W_b$. At the singleton observation $\{b\}$ the required bit is $pEb$. If false, the least match is $0$. If true, it is
$$
 u(b)=\min\{v\in Y:bEv\}.
$$
Thus the positive value in (2) is determined by $b$ alone. At the larger set of observations the first match stays equal to $u(b)$ precisely when that column still answers every question correctly, since the larger set still contains $b$. In particular for tested $z\in W_b$ we get
$$
 pEz\quad\Longleftrightarrow\quad zEu(b).
 \tag{3}
$$

Here are two reasons the full products suffice as the question set.

**Reads are products.** Distinct vertices of $Y$ are distinguished on $Z$ by their first symmetric difference. Suppose $S\subseteq X_n$ is nonempty and $P(S)$ exists. For $t\in L(S)$, use as $g$ the constant $t$ if old, or the reading on two constants giving $t$ if new. All lookup answers are below at least one argument, so $t\le a=\max S$. Every member of $t$ lies in $W_a$. Therefore
$$
 [z,g]_a^Z=t,\qquad L(S)\subseteq P(S).
 \tag{4}
$$
This also proves the assertion that the larger observation set in (2) contains $b$. Rule 1 automatically keeps all six lookup answers.

**The threshold controls a whole interval of sets.** Take the same always-missing reading on both sides, for example the first intermediate from $z$ to $z$. Then (1) copies $W_a$ on $Z$. For every old $d<b$ the vertex representing $W_d$ is consequently below $p$ by (2). Every observed vertex whose members all lie below $d$ must itself lie below $p$. In particular $p$ exceeds every old point below $b$.

These observations explain the two extra finite sets $Y,Z$. The first offers the lookups as candidate values even before (4) is proved. The second prevents different candidates from coinciding on all observed positions.

## 3. Constructing a passing graph

Use $M_0(\alpha)$ always true, and let $M_{r+1}(\kappa)$ assert that the uncountable cardinal $\kappa$ has a normal nonprincipal $\kappa$-complete ultrafilter concentrating on $\{\xi<\kappa:M_r(\xi)\}$. The usual Mitchell rank calculation gives $M_r(\kappa)\leftrightarrow o(\kappa)\ge r$ for positive finite $r$ [1, Lemma 71].

Assume $M_n(\lambda)$. Work on the set $V_{\lambda+\omega}$, with membership as $E$ and with a well-order arranged first by rank. Put $V_\xi$ first at each **limit** rank $\xi>0$. For each measurable $\kappa\le\lambda$ choose a normal measure $U_\kappa$ witnessing the largest level at most $n$ available there. Put
$$
 u_\kappa=\{z\subseteq V_\kappa:
             \{\xi<\kappa:V_\xi\in z\}\in U_\kappa\}
$$
first at rank $\kappa+1$. These prescriptions do not conflict. Here $b=V_\kappa$ has predecessor set $V_\kappa$, and $b\in u_\kappa$. The latter has rank exactly $\kappa+1$. No set containing $b$ can have smaller rank. Thus $u_\kappa$ is the first outgoing neighbor of $b$.

Use true lookups and true full products in this entire set universe. For each product take the set of all $z\in W_a$ satisfying the arrow test. This set lies in $V_{\lambda+\omega}$ since $W_a$ lies within the power set of a bounded rank segment. Write $P^*(S)$ for all these true values on $S$. For finite $S$ the set of outputs is finite. Also $P^*(S)\subseteq V_\kappa$ whenever $S\subseteq V_\kappa$ and $\kappa$ is an infinite limit cardinal, by the same rank bound.

Take $h=V_\omega$, $X_0=\{0,h,V_\lambda\}$ and start a list of designated bounds with $V_\lambda$. At stage $i$ insert $X_i$ and $P^*(X_i)$ into $X_{i+1}$. Each current designated $b=V_\kappa$ satisfies $M_{n-i}(\kappa)$. Choose $p=V_\xi$, with $M_{n-i-1}(\xi)$ and $\omega<\xi<\kappa$ a limit ordinal, so that
$$
 \max P^*((X_i)_{<b})<p,\qquad
 z\in u_\kappa\ \longleftrightarrow\
 (z\subseteq V_\kappa\ \land\ V_\xi\in z)
 \quad(z\in P^*(X_i\cup V_\xi)).
 \tag{5}
$$
Insert $p,u_\kappa$ and designate $p$ as well. Keep the old designations. Complete the prefix below $h$ and increase it strictly. This adds only finitely many points because each finite rank is finite.

For (5), at each $\eta<\kappa$ impose the desired answer on all $z\in P^*(X_i\cup V_\eta)$. There are fewer than $\kappa$ such questions by inaccessibility and finite arity. Each answer is correct on a measure-one set by definition of $u_\kappa$, automatically so for unsupported $z$. Intersect at each $\eta$, then take the normal diagonal intersection. Limit indices suffice because each product uses only finitely many constants. Finally intersect with the concentration set and a tail for the displayed finite maximum. This argument chooses one row for **the entire set of products using parameters below itself**.

To finish, take three more rounds of true lookup closure after $X_n$ and let $V$ be the resulting finite ordered graph. On restriction the first two rounds are exactly $Y,Z$ by correctness of the retained entries, including the fact of absence. The last round makes all lookups on $Z$ correct. In particular the tail lookup detects $W_a$ correctly at every observed vertex. The true full product for old parameters occurs in the next stage, agrees on $Z$, and is the unique possible full output in $Y$ by the symmetric-difference observation. Thus all $P$ values on subsets of $X_{n-1}$ are their true values. The first outgoing neighbor of each tested designated bound is retained. Equation (5) therefore verifies (2), and the designated bounds survive by backward induction.

## 4. The auxiliary theory used to go back

We first reason in ordinary first-order logic. Vertices are now called sets and $xEy$ is written $x\in y$. The auxiliary assertions are these.

- The linear order starts at $0$, contains $h>0$ with no last point below $h$, and extends membership. Columns are distinct. The lookups have the specifications (L).
- Every full product with parameters exists as a vertex $v$ with
$$
 z\in v\quad\Longleftrightarrow\quad
 z\in W_a\ \land\ f(z)\,\widehat E\,g(z).
 \tag{6}
$$
There are finitely many shapes of this assertion. The readings see only the graph and order.
- A unary predicate $K$ has a designated member $b_*$. Each $b$ in $K$ is above $h$ and has a fixed vertex $u(b)$. For any $d<b$ and four arbitrary vertices $F_1,\ldots,F_4$, some $p$ in $K$ satisfies $d<p<b$, $W_d\subseteq[0,p)$ and
$$
 p\in z\ \longleftrightarrow\ z\in u(b)
$$
whenever $x<p$ and $z\in W_b$ is one of the actual six lookup answers on $(x,F_j)$, for any $j$.

Only the last assertion uses $K$. We do not form the set of points satisfying $K$ or use $K$ in separation. In particular there is no argument from the least such point.

### How one arrow test gives Boolean operations

The vertex $0$ is empty. The order on the vertices is a linear extension of membership. Inside $W_a$, use a missing reading on both sides for the whole region. The first symmetric difference between $z$ and $t$ is missing exactly when $z=t$. Comparing it to a permanently missing reading by $\widehat E$ therefore singles out $t$ if $t\in W_a$. Taking $a=t$ yields every singleton.

For a vertex $s$, let $r_s(z)$ be the first intermediate on the path from $z$ to $\{s\}$. It returns $s$ when $z\in s$ and $\bot$ otherwise. Now whenever $s\ge t$,
$$
 r_s(z)\,\widehat E\,r_t(z)
 \quad\Longleftrightarrow\quad z\notin s\ \land\ z\notin t.
 \tag{7}
$$
The case of two actual outputs is impossible for the arrow by the order. A mixed pair has no arrow. This gives Boolean NOR, including complement when $s=t$. We can consequently take arbitrary finite Boolean combinations on the same $W_a$. Equality and order comparisons do not occur in (6).

Every finite set exists by taking a common bound for its members and combining singleton tests. The interval $I_t=[0,t)$ exists. Indeed, the tail lookup on $(z,\{t\})$ has a first answer exactly when $z\le t$. Test for the missing value, complement inside $W_t$, and remove $\{t\}$. The union of $s$ exists since membership in it is nonemptiness of the path list on $(z,s)$, tested inside $W_s$. Finally every nonempty set has a least member by the first difference with $0$. We obtain power sets just after the next step.

## 5. Why these tests recover bounded separation

Here are details of the encoding, because the absence of an explicit order test or equality test on two outputs could otherwise hide a gap.

Work on an interval $I=I_a$ with $a>0$. We want the truth sets of formulas with all variables in $I$. Give the distinguished input the first slot and subsequent quantifiers fresh slots. Extra fixed parameters in $I$ can instead be supplied as slots constrained to their given values using singleton membership. Choose enough tags $t_i$ and markers $m_i$ above $a$ with no membership between any of them. For example take distinct singletons of distinct two-element sets above $a$.

A field of type $i$ is a set containing $t_i$, no other tag, no marker, and just one low member, where low means in $I$. Make a set $H_i$ of these fields inside some $W_e$ with $e>t_i$. It includes all $\{t_i,x\}$ for $x\in I$. For a column with a required high member, exactly one low member means that its first member belongs to $I$ and its second is present and outside $I$. Read column entries by symmetric difference with $0$. Definedness of any reading is available by comparison with $\bot$ followed by complement. When testing ordinary membership of two readings always require both defined, so the extra loop cannot give a false positive.

Let $w_i(s)$ be the first intermediate from $t_i$ to $s$. Build a set $G_k$ of records for each length $k$ by the following tests on $s$.

1. It contains $m_k$ and contains no tag. For $i\le k$ there is exactly one intermediate from $t_i$ to $s$, lying in $H_i$. Its unique low member is the decoded value of slot $i$.
2. At length one, $s$ has exactly one low member, which must belong to $w_1(s)$.
3. At length $k>1$ there is exactly one intermediate $q$ from $m_{k-1}$ to $s$, with $q\in G_{k-1}$. Require $w_i(s)\in q$ for every $i<k$.

These are Boolean combinations of allowed single comparisons. The last test forces the child's fields to be exactly the parent's fields by uniqueness there. We never compute a nested reading to check the decoded values.

For each $G_k$ use a $W_e$ with $e$ above $a$, the tags, markers, the sets of allowed fields and any preceding record set. This bound suffices for the following witnesses. For each $y\in I$ a first record is $\{m_1,y,\{t_1,y\}\}$. Every $q\in G_{k-1}$ extends by every $y\in I$, using
$$
 \{m_k,q,w_1(q),\ldots,w_{k-1}(q),\{t_k,y\}\}.
$$
No unwanted member contains a tag or marker that would cause a collision. Conversely, any member of $s\in G_k$ that belongs to $G_{k-1}$ must be the designated parent, since it contains $m_{k-1}$. This controls extra contents in records.

**Atoms.** To compare two slot values of $q\in G_k$, form a set of temporary vertices $s$. Require a unique intermediate $q$ from $m_k$ to $s$, with $q\in G_k$. For each involved $l=i,j$, require $w_l(s)$ to exist and belong to $q$. The latter identifies the correct field by uniqueness in $q$. Pick positions among the first two members of $s$, requiring them low and belonging to the respective fields. Denote their values by $x,y$.

- For equality choose the same position twice.
- For $x<y$ choose the first position for $x$ and the second for $y$.
- For $x\in y$ require the ordinary arrow between the two defined readings, allowing any position choices.

A prescribed value can likewise be tested by membership in a fixed singleton. Use a finite disjunction over permitted position choices. If the atom is true there is a witness
$$
 s=\{q,w_i(q),w_j(q),x,y\}.
$$
The other entries are high. Take the region bound above $a,G_k$ and the relevant field sets. Conversely all successful vertices recover true values, and any member in $G_k$ of such a vertex is its actual designated parent. Thus intersecting the union of these vertices with $G_k$ gives exactly the required records.

**Quantification.** Proceed by induction on formulas, using Boolean operations on $G_k$. For an existential with successful extensions $H\subseteq G_{k+1}$ take $G_k\cap\bigcup H$. The two facts about extensions prove this projection exact. At length one project to $I$ in the same fashion. All operations on sets bounded by $G_k$ can use $W_{G_k}$.

This proves separation for formulas over any set-bounded domain in the language of membership and order. Enclose the initial parameters and ambient set in a larger interval. All further membership-bounded quantifiers stay inside it. In particular form $\mathcal P(s)$ by separating the $z$ with $\forall t\in z\,(t\in s)$ out of $W_s$. Products and graphs between given sets now exist by the usual bounded definitions using iterated power sets. None of the separation arguments used an unbounded Collection axiom.

## 6. The two paths that recover a measure

Fix $b\in K$, put $B=I_b$ and form $U=\{A\in\mathcal P(B):A\in u(b)\}$. Fixed questions are available by supplying $F_j=\{A_j\}$ and taking the first symmetric difference on $(0,F_j)$. Thus any three subsets of $B$ have their answers reproduced at a single $p$ above any given $d<b$. Testing the whole set, complements and intersections gives an ultrafilter. Bounded sets are small.

Let $f$ be regressive on $A\in U$. Form, by bounded separation on $\mathcal P(B)$,
$$
 F=\{Z_x:x\in B\},\qquad
 Z_x=\{x\}\cup\{t\in A:f(t)=x\}.
$$
The only possible intermediates from $x$ to $F$ are $Z_x$ and, if $x\in A$, $Z_{f(x)}$. Supply $\{A\}$ and $F$ to the same application of the last assertion of §4. Then $p\in A$. At $x=f(p)<p$ one of the two path answers is $Z_x$, so $p\in Z_x$ gives $Z_x\in U$. Removing the singleton leaves a large fibre. This proves normality in its regressive-function form.

Two consequences will be useful.

- **No unbounded map from a shorter interval.** A function from a subset of $I_a$ to $B$, for $a<b$, has bounded range. Otherwise, on the tail above $a$ send each $t$ to the least index whose image is at least $t$. The graph is a bounded separation on a product. This is regressive with all fibres bounded, a contradiction.
- **Closure below $b$.** For any $a<b$ a copy with $d=a$ gives $W_a\subseteq I_p$ for some $p<b$. Consequently $W_a\subseteq B$. In fact every set $s$ with $C(s)\subseteq I_a$ lies below $b$ since $s\in W_a$. Applying this once more with bound $p$ puts the vertex naming $W_a$ below $b$ too.

Call the elements of $K$ marks. Apply these facts to the distinguished mark, and write $B_*=I_{b_*}$. We claim that the structure on $B_*$ with the restricted membership and order satisfies ZFC.

It is transitive since membership points upward. Extensionality follows, and closure just proved supplies Pairing, Union and Power Set there. In particular any subset of an old set in $B_*$ belongs to $B_*$, and its power set is bounded by the corresponding $W_a$. Every formula relativized to $B_*$ has set-bounded quantifiers in the ambient theory, giving full Separation inside $B_*$. For Collection let $a\in B_*$ and assume that for each $x\in a$ there is a $y\in B_*$ satisfying a given relativized formula. Bounded separation forms the graph of the least such $y$ in $a\times B_*$. Its domain lies in $I_a$. By the first consequence its range is bounded in $B_*$, so the range, which exists by separation on $B_*$, itself belongs to $B_*$. This proves Collection for every formula, including formulas using the order.

The least-member property gives Foundation, and the well-order of any set gives Choice. The interval $J=I_h$ belongs to $B_*$, has a first member and has no last member. Infinity follows, for example by collapsing this well-order to a nonzero limit ordinal using Replacement. The usual recursion on a set well-order here needs no prior Infinity. Alternatively, separate the least subset of $J$ containing $0$ and closed under immediate successor. The resulting successor chain supports recursion by the usual least-counterexample argument and Replacement collects its finite ordinals. This finishes the claim.

## 7. Reusing the row

For any $b\in K$ with $b<b_*$, the set $I_b$ and its full power set $W_b$ belong to $B_*$. The restricted $U$ belongs there as well, even if the vertex $u(b)$ does not. Indeed $U\subseteq W_b$, and all subsets of an element of $B_*$ are in $B_*$. The preceding normality and ultrafilter conclusions hold in $B_*$ since its functions and sets are covered by the ambient argument. There is no need to refer to the marking predicate inside $B_*$.

In ZFC, on transferring to the order type $\kappa$ of $I_b$, normality gives a measure on a measurable cardinal. For clarity, any function into a smaller ordinal is regressive on a tail and so is constant on a large set. This rules out an injection into a smaller ordinal and any covering by fewer than $\kappa$ small sets. The order has no last point. On $\omega$ the predecessor function on positive integers violates normality, so the cardinal is uncountable.

For each fixed positive $r$ prove externally in the auxiliary theory that every mark with $b<b_*$ gives
$$
 B_*\models M_r(\operatorname{otp}(I_b)).
$$
For the induction step from $r$ to $r+1$, use Separation inside $B_*$ to form
$$
 Z=\{t<b:B_*\models M_r(\operatorname{otp}(I_t))\}.
$$
This notation abbreviates the particular relativized formula. There is no satisfaction predicate in the argument. Supply $\{Z\}$ as a family to the mark at $b$. The returned $p$ is itself marked, so $p\in Z$ by the induction hypothesis. Agreement puts $Z$ in $U$. Since the index of $t$ in $I_b$ is exactly the order type of $I_t$, this is the required concentration. The base case is normal measurability just proved.

There is a mark strictly below $b_*$ by applying the axiom once to the distinguished mark. Thus the structure on $B_*$ gives each axiom of $T_{\rm fin}$. The passage from $r$ to $r+1$ is a construction of proofs for separate numerals. It does not quantify over all $r$ inside $B_*$.

## 8. Arithmetic soundness

Here are details on the passage from finite graphs to proofs. Mere existence of an infinite model by compactness would give much less control over the arithmetic.

**The upper direction.** The rank construction in §3 is one argument over sets in ZFC, uniform in the finite height and a witness to $M_n$. From a numeral $n$ we can generate the $T_{\rm fin}$ proof using its $n$th extra axiom. The assertion of a finite witness at that numeral is $\Sigma^0_1$. Uniform reflection supplies these witnesses.

**A finite universal theory.** Take the assertions of §4 and add witness functions. For the six lookup entries use total functions with definedness bits, filling missing values with zero and implementing the extra loop of $\widehat E$ with the bits. Specify eligibility of entries and require any other eligible point to follow the second. With just one entry require all eligible points to equal it, and with none require ineligibility everywhere. Require distinct vertices to give a nonempty symmetric difference. These specifications are universal. Give each shape of (6) one output function, with its universal membership check. Use a function choosing a higher point below $h$ for an input below $h$. Use $b_*$ as a constant, a unary function for $u$, and a function choosing $p$ from $b,d,F_1,\ldots,F_4$. The remaining tests on $x$ and on the members of $W_d$ are universal. Call this theory $U$.

**Finite instances of these axioms.** Given a passing graph, use it literally, including the six reads and their bits. Interpret $K$ as the set of $b$ which belong to $R_i$ at the first stage $i$ in which $b$ occurs. Use any $b_*\in R_0$. The following checks are essential.

- A point in $K$ stays in every later $R_i$. Any $p$ chosen in (2) is new, by (4) and the strict threshold. So $p$ belongs to $K$ from its first appearance.
- For $b\in K$ already present at stage $i<n$, take $u(b)$ to be its first outgoing neighbor in $Y$. Formula (2) puts this same neighbor in $X_{i+1}$, independently of the stage of the witness.
- For the function choosing $p$, take the first stage $i$ containing the input tuple, and take a successful answer there. The threshold gives $W_d\cap Z\subseteq[0,p)$. For any $x\in X_{n-1}$ below $p$, every actual lookup output on $(x,F_j)$ is in $P(X_i\cup (X_{n-1})_{<p})$ by (4). Thus agreement holds on those outputs whenever supported. This includes $x$ which arrive much later than the choice of $p$.
- Full-product functions are independent of the stage and covered by rule 1. Equation (6) holds on all $z\in Z$ for the indicated inputs. Actual lookups land by the next stage by (4). Prefix growth gives the larger-point function. Use zero for inapplicable witness functions and extend functions arbitrarily when the required input stage is unavailable.

Consequently each function sends inputs in $X_i$ into $X_{i+1}$ for $i<n$, and each universal matrix holds on assignments from $X_{n-1}$. In particular the order of choices of successful rows need not be encoded by a new predicate in the finite problem.

The arguments of §§4–7 give proof transformations on individual axiom instances. The record construction is an induction on a formula, using finitely many applications of (6) at each construction step. Universal closure, substitution, relativization to $B_*$ and the passage from the formula for $M_r$ to the next such formula are syntactic operations implementable by primitive recursion. Defined set operations can be expanded in ordinary first-order deductions. Thus the translation applies to a coded proof of a particular arithmetic halt.

**The form of the target.** For a proof of a particular machine halt, the translated proof in $U$ gives an existential assertion with a matrix bounded entirely by points below $h$. More explicitly, take leading witnesses for a last time $T<h$, a value bound $K<h$, the control-state sets, the register histories, and any input constants needed. Use the actual order on $J=I_h$ to represent numbers starting at $0$. Each history is a set of ordered pairs. Pairing can be written as terms using the singleton construction and Boolean operations of §4 with a common bound for the two inputs. The larger input itself is an adequate bound since $W_a$ includes $a$. A case split or a maximum function suffices. Thus entry and state tests in the matrix are quantifier-free. Check existence and uniqueness of values and states, the initial configuration, the consecutive-step equations and the final state by quantifying only over $[0,T]$ and $[0,K]$. Consecutiveness within an interval is itself a bounded test. Input numerals can be given by a bounded chain of successors. Require $T,K<h$ before these checks. ZFC proves the implication from the usual halt to this assertion on any well-ordered set with a first point and no last point, by embedding the finite calculation into its first successive points. Apply this in $B_*$. No assumption that $J$ has order type exactly $\omega$ is used.

**Why a finite graph reads the proof correctly.** Use a cut-free one-sided first-order proof of the sequent consisting of the negated universal axioms and the target. Equality can be treated by finite universal congruence axioms. First-order cut elimination here is the ordinary finitary procedure [3]. For arithmetization, one may eliminate a maximal cut rank at a time by the usual reduction on the heights of the premise derivations, using contraction in the multicut reduction or using set sequents. The ordinary first-order height bounds obtained by iterating exponential bounds over cut ranks, together with finite term substitutions, give a procedure provably total in PA. No cut elimination in set theory is being invoked.

Use initial sequents with complementary literals and no nonlogical axioms left in the calculus. Let $H$ be the height of the resulting derivation and $l$ exceed every term depth, including those in the expanded matrix. Take $n>(H+5)(l+5)$. Suppose the machine never halts. We can descend a path of false sequents in a passing graph. Start with values in $X_0$. Each inference may advance the stage by $l+2$. Quantifier-free connectives and initial sequents use the actual graph interpretation. For a negated universal axiom, each successive existential instantiation by a proof term remains false in the sense that its completed instance must be false. Indeed all arguments arrive early enough for the universal-instance check above. For the target, any completed leading witness tuple with the two bounds below $h$ gives **actual finite intervals already present at the stage of the bounds**. If the bounded matrix held it would exhibit a genuine run. This uses only the bits of the history tests on those intervals, even if the supplied vertices have other members.

More explicitly, use negation normal form. Keep residual leading existentials of a negated axiom with the promise just described, and residual leading existentials of the target with the promise of no accepting history. Instantiating either with an available term preserves the promise. After the leading existentials, evaluate bounded formulas literally. When a bound is invalid choose the false bound conjunct. When a bounded universal is false choose a counterexample inside the actual prefix, already available, as the eigenvariable. Bounded existentials are ordinary guarded existentials. A term outside the guard gives a false guard conjunct. For disjunction keep both false disjuncts and for conjunction choose a false conjunct. Context formulas are retained or discarded as required by the rules. This gives the stated path down to an impossible false initial sequent.

The descent, the interval check and the proof transformations operate on finite codes and admit induction in PA. This is my argument for uniform reflection. The most useful further formal audit would implement this last proof translation and its witness bounds. The finite computation in §10 does not verify the proof transformation.

## 9. A limitation that can be proved

Could the second rule already force enough full products? Consider dropping only the failure penalty in rule 1. Define $P^-(S)$ to contain **all existing** full products on $S$, skipping missing minima. Still demand $P^-(X_i)\subseteq X_{i+1}$ and use $P^-$ in both places in (2). Both partial matches in (2) are still mandatory.

**Claim.** ZFC proves that this relaxed problem succeeds at every height. Even the demand to close under, and test on, every available output does not recover totality. If ZFC is consistent the relaxed statement cannot imply the claimed reflection over PA.

### A graph of cuts and singletons

Use pairs of consecutive points $c_\alpha<s_\alpha$, in increasing blocks indexed by ordinals $\alpha<\omega^{n+2}+\omega$. Use $0=c_0$, $h=c_\omega$, and give the points these columns:
$$
 C(c_\alpha)=[0,c_\alpha),\qquad C(s_\alpha)=\{c_\alpha\}.
$$
All columns are distinct. The first outgoing neighbor of $c_\alpha$ is $s_\alpha$. For every point $a$, $W_a=[0,a]$. For instance if $a=s_\alpha$, every later cut contains it and every later singleton contains a later cut. The column $\{s_0\}$ is missing.

Start with $X_0=\{0,h,c_{\omega^{n+2}}\}$ and designate the last point. All designated bounds are cuts $b=c_\gamma$, with $\gamma$ a nonzero multiple of $\omega^{n-i+1}$ at stage $i$. For each such $b$ pick $p=c_\beta<b$ strictly above the old points below $b$, with $\beta$ a positive multiple of $\omega^{n-i}$. Such indices are cofinal below $\gamma$. In particular both indices are limits. Insert $p,s_\gamma$ at the next stage, designate $p$ and keep all old designations.

We need to arrange two facts. First, ordinary products on old parameters must return on time if they exist in the final graph. Second, the enlarged observation in (2) must not see anything strictly between $p$ and $b$.

### Timely products, including detection of missing ones

At each stage compute every ordinary target on old parameters in the whole ordinal graph, using (1) on the whole domain. Each is bounded by its parameter $a$ since $W_a=[0,a]$. If the target has a column, insert its vertex in the next stage. If it has no column, insert a finite set of positions proving that no column can match its trace.

To see that these latter positions exist, a non-initial target has an omitted point followed by an included point. These two exclude all cuts. A second included point, or the fact that the only included point is a non-cut, also excludes all singleton columns. An initial target with a first omitted point $c_\delta$ is represented by that cut. If the first omitted point is $s_\delta$, use the included $c_\delta$ and omitted $s_\delta$ to exclude cuts. If the target has at least two members include one more member to exclude singletons. The one-member case here is represented by $s_0$. The entire domain cannot be a target since it has no last point and each target is bounded.

Choose each $p$ high enough to exceed all true represented outputs using just the old constants below its $b$. This is possible. A nonempty target bounded by $a<b$ can be represented by a singleton only at the block of its element and by a cut only up to the next block after the block of $a$. All such indices lie below the limit $\gamma$. The empty target is represented by $0$.

Complete and lengthen the prefix through the successive stages, and take three rounds of true lookup closure after $X_n$, as in §3. The reads and $W_a$ tests on $Z$ are correct. Every old target which was absent has retained witnesses against every candidate. Every represented one has its unique representative among the old or next-stage vertices. This proves the ordinary rule and the strict threshold for the relaxed version.

### No newly tested position in the gap

Fix the choice of $p=c_\beta$ for $b=c_\gamma$ at stage $i$. Put $T=X_i\cup (X_{n-1})_{<p}$. Each constant in $T$ lies below $p$ or at least $b$. We claim
$$
 P^-(T)\cap(p,b)=\varnothing .
 \tag{8}
$$
This is the part where even products formed using late parameters must be handled.

Consider the evaluation of any target on $T$ at a cut $z=c_\tau$ with $\beta\le\tau<\gamma$. All the following calculations are for cuts that occur among the observation positions $Z$. The value of the target is **constant** across these cuts. Here are the details.

- A lookup on two constants gives only outputs below $p$ or at least $b$. For two cut columns the difference is an interval, and for a singleton column only its own cut is involved. A path or interval starting below $p$ and bounded by a cut at least $b$ already has its first two answers below $p$, since $\beta$ is a limit.
- For the varying cut $z$ and a low constant, all actual answers are fixed low points. For instance the difference of a low cut and $z$ starts at that low cut, and the first paths into $z$ from a low point have intermediates below $p$.
- With a high cut as the other argument, the difference starts with $c_\tau,s_\tau$. The tail from $z$ into that cut also starts with $c_\tau,s_\tau$. The first intermediates from $z$ into the high cut are $s_\tau,c_{\tau+1}$. The reverse tail and reverse path are empty. Here $\tau+1<\gamma$.
- With a high singleton as the other argument, the only new answers are fixed high or fixed low points, since its single member is a cut at least $b$. The lookups on $(z,z)$ have no entries.

Thus every reading is fixed outside the gap, missing, or is one of $c_\tau,s_\tau,c_{\tau+1}$. Their mutual arrow pattern, and their arrows to and from each fixed outside point, are independent of $\tau$. The support condition $z\in W_a$ is likewise constant. This proves the assertion about the target.

A candidate $v=c_\delta$ strictly between $p$ and $b$ has a column containing $p$ but omitting $v$. Both are observed cuts, contradicting constancy. A candidate $v=s_\delta$ in that gap has the sole member $c_\delta$, which is observed by the symmetric difference of $v$ with zero. There is a different observed cut in $[p,b)$ because $p$ and $c_{\beta+1}$ are both observed, the latter by the second intermediate from $p$ to $b$. Constancy again fails. This proves (8).

Finally $b$ itself is tested by (4), which still holds for $P^-$ because the indicated products exist. The singleton match in (2) is $s_\gamma$. On the enlarged observation set, positions at most $p$ receive zero, $b$ receives one, and positions above $b$ receive zero by the support condition. By (8) there are no other positions to check. The first match therefore stays $s_\gamma$, and all designated bounds survive.

This proves the claim in ZFC by a uniform construction on set-sized ordinals. For the strict comparison, reflection for $T_{\rm fin}$ implies consistency of ZFC. If PA proved that implication from the relaxed problem, ZFC would prove its own consistency. The counterexample isolates a genuine requirement of this particular search for a simpler principle.

## 10. Computational check and assessment

The companion program is **first_matches.py**. It constructs a height-one example on 291 vertices and checks both finite rules. Set $X_0=\{0,2,17\}$, $X_1=V$, $h=2$. Vertices are numbered from zero. Encoding columns as bitsets, the first sixteen columns are the numbers $0,1,3,2,4,5,\ldots,15$. The next two are $2^{16}-1$ and $2^{16}$. The program fills in the remaining columns and verifies the graph from scratch.

The sole successful transition from the starting bound has $b=17$, $p=16$. The threshold is 15. There are 228 positions in the expanded test.

| Graph | First match at position 17 alone | First match on the enlarged test | Ordinary products all present |
|---|---:|---:|---|
| Original | 90 | 90 | Yes |
| Exchange the columns at 90 and 91 | 90 | 91 | Yes |

The first disagreement is at position 86. This example checks that ordinary product existence does not automatically give the desired stability even at height one. It does not verify any induction over heights. Section 9 addresses the other direction. The program also checks the relaxed rule directly on two finite block graphs. At height two the stage sizes are 3, 11 and 66. At height three they are 3, 11, 25 and 122. The starting bound survives in both, with some full products missing.

**Assessment.** Both ordinary column formation and the test of a proposed row now use exactly (1). The observation set in (2) is generated by (1) too. The separate choice of an ultrafilter vertex has disappeared. The mathematical price is that the ordinary products must be total where requested. The distinction between finding full matches and keeping the earliest partial match is substantive, as §9 and the finite example show. The overall statement still searches over ordered graphs. There is no uniqueness theorem determining a graph at each size. A promising next reduction would derive enough full matches from a more restrictive natural family of inputs, while keeping the order of first matches meaningful.

### References

1. Kameryn J. Williams, [Math 655, Part 1.1, Measurable cardinals](https://juliakw.net/teaching/2019/math655/part1.1.pdf), Theorem 7, Proposition 39 and Lemma 71.
2. Thomas Jech, [Set Theory, Chapter 13, Constructible Sets](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/13-constructible_sets.pdf), Theorem 13.4, for the classical finite-operation approach to bounded separation. Section 5 supplies the particular construction here.
3. Samuel R. Buss, [On Herbrand's Theorem](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/herbrandtheorem/paper.pdf), on first-order proof extraction by cut elimination.

The graph construction, proposed proof and counterexample are not claims of these references.
