> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/unique-path-copying.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Two positions on a path

*Research draft · December 24, 2026*

A finite ordered graph supplies its own questions for a copying operation. The important observation is that if one adds the index to each fibre of a function, each point occurs in at most **two** of the resulting sets. In a graph, these two sets can be found by taking the first two intermediate vertices of paths of length two. The same operation can read a record of arbitrarily many values without nesting any lookups in a test.

The sharpest version is stated in full at the start of §1. A **single comparison** makes a column. A **unique path** asks a question.

Here is my proposed calibration. Write $T_{\rm fin}$ for ZFC plus a separate axiom for each positive integer $r$ saying that there is a cardinal of Mitchell order at least $r$. Different axioms may use different cardinals. Write $\mathrm{RFN}_1$ for uniform arithmetic $\Sigma^0_1$ reflection, equivalently the correctness of all individual halting claims proved in the theory.

$$
\boxed{\quad\text{Graphs passing at every finite height}\quad
\longleftrightarrow\quad\mathrm{RFN}_1(T_{\rm fin})
\qquad\text{over PA.}\quad}
$$

This is a proposed proof, with the proof-code argument in §8. It has not been mechanically formalized or independently reviewed. The graph construction and reduction are research claims. The background results cited at the end concern measures and logic. I make no claim of priority.

## 1. The sharp finite problem

Use a finite ordered simple graph $V$ with first point $0$. Write $xEy$ for adjacency with $x<y$ and $C(y)=\{z:zEy\}$. Supply

- a vertex $h>0$ and nested sets $\{0,h\}\subseteq X_0\subseteq\cdots\subseteq X_n\subseteq V$,
- marked pairs $(b,u)\in X_n^2$ with $b>h$, at least one pair in $X_0^2$.

Require $X_i\cap[0,h)$ to be strictly growing initial segments of $V$ below $h$, and require distinct columns for points in $X_n$. Write $W_a=\{z:C(z)\subseteq [0,a)\}$. All lookups use the **whole graph**.

For every $i<n$ impose three rules. Here “old” means in $X_i$.

**Retain.** For old $x,F$ keep the first two vertices, or as many as exist, of each of these sets in $X_{i+1}$.

$$
 \{z:xEzEF\},\qquad C(F)\setminus C(x),\qquad C(F)\cap[x,\infty).
$$

The shorthand $xEzEF$ means $xEz$ and $zEF$.

**Compare.** At position $z$ one can read $z$, an old constant, or the first or second entry of any of the following lists in vertex order, with missing entries read as $0$. The parameters $t,F$ are old.

$$
 C(z),\qquad \{w:tEwEz\},\qquad \{w:zEwEF\}.
$$

For every old $a$ and every **single comparison** $A(z)$ between two such readings by $=$, $<$ or $E$, require a $v\in X_{i+1}$ with

$$
 C(v)\cap X_n=\{z\in X_n\cap W_a:A(z)\}.
 \tag{S}
$$

**Copy.** For every old marked pair $(b,u)$ choose a marked pair $(p,v)\in X_{i+1}^2$ with $p<b$. Put $c=\max(X_i\cap[0,b))$. Require $X_n\cap W_c\subseteq C(p)$. For each old $F$ and $x\in X_n$ with $x<p$, if the two-edge path $xEzEF$ is unique and $z\in W_b$, require

$$
 \boxed{\qquad pEz\ \longleftrightarrow\ zEu.\qquad}
 \tag{P}
$$

The lookup in (P) is itself a comparison of a row with a column. Compare row $x$ with the all-zero row at the positions in column $F$. If there is exactly one discrepancy, its position is the next question for $p$. The answer to this new question must copy the bit in column $u$.

The question is whether such graphs exist at every height $n\ge1$. There is no other rule. In particular the choice of $v$ matters through future uses of $(p,v)$. Since $c\in W_c$, one has $c<p<b$ and the copied point is new.

### An auxiliary version for the proof

We first prove the result with a wider selection of tests and questions and a different convention for missing entries. The upper construction will explicitly supply both kinds of columns. Section 9 proves the lower bound for the sharp rules, including the zero convention.

**Read.** For each of the three masks in the display, return the first two positions in the indicated part of column $F$, or as many as exist.

$$
\begin{aligned}
D_+(x,F)&=\{z\in C(F):xEz\}_{\text{first two}},\\
D_-(x,F)&=\{z\in C(F):z\notin C(x)\}_{\text{first two}},\\
D_{\ge}(x,F)&=\{z\in C(F):z\ge x\}_{\text{first two}}.
\end{aligned}
$$

Write $D(x,F)$ for the union of these lists, and $W_a=\{z:D_{\ge}(a,z)=\varnothing\}$. Thus $z\in W_a$ means that its entire column is below $a$. Each read reports the first failures of containment of one column in the zero positions of a row, another column, or an initial segment, respectively.

At every $i<n$ apply the following rules.

1. **Keep the answers.** For $x,F\in X_i$, require $D(x,F)\subseteq X_{i+1}$. The columns of vertices in $X_n$ must be distinct.
2. **Copy a difference.** An expression is $z$, a constant from $X_i$, or either entry of a list whose two arguments are each $z$ or a constant from $X_i$. **No nested reads.** A test compares two expressions by $=$, $<$ or $E$. A comparison with a missing entry is false. For each $a\in X_i$ and any two tests $A,B$, some $v\in X_{i+1}$ must satisfy
$$
 C(v)\cap X_n=\{z\in X_n\cap W_a:A(z)\ \land\ \neg B(z)\}.
 \tag{1}
$$
3. **Copy a row.** For each marked $(b,u)\in X_i^2$ there must be a marked $(p,v)\in X_{i+1}^2$ with $p<b$. Put $c=\max(X_i\cap[0,b))$. Require
$$
 X_n\cap W_c\subseteq C(p),\qquad
 \boxed{\quad pEz\ \longleftrightarrow\ zEu
 \quad\text{for }z\in W_b\cap D(x,F),\ F\in X_i,\ x\in X_n,\ x<p.\quad}
 \tag{2}
$$

In (2) the output $z$ may be in $V$ outside $X_n$. Every successive stage tests all old marks again. The questions consist entirely of read outputs. Even a fixed old question $A$ can be asked once a vertex with column $\{A\}$ is available, by taking the first entry of $D_-(0,\{A\})$.

All the read expressions in (1) have a fixed size bound. For example the two tests together use at most eight leaves. Neither the depth nor the number of slots grows with $n$. The assertion $\forall n\ge1\,\exists G$ passing at height $n$ is arithmetic with a primitive recursive check. Equivalently, the greatest passing height on at most $s$ vertices is unbounded as $s$ grows. The prefix rule bounds that finite search.

## 2. Why two positions

Think of $E$ as membership. Let $f$ be a regressive function on $A\subseteq [0,b)$, so $f(t)<t$ there. Put
$$
 Z_x=\{x\}\cup\{t\in A:f(t)=x\},\qquad F=\{Z_x:x<b\}.
$$
Then $xEzEF$ is possible only for $z=Z_x$ or, if $x\in A$, for $z=Z_{f(x)}$. It follows that
$$
 Z_x\in D_+(x,F).
$$
The family $F$ is supplied **before** the row is chosen. If $p\in A$ is the returned row, take $x=f(p)$. Then $x<p$, and the rule tests $Z_x$ at this very $x$. Since $p\in Z_x$, the row declares $Z_x$ large. Removing the singleton will give a large fibre.

The second position has a real purpose in this direct argument. For $A=\{1,2\}$ with $f(1)=0,f(2)=1$, the query $1$ sees both $\{0,1\}$ and $\{1,2\}$. The former can be first. This is a counterexample to the first-position lookup argument, not a separation between the strengths of two principles. Section 9 gives a further reduction for the row test alone.

## 3. Producing the finite graph

For the set-theoretic calculation put $M_0(\alpha)$ always true. Let $M_{j+1}(\kappa)$ say that $\kappa$ is an uncountable cardinal with a normal nonprincipal $\kappa$-complete measure concentrating on $\{\xi<\kappa:M_j(\xi)\}$. For positive finite $j$, $M_j(\kappa)$ says $o(\kappa)\ge j$. This follows by induction from the ultrapower formula for the rank of a normal measure in the Mitchell order [1, Lemma 71].

Assume $M_n(\lambda)$. Work externally on the set $V_{\lambda+\omega}$, ordered first by rank and with $V_\alpha$ first at each rank $\alpha$. Use membership for $E$, the empty set for $0$, and $V_\omega$ for $h$. Thus $[0,V_\alpha)=V_\alpha$. True read lists are defined by the same first-two rule on this well-order. Every true set in (1) or (S) exists in this universe. In fact if $a$ has rank $\gamma$, then $W_a$ is contained in $\mathcal P(V_{\gamma+1})$. There is room for the indicated subset and any fixed finite number of further operations.

Start with $0,h$ and the mark $(V_\lambda,u)$, where for a witnessing normal measure $U$ on $\lambda$ we use
$$
 u=\{z\subseteq V_\lambda:\{\xi<\lambda:V_\xi\in z\}\in U\}.
$$
At stage $i$, keep all old points and marks. Add the true read outputs, all true difference columns (1) and all true single-comparison columns (S) from $X_i$ to $X_{i+1}$, evaluating missing entries according to the respective conventions. There are finitely many. For each old mark $(V_\kappa,u)$ we have a witnessing measure $U$ for at least $n-i$ remaining levels. Choose $p=V_\xi$ with $\omega<\xi<\kappa$, satisfying $M_{n-i-1}(\xi)$ and (2) for all true questions from $F\in X_i$ and $x\in V_\xi$. Add $p$ and mark it with a transferred witnessing measure as above, or use $v=0$ at the last step.

Here is the simultaneous choice. For every fixed $x\in V_\kappa$ there are finitely many read answers. For each $z\subseteq V_\kappa$ among them, the desired equivalence $V_\xi\in z\leftrightarrow z\in u$ holds on a $U$-large set of indices. At each $\eta<\kappa$ intersect for all $x\in V_\eta$. Measurability gives $|V_\eta|<\kappa$. Normality gives the diagonal intersection, which we restrict to limit indices. This covers every $x\in V_\xi$ at the chosen $\xi$. Intersect also with the required concentration set and a tail high enough for $W_c\subseteq V_\xi$, possible by the rank bound above. This is the only diagonal choice. All new marks are born with a new first coordinate since $c<p<b$.

Fill the prefix below $h$ and lengthen it at each stage. This costs finitely many points since each finite rank is finite. After $X_n$ take two further finite rounds adjoining all true reads on the preceding set. Use the last set as $V$ and restrict the graph to it.

A true first or second answer already retained is unchanged on restriction. Thus all reads on $X_n$ are correct, including missing entries. The $W$ tests on $X_n$ are correct. Distinct columns there have a difference witnessed by a minus read. For the questions in (2) the answer may occur in the first extra round, so the second extra round makes its $W_b$ test correct as well. This proves the finite assertion at height $n$.

## 4. An auxiliary theory for the reverse direction

This section and the next three are ordinary first-order arguments. The auxiliary theory has vertices, $E$, $<$, $0,h$, the read operations and a predicate $L(b,u)$ for marks. We use membership notation throughout. We need just the following assertions.

- The order is linear with minimum $0$, membership points upward, and columns are distinct. There is no last point below $h>0$. The reads give the first two positions as specified, including definedness.
- For any parameters, (1) holds on the entire domain. The tests in (1) use only the graph and reads. They have **no access to marks**.
- There is a designated marked pair $(b_*,u_*)$, and marks satisfy $h<b$. For any mark $(b,u)$, any $d<b$ and any four vertices $F_1,\ldots,F_4$, there is a mark $(p,v)$ with $p<b$, $W_d\subseteq C(p)$, and the boxed test in (2) for those four $F$ and every $x<p$.

These assertions have a finite universal presentation after adding witness functions, as detailed in §8. The auxiliary theory never asserts that $L$ forms a set. In particular there is no least-mark argument. Only the underlying order on sets available in the graph will be proved well-ordered.

### Elementary set operations

The point $0$ is empty. Inside any $W_a$, arbitrary finite Boolean combinations of the tests have columns. Use $z=z$ and $z<z$ as the constant tests. After producing a vertex $v$ use the single test $zEv$ again with the same bound. Relative difference with the full domain gives complement, and relative difference with a complement gives intersection.

We have $z\le a\Rightarrow z\in W_a$. Hence any two points have an unordered pair by two equality tests with the larger point as bound. Singletons give arbitrarily high points. Every interval $I_a=[0,a)$ and every $W_a$ is a set. The power set of $s$ is given inside $W_s$ by emptiness of $D_-(s,z)$. Its union $\bigcup s$ is given there by nonemptiness of $D_+(z,s)$. Also $m(s)$, the first entry of $D_-(0,s)$, is the least member of any nonempty set. In particular the order has a minimum on each nonempty set. We still need separation by formulas on sets, which is the substance of the next section.

## 5. Bounded separation without nested reads

We show that on any interval $I=[0,a)$, the subsets defined by arbitrary first-order formulas with quantification restricted to $I$ have columns. Fixed parameters are allowed. This also gives separation on any set for formulas with set-bounded quantifiers in the graph language. Place the starting parameters and the set inside a larger interval. Traversing a membership edge downwards stays in that interval. The conclusion concerns formulas of $E,<,=$, without marks or new witness functions.

Use a distinguished input and rename bound variables as fresh slots in order of introduction along each branch. Take enough different tags $t_1,\ldots,t_l$ and markers $m_1,\ldots,m_l$ above $a$, with no membership between any of them. For example take distinct singletons of points strictly above $a$ chosen so their contents are doubletons of distinct points. No such doubleton is itself a singleton.

### Fields and records

For each $i$ make a set $H_i$ of possible fields $w$. Choose $e_i>t_i$, work in $W_{e_i}$ and require $w$ to contain $t_i$, no other tag, no marker and exactly one member below $a$. The last check just says that the first entry of $D_-(0,w)$ is below $a$ and the second is absent or at least $a$. These are allowed Boolean combinations. Every $\{t_i,y\}$ with $y\in I$ qualifies since both members are strictly below $e_i$.

For every record $s$, write $w_i(s)$ for the first entry of $D_+(t_i,s)$. We form sets $G_k$ of valid records with $k$ slots, by the following tests.

1. Require $m_k\in s$ and no $t_j\in s$. For $i\le k$ require that $D_+(t_i,s)$ have exactly one entry and $w_i(s)\in H_i$.
2. At $k=1$ require that $s$ have just one member below $a$, by the same two-entry check as for fields. Require this member to belong to $w_1(s)$.
3. At $k>1$ require $D_+(m_{k-1},s)$ to have exactly one entry $q$, require $q\in G_{k-1}$, and impose
$$
 w_i(s)\in q\qquad(i<k).
$$
Each of these comparisons is flat. In the last line both sides take exactly one read. By uniqueness of the tag in the parent record, this forces $w_i(s)=w_i(q)$.

Interpret the value in slot $i$ as the unique member below $a$ of $w_i(s)$. This description of the value is used in the proof. Computing it by a nested read is never required of a test.

Choose each $G_k$ inside a sufficiently large $W_{a_k}$. Earlier records are bounded by the vertex $G_{k-1}$ and all allowed fields are bounded by their $H_i$. Thus take $a_k$ above these bounds, $a$, and all markers and tags. The following finite sets exist by Boolean and equality tests.

- For every $y\in I$ the set $\{m_1,y,\{t_1,y\}\}$ is a first record.
- For every $q\in G_{k-1}$ and $y\in I$ a valid extension is
$$
 \{m_k,q,w_1(q),\ldots,w_{k-1}(q),\{t_k,y\}\}.
$$
The old record contains no tag, the fields contain no markers or foreign tags, and markers do not contain each other or tags. Thus $q$ is the only member containing $m_{k-1}$ and every requested field is unique. Conversely, if $q\in G_{k-1}$ is a member of any $s\in G_k$, then $q$ contains $m_{k-1}$ and the uniqueness check forces it to be the actual parent. This holds even for records with extra contents.

### Comparing two values

For an atom asking whether the values of slots $i,j$ of $q\in G_k$ satisfy $R$, where $R$ is one of $E,<,=$, create a temporary set of vertices $s$. The following are again flat tests on $s$.

- $D_+(m_k,s)$ has exactly one entry $q$ and $q\in G_k$.
- For each slot $l$ involved, $w_l(s)$ exists and $w_l(s)\in q$. This identifies the field by uniqueness in $q$.
- Among the first two members of $s$ choose positions $r,t$ below $a$, allowing the same position twice. Require
$$
 r\in w_i(s),\qquad t\in w_j(s),\qquad r\,R\,t.
$$
The four position choices are a finite disjunction. For comparison to a constant, use just one position and compare to the constant. Constant-only tests are immediate.

Use a bound above $a,G_k$ and the relevant $H_l$. Call the set of successful temporary vertices $P$. The desired subset of $G_k$ is $G_k\cap\bigcup P$. Indeed if $q$ belongs to a successful vertex it must be the unique marked parent, and the two chosen low members have to be the actual field values. Conversely, if the atom is true for $q$ at values $x,y$, take
$$
 s=\{q,w_i(q),w_j(q),x,y\}.
$$
Here $q$ and the fields are above $a$ since they contain high markers or tags. Only $x,y$ can be low, so they occur in the first two positions even when equal. They contain no high tags or markers. The required comparisons all succeed. This construction is the reason a second nested read can be dispensed with.

### Quantifiers

Now form by induction the subset of $G_k$ satisfying each formula on its slots. Use Boolean operations relative to $G_k$. To remove an existential slot with successful extensions $P\subseteq G_{k+1}$, take
$$
 G_k\cap\bigcup P=\{q\in G_k:D_+(q,P)\ne\varnothing\}.
$$
Every extension with the right new value exists, and every membership of a valid record in a successful extension copies its fields. At level one the same projection to $I$ returns the desired set of input values. This proves bounded separation using the fixed local comparisons.

### Some consequences used below

This much set theory allows products and sets of functions between given sets. For example Kuratowski pairs on $A\times B$ lie in $\mathcal P(\mathcal P(A\cup B))$ and their defining test is bounded. All subsets of a given set have a least element when nonempty. The order restricted to any set is therefore a well-order. All subsequent reasoning before obtaining ZFC uses bounded separation and power sets, including when quantifying over a set of possible relations. No unrestricted Collection has been assumed.

## 6. Extracting the measures and Collection

Fix a mark $(b,u)$ and put $B=I_b$. Set $U=\{A\in\mathcal P(B):A\in u\}$. By using the first three families $\{A_1\},\{A_2\},\{A_3\}$ with $x=0$ in the minus read, we get simultaneous agreement on any three given subsets of $B$. Every such copy is above the supplied $d$ since $d\in W_d$. Testing the whole space, complements and intersections shows that $U$ is an ultrafilter. Every subset bounded by some $d<b$ is small, and $B$ has no last member.

Let $f$ be regressive on $A\in U$. Form the family $F$ of §2 by bounded separation on $\mathcal P(B)$, using the graph of $f$. Supply $\{A\}$ and $F$ among the four families. Then $p\in A$, and for $x=f(p)$ the tested $Z_x$ is large. Its singleton tag is small, giving the large fibre. Thus this measure is normal in the regressive-function sense.

Two consequences will be useful.

- **No unbounded map from a shorter interval.** A function from a subset of $I_a$ to $B$, for $a<b$, has bounded range. Otherwise, on the tail above $a$ send each $t$ to the least index whose image is at least $t$. The graph is a bounded separation on a product. This is regressive with all fibres bounded, a contradiction.
- **Closure below $b$.** For any $a<b$ a copy with $d=a$ gives $W_a\subseteq C(p)\subseteq I_p$ for some $p<b$. Consequently $W_a\subseteq B$. In fact every set $s$ with $C(s)\subseteq I_a$ lies below $b$ since $s\in W_a$. Applying this once more with bound $p$ puts the vertex naming $W_a$ below $b$ too.

Apply these facts to the distinguished mark, and write $B_*=I_{b_*}$. We claim that the structure on $B_*$ with the restricted membership and order satisfies ZFC.

It is transitive since membership points upward. Extensionality follows, and closure just proved supplies Pairing, Union and Power Set there. In particular any subset of an old set in $B_*$ belongs to $B_*$, and its power set is bounded by the corresponding $W_a$. Every formula relativized to $B_*$ has set-bounded quantifiers in the ambient theory, giving full Separation inside $B_*$. For Collection let $a\in B_*$ and assume that for each $x\in a$ there is a $y\in B_*$ satisfying a given relativized formula. Bounded separation forms the graph of the least such $y$ in $a\times B_*$. Its domain lies in $I_a$. By the first consequence its range is bounded in $B_*$, so the range, which exists by separation on $B_*$, itself belongs to $B_*$. This proves Collection for every formula, including formulas using the order.

The least-member property gives Foundation, and the well-order of any set gives Choice. The interval $J=I_h$ belongs to $B_*$, has a first member and has no last member. Infinity follows, for example by collapsing this well-order to a nonzero limit ordinal using Replacement. The usual recursion on a set well-order here needs no prior Infinity. Alternatively, separate the least subset of $J$ containing $0$ and closed under immediate successor. The resulting successor chain supports recursion by the usual least-counterexample argument and Replacement collects its finite ordinals. This finishes the claim.

## 7. Reusing the row

For any mark $(b,u)$ with $b<b_*$, the set $I_b$ and its full power set $W_b$ belong to $B_*$. The restricted $U$ belongs there as well, even if the mark's second coordinate $u$ does not. Indeed $U\subseteq W_b$, and all subsets of an element of $B_*$ are in $B_*$. The preceding normality and ultrafilter conclusions hold in $B_*$ since its functions and sets are covered by the ambient argument. There is no need to refer to the marking predicate inside $B_*$.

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

**Universal axioms.** Use a language with two functions per read and a definedness bit for each, filling undefined outputs with $0$ for totality and checking the bits at every use. The universal constraints specify the ordered first and second entries. Require a returned entry to be eligible, the second to follow the first, and any other eligible point to follow the second. If just one is returned it must be the only eligible point, and if none is returned all points are ineligible. The difference reads witness distinctness by requiring at least one of the two directional differences nonempty for distinct inputs. Since $W_a$ is an empty-list test, it is quantifier-free. Give each fixed shape of (1) a function of its displayed bound and old parameters returning the indicated vertex. Its defining membership condition is universal in $z$. Use a function for a larger point below $h$ when the input is below $h$. Give the mark axiom two functions of the mark, $d$, and the four families, choosing $p,v$. The remaining tests in that axiom are universal in the position and in $x$. Use constants for the distinguished mark.

These are finitely many universal axioms $U$. Graphs realize their instances with room to spare on variables from early stages, as follows.

- Interpret the graph and marks literally on $V$. Reads on arguments in $X_i$ land in $X_{i+1}$. Outputs for a missing entry or an inapplicable function use $0$.
- For each eligible function input choose its output using the **first** stage containing all inputs. Thus the output belongs to $X_{i+1}$ whenever all inputs belong to $X_i$, $i<n$. Use (1) for the difference functions. Prefix growth supplies the larger-point function. For the copy functions use the same pair for both outputs, with $c$ the last old point below $b$ at that first stage. Since $d\le c$, $W_d\subseteq W_c$. All four requested families are then old. The test on $x$ holds throughout $X_n$ even when $x$ was absent at the choice stage.
- A function with inputs outside $X_{n-1}$ can be extended arbitrarily where it has no assigned value. Keep the actual graph reads on all of $V$. The universal instances with inputs in $X_{n-1}$ hold by the rules, including cases in which (1) compares positions outside $X_n$. For convenience restrict all proof evaluations to stages several steps earlier.

In taking consequences of $U$, use plain first-order deductions with equality. Witness functions are used only through the stated properties. The proof for each separation instance in §5 is an effective formula induction. Boolean constructions use repeated instances of the fixed axioms, introducing intermediate vertices by their witness functions. The recursion for the two-color variant in §9 uses partial graphs bounded by a power set. The internal ZFC proof in §§6–7 is a translation on individual axiom instances. Proofs for successive $M_r$ are generated by appending a fixed deduction with the previous formula substituted. These operations on proofs, renamings and substitutions can be implemented by primitive recursion. One may prove the set-theoretic lemmas using ordinary existential statements and then generalize over the chosen witnesses.

**The form of the target.** For a proof of a particular machine halt, the translated proof in $U$ gives an existential assertion with a matrix bounded entirely by points below $h$. More explicitly, take leading witnesses for a last time $T<h$, a value bound $K<h$, the control-state sets, the register histories, and any input constants needed. Use the actual order on $J=I_h$ to represent numbers starting at $0$. Each history is a set of ordered pairs. Pairing can be written as terms using (1) for equality tests, relative differences, and a common bound above the two inputs. The larger input itself is an adequate bound since $W_a$ includes $a$. A case split or a maximum function suffices. Thus entry and state tests in the matrix are quantifier-free. Check existence and uniqueness of values and states, the initial configuration, the consecutive-step equations and the final state by quantifying only over $[0,T]$ and $[0,K]$. Consecutiveness within an interval is itself a bounded test. Input numerals can be given by a bounded chain of successors. Require $T,K<h$ before these checks. ZFC proves the implication from the usual halt to this assertion on any well-ordered set with a first point and no last point, by embedding the finite calculation into its first successive points. Apply this in $B_*$. No assumption that $J$ has order type exactly $\omega$ is used.

**Why a finite graph reads the proof correctly.** Use a cut-free one-sided first-order proof of the sequent consisting of the negated universal axioms and the target. Equality can be treated by finite universal congruence axioms. First-order cut elimination here is the ordinary finitary procedure [3]. For arithmetization, one may eliminate a maximal cut rank at a time by the usual reduction on the heights of the premise derivations, using contraction in the multicut reduction or using set sequents. Each rank reduction has an exponential height bound up to fixed changes of convention. Iteration over the initial ranks, together with finite term substitutions, is provably total in PA. No cut elimination in set theory is being invoked.

Let $H$ be the height of the resulting derivation and $l$ exceed every term depth, including those in the expanded matrix. Take $n>(H+5)(l+5)$. Suppose the machine never halts. We can descend a path of false sequents in a passing graph. Start with values in $X_0$. Each inference may advance the stage by $l+2$. Quantifier-free connectives and initial sequents use the actual graph interpretation. For a negated universal axiom, each successive existential instantiation by a proof term remains false in the sense that its completed instance must be false. Indeed all arguments arrive early enough for the universal-instance check above. For the target, any completed leading witness tuple with the two bounds below $h$ gives **actual finite intervals already present at the stage of the bounds**. If the bounded matrix held it would exhibit a genuine run. This uses only the bits of the history tests on those intervals, even if the supplied vertices have other members.

More explicitly, use negation normal form. Keep residual leading existentials of a negated axiom with the promise just described, and residual leading existentials of the target with the promise of no accepting history. Instantiating either with an available term preserves the promise. After the leading existentials, evaluate bounded formulas literally. When a bound is invalid choose the false bound conjunct. When a bounded universal is false choose a counterexample inside the actual prefix, already available, as the eigenvariable. Bounded existentials are ordinary guarded existentials. A term outside the guard gives a false guard conjunct. For disjunction keep both false disjuncts and for conjunction choose a false conjunct. Context formulas are retained or discarded as required by the rules. This gives the stated path down to an impossible false initial sequent.

The descent, the interval check and the proof transformations operate on finite codes and admit induction in PA. This is my argument for uniform reflection. The most useful further formal audit would implement this last proof translation and its witness bounds. The finite selector tests supplied separately do not verify the proof transformation.

## 9. Sharper version. Only unique paths ask questions

In the boxed part of (2) keep just this implication for $F\in X_i$, $x\in X_n$ with $x<p$, and $z\in W_b$.

$$
 \boxed{\qquad
 \text{If }xEzEF\text{ is the unique two-edge path from }x\text{ to }F,
 \quad pEz\ \longleftrightarrow\ zEu.
 \qquad}
 \tag{3}
$$

Here $xEzEF$ means $xEz$ and $zEF$. All the other rules stay as written, including $X_n\cap W_c\subseteq C(p)$. The same calibration follows. The original upper bound applies immediately. In the universal theory the premise is just that the plus list has length one with first output $z$. We need two changes in the lower proof.

**Fixed questions.** Define $U$ to omit the empty set explicitly. For any three nonempty subsets $A_j$ of $B$, choose a point $x_j\in A_j$ and raise $d$ above or equal to all these points while keeping $d<b$. With $F_j=\{A_j\}$ there is a unique path through $A_j$ from $x_j$ to $F_j$. Agreement holds simultaneously, with the empty set correct by definition. This gives the same ultrafilter. A later test on a fixed set that could be empty must either make this choice or first prove nonemptiness. For the concentration test of §7 take **one preliminary child mark** below $b$. Its index is in $Z$ by induction. Now take the singleton family $\{Z\}$ with this index below the next copy, obtaining $Z\in U$.

**Moving question.** Color $B$ with two colors so that $t$ and $f(t)$ have different colors whenever $t\in A$. Recursively put color zero outside $A$ and give $t\in A$ the opposite color from its strictly earlier image. This is bounded recursion. For detail, take all partial solutions on initial segments as a subset of the power set of $B\times 2$, using any two fixed distinct symbols. Two solutions agree on their common domain by the least point of disagreement. Their union is a solution, and a first omitted point would permit an extension. All these tests are bounded.

Intersect $A$ with the large color class to get $A'\in U$. Then $A'$ and $S=f[A']$ are disjoint. Use
$$
 F=\big\{\{x\}\cup\{t\in A':f(t)=x\}:x\in S\big\}.
$$
This family is pairwise disjoint. Ask the fixed question $A'$ and supply $F$ at the same time. The returned $p$ lies in $A'$. Now $x=f(p)<p$ belongs to exactly one member $Z_x$ of $F$. This forces a test on the unique path $x\to Z_x\to F$. Since $p\in Z_x$, agreement makes $Z_x$ large. Removing its singleton gives the required large fibre.

In particular even the stronger demand that the copy handle the **first** path, or both paths, has the same calibration. For the unique version the entire moving question has no tie-breaking or order dependence once the endpoints have been chosen.

### A single comparison suffices for the column rule

Finally replace (1) by (S), simultaneously with the unique-path restriction. In the universal theory keep the ordinary definedness bits for the first-two lists themselves, and use zero-filled entries in the comparison functions. The only lists used in (S) are the bare column and the two orientations of the path query.

The key is that a path with an ordinary source has a **nonzero** middle vertex. Given a set $s$, we can build its singleton by an equality comparison with bound $s$. Write $P_s(z)$ for the zero-filled first intermediate on the path from $z$ to $\{s\}$. Then
$$
 P_s(z)=
 \begin{cases}s& z\in s,\\0&z\notin s.\end{cases}
$$
So $P_s(z)=0$ realizes the complement of $s$ relative to any $W_a$, also when $s=0$. For **distinct** $s,t$ one comparison gives
$$
 \boxed{\qquad P_s(z)=P_t(z)\quad\Longleftrightarrow\quad
 z\notin s\ \land\ z\notin t.\qquad}
$$
For equal inputs use the complement comparison. This is Boolean NOR. Thus any finite Boolean combination of allowed tests over the same $W_a$ has a column by successive applications of (S). This is a derivation in the auxiliary theory. Each application can consume another finite stage when instantiated. A single stage is never assumed closed under arbitrarily many applications.

This recovers the needed parts of §§4–5 as follows.

- Equality and Boolean operations yield the usual finite sets. The bare column gives its least member on nonempty sets. The union test $D_+(z,s)\ne\varnothing$ is just a positive first answer. The earlier use of general $D_-$ to form $\mathcal P(s)$ in §4 can wait until after §5. At that point separate the $z$ with $\forall t\in z\,(t\in s)$ out of $W_s$, which is already a set. Section 5 does not use Power Set.
- Uniqueness of a path is positivity of its first answer and vanishing of the second. For the low-member test on fields and first records, a high tag or marker is required separately. With a high member guaranteed, exactly one low member means the first entry is below $a$ and the second is at least $a$. If $a=0$ no first entry can be below it. So a missing second entry cannot create a false positive.
- In the temporary vertices for an atom, the identified record $q$ and the field $w_i(s)$ are two distinct members, since one contains a tag and the other contains none. The two bare entries therefore exist. The possibility that the real first entry happens to be $0$ causes no ambiguity. Every other comparison in §5 uses an allowed reading from (S) and only its displayed old parameters.

The remaining two retention lists still witness extensionality and failure of the support bound. This completes the proof for the sharp rule.

### A finite example and checks

The companion Python file checks both definitions. For the sharp rule take $h=2$, $X_0=\{0,2,5\}$, $X_1=V$, and marks $(5,0),(4,0)$. Number the points from zero. Encode a column by the sum of $2^j$ over its members $j$. Start the list of columns with
$$
 0,\ 1,\ 3,\ 2,\ 15,\ 16
$$
and append the unused numbers below $32$ in increasing order. These are all subsets of $[0,5)$. Append, in increasing order and without repetitions, the missing columns requested by (S) on this initial graph. They each contain a point at least $5$, so this addition changes none of the old supported regions or the reads needed there. The result has 114 points. The auxiliary rule gives 4,149 by the same procedure with (1).

Changing just the first mark to $(5,2)$ leaves the non-copy conditions intact and fails at the unique path $0\to1\to2$. Indeed $4E1$ is false and $1E2$ is true. The script also checks the two fibre arguments for all 40,320 partial regressive maps on eight points, including both choices of color class. It additionally checks 5,120 instances of the NOR calculation and all 8,192 choices of the contents of a temporary vertex in one small two-field fixture. These are local finite checks. They do not test the unbounded-height assertion or the proof-code argument.

## 10. What was simplified and what remains

The previous construction used a recursively growing description of tuple extensions, a separate operation appending bounded classes to columns, and a formal top copy for Collection. Here a single length-two path can force the exact question needed for normality. Comparing the resulting vertices at fixed depth supplies bounded separation, and regularity of the extracted measure supplies Collection in the first marked interval. The predicate selecting marked pairs is unavailable to the difference operation.

The chief residual assumption is (S). It says that certain bounded comparison results have exact copies as columns, which is a substantial source of set formation. The first-two operation does not by itself prove (S). The finite graph is still sought existentially. There is no canonical table at each size and no argument that the path operation alone forces the marked pairs to exist. Those are genuine differences from the motivating Laver-table problem.

A sharper next problem is to obtain the comparison columns from the same mechanism that supplies a new marked pair. Section 5 eliminates nesting and §9 reduces the rule to one comparison. Reducing just the number of questions in (2) has reached the unique-path rule.

### References

1. Kameryn J. Williams, [Math 655, Part 1.1, Measurable cardinals](https://juliakw.net/teaching/2019/math655/part1.1.pdf), Theorem 7, Proposition 39 and Lemma 71.
2. Thomas Jech, [Set Theory, Chapter 13, Constructible Sets](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/13-constructible_sets.pdf), Theorem 13.4, for the classical finite-operation approach to bounded separation. Section 5 gives the specific record argument needed here.
3. Samuel R. Buss, [On Herbrand's Theorem](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/herbrandtheorem/paper.pdf), for the cut-elimination approach to extracting first-order instances. The graph application here is separate.
