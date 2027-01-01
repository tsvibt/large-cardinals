> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/measure-copying.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Copying a row and reusing its copy

*Research draft · December 24, 2026*

## Claim and scope

In this finite graph problem a row must reproduce a column on a test region. That region depends on the proposed copy itself. The new row must in turn be usable as the bound of another copy. My proposed calibration over PA is as follows. Write $\mathrm{RFN}_1(T)$ for uniform arithmetic $\Sigma^0_1$ reflection for $T$, equivalently correctness of all $T$-proofs of halting of individual deterministic counter machines on specified inputs.

| Extra parameter allowed at an ordinary copy | Proposed strength of existence at every height |
|---|---|
| None | $\mathrm{RFN}_1(\mathsf{ZFC})$ |
| Any point below a fixed mark $h$ | $\mathrm{RFN}_1(\mathsf{ZFC}+\text{a measurable cardinal})$ |
| Any point below the proposed copy $p$ | $\mathrm{RFN}_1(T_{\rm fin})$ |

Here $T_{\rm fin}$ is ZFC with a **separate axiom** for each positive integer $r$ asserting that some cardinal has Mitchell order at least $r$. Different axioms may use different cardinals. The unbounded assertion about all heights is an ordinary arithmetic sentence with a finite search at each proposed size.

The mathematical background on measures is standard. The finite problem, reductions and comparisons are my proposed arguments. I have not formalized them, had them independently reviewed or established novelty. In particular the equivalences include a claim about uniformity on proof codes, addressed in §8. The forward construction and the interpretation of each fixed finite fragment can be assessed separately from that claim.

This continues the earlier ordered-graph experiment. Its new feature is a recursion on copies that recovers repeated concentration of normal measures. The graph still provides substantial machinery for set formation. There is no unique multiplication table or proof here that the same strength survives removal of this machinery.

## 1. Entire finite definition

**Input.** A finite linearly ordered simple graph with least point $0$, and nested subsets
$$
X_0=\{0,h\}\subseteq X_1\subseteq\cdots\subseteq X_{n+2}=V,\qquad h>0,\quad n\ge1.
$$
Through $X_n$ the parts below $h$ are initial segments of $[0,h)$, strictly growing at each step. Write $xEy$ for an edge with $x<y$. Put $C_i(y)=\{x\in X_i:xEy\}$.

**Colours.** For a tuple in $X_j$, its colour at depth zero records its order, equalities and edges. Its depth $d+1$ colour records the depth-zero data and the **set** of depth $d$ colours of all ways to append a point of $X_{j+1}$, now starting at stage $j+1$. Repetitions of points in tuples are allowed. Multiplicities of colours are ignored.

**One operation.** Given $t<n$ and nonempty $A\subseteq X_t$, compute $F_t(A)$ as follows. For each nonempty $S\subseteq A$ and each $1\le d\le n-t$, partition $X_{t+2}$ by the depth $d$ colour of $(S,x)$ starting at $t+2$, listing $S$ in increasing order. For every part $D$ include in the output

1. the least point of $D$,
2. if every $x\in D$ has $C_{t+3}(x)\subseteq[0,\max S]$, then for each $a\in A$ the point $v\in X_{t+1}$ with
$$
C_{t+2}(v)=C_{t+2}(a)\cup D .
$$

Require the columns $C_{t+2}(v)$ for $v\in X_{t+1}$ to be pairwise distinct, every requested $v$ to exist, and
$$
F_t(X_i)\subseteq X_{i+1}\qquad(0\le i\le t<n).
\tag{1}
$$
It suffices to check existence on $A=X_t$, since $F_t$ is monotone in $A$. Also $A\subseteq F_t(A)$ by equality colours.

**Copying.** Adjoin a formal greatest point $\infty$. Allow pairs from $B_i=X_i^2\cup\{(\infty,0)\}$. For a pair $(b,u)\in B_i$ and proposed copy $p\in X_{i+1}$ with $p<b$, let
$$
D_{it}(p)=F_t(X_i)\ \cup\
\bigcup_{x\in X_t,\ x<p} F_t(X_i\cup\{x\})\qquad(i\le t<n).
\tag{2}
$$
For the fixed or empty variant, **only when $b\ne\infty$**, replace $x<p$ by $x<h$ or omit the union, respectively. The moving version always uses (2).

Call $p$ a copy at $i$ if for every such $t$ and $z\in D_{it}(p)$,
$$
\boxed{\qquad zEp\ \longleftrightarrow\ z<b,\qquad
zEu\ \longleftrightarrow\big(pEz\ \land\ C_{t+2}(z)\subseteq[0,b)\big).\qquad}
\tag{3}
$$
Thus all tested points below $b$ must be below and adjacent to $p$. On columns supported below $b$, the row of $p$ must reproduce the column of $u$. For the formal top the first test ensures the second automatically.

**Backward recursion.** Start with $R_n=B_n$. For $i=n-1,\ldots,0$ put
$$
R_i=\{(b,u)\in B_i\cap R_{i+1}:
  \text{some }(p,v)\in R_{i+1}\text{ has }p<b\text{ and }p\text{ is a copy at }i\}.
\tag{4}
$$
Pass if $(\infty,0)\in R_0$. The question is whether a passing graph exists for every $n$.

In (4) the old pair has to remain available too. In particular the same $u$ must be reproducible later, when the test has more parameters. The new $p$ becomes a bound for a further application of precisely the same test. There is no input describing which copies to use.

**A finite statistic.** Let $L(s)$ be the greatest passing height on at most $s$ vertices, or zero. Strict growth below $h$ bounds the heights to search by $s$. Thus $L$ is computable by bounded finite searches, and the assertion is that $L$ is unbounded. Dropping the last stage restricts the available depths, leaving retained colours unchanged. The output sets only shrink, so by backward induction any passing diagram of height $n>1$ restricts to one of height $n-1$.

The supplied Python checker uses the definition directly. In its example the stages are $X_0=\{0,2\}$, $X_1=X_2=\{0,1,2,4,5,6,7,8,9,10\}$, and $X_3=\{0,\ldots,11\}$. The first nine columns, from point 0 through point 8, are
$
\varnothing,\ \{0\},\ \{0,1\},\ \{0,1,2\},\ \{1,3\},\ \{2,3\},\ \{0,2,3\},\ \{1,2,3\},\ \{0,1,2,3\}.
$
Each remaining point is adjacent to all its predecessors. At this height of one the sole top copy is 10. Deleting the edge $4E10$ preserves the preliminary checks but kills the copy. This small example does not exercise long recursion.

## 2. The source of the two equations

Use the following equivalent presentation of finite Mitchell order. Set $M_0(\alpha)$ always true. For positive levels let $M_{r+1}(\kappa)$ say that $\kappa$ is an uncountable cardinal with a normal nonprincipal measure concentrating on
$$
\{\xi<\kappa:M_r(\xi)\}.
$$
Measures here are complete for intersections of fewer than $\kappa$ sets. By the usual ultrapower computation, the rank of a normal measure $U$ in the Mitchell order is $[\,\xi\mapsto o(\xi)\,]_U$ [1, Lemma 71]. Equivalently, the normal measures at $\kappa$ in the ultrapower are precisely those below $U$. Therefore $M_r(\kappa)$ means $o(\kappa)\ge r$ for $r>0$.

In a set universe ordered first by rank, arrange that $V_\alpha$ is the very first set of rank $\alpha$. Then the predecessors of $V_\alpha$ are exactly its elements. Take $b=V_\kappa$ and transfer the measure along $\xi\mapsto V_\xi$ to an ultrafilter $u$ on $b$. For every set $z$,
$$
z\in u\quad\Longleftrightarrow\quad z\subseteq b\text{ and }
\{\xi<\kappa:V_\xi\in z\}\in U .
$$
For almost every $\xi$, the single point $p=V_\xi$ answers this particular question correctly. If $z$ precedes $b$, almost every such $p$ also contains $z$. These are exactly the two sides of (3).

For each fixed extra parameter $x\in V_\kappa$, finitely many questions present no difficulty. Normality allows correctness for **all** $x\in V_\xi$ simultaneously at the very index $\xi$ selected. At each $\eta<\kappa$ first intersect over $x\in V_\eta$, using $|V_\eta|<\kappa$. Take the diagonal intersection over $\eta$ and restrict to limit indices. To repeat the operation, intersect once more with the set of $\xi$ satisfying $M_r(\xi)$. This is the step that spends one level of Mitchell order.

### A cleaner infinite formulation

There is a way to see the mathematical core without any graph coding, reference to ranks, or assumption that a given function preserves Boolean operations. For a class $Y$ of ordinals define $D(Y)$ as follows. An infinite limit ordinal $\lambda$ belongs to $D(Y)$ if there is **one** binary-valued function $u$ on binary columns of length $\lambda$ such that every $\lambda$-by-$\lambda$ binary matrix $A$ has arbitrarily large $p\in Y\cap\lambda$ with
$
\boxed{\qquad A(p,x)=u(A(-,x))\qquad(x<p).\qquad}
$
So one common evaluation of the columns always reproduces the beginning of an actual row. The row itself determines how long the agreement must last.

**Claim.** $D(Y)$ consists exactly of the cardinals carrying a normal measure that contains $Y\cap\lambda$. Consequently, starting with all ordinals, the $r$th iterate picks out precisely those of Mitchell order at least $r$, for positive finite $r$.

Identify columns with subsets. Let $U$ be the family with output one. By putting any finite list first in a matrix and obtaining a sufficiently late row, every finite collection of answers is simultaneously given by membership at a single point. Thus $U$ is an ultrafilter. Bounded sets are small, and the column $Y\cap\lambda$ is large. To see normality suppose $f$ is regressive on $B\in U$ with every fibre small. In column zero put $B\setminus f^{-1}(0)$. In each column $x>0$ put $f^{-1}(x)$. Any successful positive row $p$ must be in $B$ and have $0<f(p)<p$. Column $f(p)$ now disagrees, a contradiction. The argument in §6 shows that the ordinal is an uncountable cardinal and the measure is complete. Conversely, choose the large side of each column. The diagonal intersection belongs to the measure and remains large on intersecting with $Y$, proving the row property. Iteration now follows from the Mitchell rank calculation above.

This is a direct repackaging of normality, using its diagonal and regressive characterizations [1]. The one-column-per-index detail explains the special treatment of column zero. It also shows where naïve truncation fails. On a finite domain, one can force the evaluation to be principal by demanding simultaneous agreement on all columns without the moving cutoff. The finite graphs restrict which tests are visible, and insist on their stability as more vertices arrive.

## 3. Building a finite graph

Fix the height $n$. For the moving version suppose $M_n(\lambda)$. Work in the ambient ZFC universe on the set $V_\lambda$ with a chosen rank-first well-order as above. Edges point from members to sets. Use $0=\varnothing$ and $h=V_\omega$. There are $\omega$ predecessors of $h$, each with only finitely many predecessors, since each finite rank is finite. All sets and operations in this paragraph are external to the structure on $V_\lambda$.

Compute true colours by the same depth recursion with the full domain at every stage. Each fixed arity and depth has a finite palette. For a fixed finite $A$, define $F^*(A)$ by the two output rules for all depths from 1 through $n$, with true colours. Each part passing the neighbour bound is a subset of the power set of a bounded rank segment. It and its union with an old column are elements of $V_\lambda$ since $\lambda$ is a limit cardinal. Each nonempty part has a least point. Thus $F^*(A)$ is finite.

At stage $i$ insert into $X_{i+1}$ the old points and $F^*(X_i)$. Do this through both padding stages. Fill out the prefix below $h$ and lengthen it by at least one through stage $n$. Additionally make the following choices for $i<n$.

Keep a finite list of designated pairs. Initially it consists of the top pair, interpreted at height $\lambda$ with its chosen measure. Every other listed pair at stage $i$ has $b=V_\kappa$ and the transferred measure $u$ from §2, witnessing at least $n-i$ remaining levels. For each listed pair choose $p=V_\xi$ as in §2 with the old parameters $X_i$ and the questions in
$$
F^*(X_i)\ \cup\ \bigcup_{x\in V_\xi}F^*(X_i\cup\{x\}).
$$
At the top every tested set has rank below $\lambda$, so its correct measure answer is negative and the empty column suffices. The same diagonal argument ensures that all these sets belong to $V_\xi$. At ordinary bounds the two equations apply as stated in §2. Choose $\xi>\omega$ satisfying $M_{n-i-1}(\xi)$. If another positive level remains, insert $p$ and a transferred witnessing measure $v$ into $X_{i+1}$, and add $(p,v)$ to the list. Otherwise insert $p$ with $v=0$. Keep all old pairs. This is a finite construction. Prefix filling may be performed last at each stage.

**Verification of restriction.** For tuples in $X_j$, finite depth $d$ colours coincide with true ones whenever $j+d\le n+2$ and $d\le n$. Induct on $d$. At positive depth all possible extension colours have representatives in $X_{j+1}$ by the first-output rule over the support of the tuple. When the requested extension depth is zero, a representative for a finer depth-one part suffices. Permuting or repeating coordinates and dropping anchors preserves equality of colours, by induction on depth. The empty tuple can use any one anchor and then drop it.

For two distinct sets in $X_{t+1}$ a distinguishing member appears by $X_{t+2}$ by the same rule. The neighbour bound defining the second output on $X_{t+2}$ is exact, since a violating member, if any, appears in $X_{t+3}$ using the set and the bounding point as anchors. Every finite part here is the trace of its true part. The bound is constant on the true part because it is tested by one extension with $\max S$ present. Consequently its true union code is available on time, and the distinctness just proved makes it the unique code returned in the finite graph. True least representatives are already present. This proves $F_t(A)\subseteq F^*(A)$ for $A\subseteq X_t$ and (1) by monotonicity of $F^*$. For $z\in X_{t+1}$ the test on $C_{t+2}(z)$ in (3) is likewise exact. Thus the displayed list of pairs survives (4) by backward induction.

The extra stage in (2) matters. If the last available predecessor of $p$ could test only within its own finite stage, it could single out $p$ merely by asking for its successor. Here the question can acquire new witnesses before it is answered.

## 4. Why the two weaker rules have cheaper constructions

Only the inner copies change. Keep the moving test at the top. For the empty version work with a free ultrafilter on $\delta=\omega$. For the fixed version take $\delta$ measurable and a uniform $\delta$-complete measure on it.

Use an inner universe with a definable set-like global well-order, with any fixed coding predicate allowed. For the empty version take $L$. In the measurable case take $L[A]$ where $A$ is a set of ordinals coding a well-founded extensional presentation of a transitive set containing the measure and $\delta$. The collapse reconstructs them in $L[A]$. The measure there still measures all its subsets of $\delta$ and is complete for its short sequences. Reorder the universe first by rank with $V_\alpha$ first at rank $\alpha$, using the definable order for remaining ties. All objects in the construction are now computed in that inner universe.

For a fixed external numeral $n$ the true-colour calculation and $F^*$ on this class are definable. There are only finitely many colours at each fixed arity and depth, and a bounded class in the second output is a set by Separation. The formulas can be generated for every numeral $n$. No uniform truth predicate for the universe is used.

Let $A_0$ be all ordinals above $\omega$. Let $A_{r+1}$ consist of suprema of strictly increasing $\delta$-sequences from $A_r$. Each class is unbounded, and $A_{r+1}\subseteq A_r$ by induction. For $\beta\in A_{r+1}$ transfer the ultrafilter on $\delta$ along a witnessing sequence $\xi_\alpha$ by $\alpha\mapsto V_{\xi_\alpha}$. This provides $u$ at $b=V_\beta$ and arbitrary tails have full measure.

At an inner copy with $r+1$ levels left, the fixed list of questions is now finite or countable. Indeed it uses $F^*(X_i)$ and, in the fixed version, $F^*(X_i\cup\{x\})$ for $x\in V_\omega$. The ultrafilter gives a single correct answer point on the sequence, in $A_r$ and as high as needed below $\beta$. No diagonal intersection at $\beta$ is needed.

At the top take $\beta\in A_{n-i-1}$ high enough for $X_i\subseteq V_\beta$ and closed under $F^*$ on finite supports from $V_\beta$. Such ordinals exist. Start above any required bound and take $\delta$ increasing stages in $A_{n-i-1}$, each above the ranks of all answers from finite supports of the preceding rank. Replacement bounds each step. The supremum belongs to $A_{n-i}$ and has the desired closure. Now $p=V_\beta$ satisfies the top requirement. The verification in §3 applies unchanged. These are proofs for each numeral $n$ in the respective theories.

## 5. Evaluating a finite proof in a passing graph

Here and below the language has membership, a linear order $<$ and constants $0,h$. Interpret membership by $E$. The order extends membership. Work with relational formulas. Evaluate a formula with parameters from $X_s$ by the atomic diagram and ordinary Boolean operations. An existential quantifier at stage $s$ searches $X_{s+1}$ and evaluates its body at $s+1$. Use the dual convention for a universal quantifier. Write $\models_s$ for this finite evaluation.

**Colour lemma.** Equality of depth $d$ colours at any stage preserves the truth there of every formula of quantifier depth at most $d$ on the tuple, allowing unused coordinates. Include the two constants as coordinates when used. The proof is induction on formulas. A possible extension colour tells exactly whether a witness with that colour is present.

**Stability.** For parameters in $X_s$ the evaluation at $s$ agrees with that at $s+1$ if $s+\operatorname{depth}(\varphi)+3\le n$. Induct on the formula. In the existential case the later evaluation can choose a witness in $X_{s+2}$. Take the first representative of its part over $X_s$ at depth the larger of one and the depth of the body. By (1) at $t=i=s$ this representative lies in $X_{s+1}$. The colour lemma transfers the body at $s+2$, and the induction hypothesis moves it back one step. In the other direction the earlier witness is still present. This gives stability for arbitrary intervening steps with the indicated margin.

Two uses of the lemmas are worth isolating.

- **A uniquely determined object is tested.** Suppose parameters are in $A\subseteq X_t$ and a property of $z$ has a unique solution in $X_{t+2}$ under evaluation there. With enough remaining depth the solution has a singleton part over $A$. It belongs to $F_t(A)$. In particular, if the property specifies every member of $z$ by a fixed formula, two solutions would agree on $X_{t+3}$, contrary to distinctness at index $t+1$. Use $t+1<n$ here.
- **A bounded definable class has a column.** Suppose a property of $x$ with finitely many parameters $S\subseteq X_s$, including constants, implies that every member of $x$ is at most $\max S$. Evaluate this on $X_{t+2}$ with $t$ much later than $s$ and with room for the formula. The required bound must hold for members tested in $X_{t+3}$. At a fixed depth $d$ sufficient for the formula, the desired points form a union of at most $K$ parts over $S$. Here $K$ depends only on arity and $d$, since the possible palettes are finite independently of $n$. Start with the empty column of $0$ and append one of these parts at a time. At step $j<K$ use $A=S\cup\{a\}$ with $a$ the previously constructed vertex, but partition over the unchanged $S$. Rule (1) at $i=s+j$ puts the next result in $X_{s+j+1}$. Take $t\ge s+K$ with $t+d+4\le n$. This makes one vertex coding the whole required subset of $X_{t+2}$. The corresponding existential assertion with a universal test of the column holds at stage $t$, then at $s$ by stability.

The last argument needs only a **fixed** number of anchors for a fixed formula. For example an upper bound on the palette is obtained from $K(a,0)=4^{a^2}$ and $K(a,d+1)=4^{a^2}2^{K(a+1,d)}$, where $a$ is tuple length. These large bounds have no role in the finite rule.

### The set axioms

Use the usual closed axioms with Separation and Collection in the expanded language. Each assertion below holds with a margin depending only on its syntax.

- Distinct points in $X_s$ have a distinguishing point in $X_{s+1}$ by distinctness at $s-1$ for $s\ge1$. Alternatively wait one step. The empty column is $0$.
- The bounded-class argument gives Pairing, Union and Separation since the points to be collected are old parameters or lie below one. For Power Set use the property $x\subseteq a$. Its tested members all lie below $a$, so the same argument applies even when $x$ itself is above $a$ in the order.
- Every nonempty set has an order-least member. A witness in $X_{s+1}$ supplies a member in $X_{s+2}$, and the least member there is a first representative over the set at stage $s$. Hence it is available in $X_{s+1}$ and passes the minimality test. Together with the order extending membership this gives Foundation. The order on any set is a well-order, and ordinary deductions using Separation and Collection give Choice.
- The part $J=[0,h)$ is a set by bounded-class formation. It has first point $0$ and no last point, by strict prefix growth. This gives Infinity. One can collapse this well-order to a nonzero limit ordinal by set recursion using Replacement without any prior assumption of Infinity.
- **Collection is supplied by the top copy.** Take $a$ and the other parameters in $X_s$. At $s$ choose a top copy $p\in X_{s+1}$. Every point of $X_s$ belongs to $p$ since all are among the questions. For $xEa$ tested in $X_{s+2}$ one has $x<p$. If $\exists y\,\varphi(x,y)$ holds, use stability to test that existential at $s+3$. At $s+4$ take the first representative of a successful part for the body over $X_s\cup\{x\}$. This representative belongs to $F_{s+2}(X_s\cup\{x\})$, so (1) puts it in $X_{s+3}$ and (3) puts it in $p$. Stability gives the body at $s+3$. Thus the one vertex $p$ works as a collecting set for every $xEa$, at exactly the stages needed by $\exists p\,\forall x\,\exists y$. The antecedent is transported by stability before instantiating at $x$.

In particular the top rule is doing real work even in the variant without extra inner parameters.

## 6. Extracting a measure from the ordinary copies

In the auxiliary set theory write $B_b=[0,b)$, a set by bounded-class formation. Consider the following single first-order condition $N(b,u)$, with the choice of parameter range made according to the variant.

1. $h<b$, and every member of $u$ is a subset of $B_b$.
2. For any $d<b$, any three subsets $A_1,A_2,A_3$ of $B_b$, and any set $f$, there is $d<p<b$ such that
$$
p\in Z\ \longleftrightarrow\ Z\in u
$$
for the three indicated sets and for every $Z$ equal to a section
$$
Z_x=\{y<b:\langle y,x\rangle\in f\}
$$
with $x<p$ in the moving version, or $x<h$ in the fixed version. In the empty version omit sections. Use Kuratowski pairs. Write the test as a universal conditional about any $Z$ whose members satisfy the displayed specification.

**Why $N$ holds.** If $(b,u)\in R_s$ and $h<b<\infty$, then $N(b,u)$ holds at $s$ with a fixed amount of remaining height. For the first clause a tested member $z$ of $u$ is present at the next stage $i$. Use a copy there, with $t=i$ and $z\in F_i(X_i)$. The second test in (3) gives the subset condition, including the members seen on the next step.

For the second clause let $i$ be the stage where all universal parameters have arrived. We still have $(b,u)\in R_i$. Choose its copy $p$ there. The first test puts $d$ below $p$. By stability, the three subsets have no members outside $B_b$ at the needed test stages, and (3) answers them correctly. If the section test is challenged with an allowed $x$ and a candidate $Z$, advance to some common stage $t$ containing both, with room for the section formula. The specification is still true at $t+2$. It uses only $X_i$ and $x$ as parameters, even if the proposed $Z$ was supplied much later. It uniquely determines $Z$ there, by column distinctness. The first bullet of §5 puts
$$
Z\in F_t(X_i\cup\{x\}).
$$
Its members in $X_{t+2}$ lie below $b$, so (3) answers it correctly. This proves the second clause.

**What $N$ implies in set theory.** The three simultaneous tests give an ultrafilter on $B_b$. Test a set, its complement and the whole domain for the complement rule, and two sets and their intersection for intersection. All bounded sets are small because one can choose $d$ above or equal to their bound.

In the fixed version every countable family of large sets has large intersection. Index it by distinct points of the infinite set $J$, code it as sections of $f$, and include its intersection among the three ordinary tests. Thus a nonprincipal countably complete ultrafilter exists. The least cardinal carrying one is measurable [2, Lemma 10.2].

In the moving version let $f$ be the graph of a regressive function on a large set $A$. Include $A$ in the ordinary tests. Then $p\in A$, and the crucial choice is
$$
x=f(p)<p.
$$
The test at this same $x$ covers its fibre, which contains $p$, so the fibre belongs to $u$. This is normality. The order type $\kappa$ of $B_b$ is an uncountable cardinal and the transported measure is $\kappa$-complete. In detail, the domain has no last point, and any map into an ordinal $\gamma<\kappa$ is regressive on a tail. It is constant on a large set. This rules out an injection into a smaller ordinal and any partition into fewer than $\kappa$ small sets. On $\omega$ the predecessor function on positive integers would violate normality. These are ordinary first-order deductions in the interpreted theory.

## 7. Why reusing the copy recovers Mitchell order

Use this argument in the moving version. Define formulas in the auxiliary language by $P_0(b)$ always true and
$$
P_{r+1}(b)\ \equiv\
\exists u\,\bigg(N(b,u)\ \land\
\forall Z\Big(\big[\forall x\,(x\in Z\leftrightarrow (x<b\land P_r(x)))\big]
       \ \to\ Z\in u\Big)\bigg).
$$
Inside the set theory Separation forms the indicated set. By induction $P_r(b)$ implies $M_r(\operatorname{otp}(B_b))$. The ordinal allotted to $x<b$ by the order is precisely the order type of $B_x$. Hence the higher measure concentrates on indices carrying the previous level of strength.

**Finite induction.** If $(b,u)\in R_s$ with $h<b<\infty$, then $P_r(b)$ holds at stage $s$ for any $r$ with enough remaining height, where the required margin depends only on $r$. For the successor step use the same $u$ and §6. When $Z$ is tested at stage $i$, take the copy $p$ of $(b,u)$ at that stage with $(p,v)\in R_{i+1}$. It lies above $h$ since $h\in X_i$ and $h<b$. It satisfies $P_r(p)$ at $i+1$ by induction. The displayed universal specification of $Z$ gives $p\in Z$ at $i+1$. By stability the specification still holds with all the members tested at $i+2$, so $C_{i+2}(Z)\subseteq [0,b)$. Now $Z\in X_i\subseteq F_i(X_i)$ and (3) yields $Z\in u$. This proves the induction. Only the finite formula $P_r$ is evaluated. No internal predicate for survival in the graph is needed.

The initial top pair gives a live ordinary pair above $h$ at the next step. This proves each required sentence $\exists b\,P_r(b)$ with enough room. In the fixed version just the first ordinary pair and §6 give a measurable cardinal. This isolates two logically different uses of (4). Keeping $(b,u)$ available handles later universal parameters. Keeping $(p,v)$ available supplies the induction on Mitchell order.

## 8. From finite interpretations to arithmetic reflection

Here is the argument for uniformity. This is a mathematical proof sketch of the arithmetization, not a formal verification.

**From reflection.** A proposed graph can be checked by a bounded algorithm with primitive recursive bounds in its code, including the recursion over colours of tuples. For each numeral $n$ the constructions in §§3–4 give a proof of the existential arithmetic assertion about that height in the corresponding theory. For the moving version use the single axiom asserting $M_n$ somewhere. The finite proof generators can be obtained by recursion on $n$. All the colour recursions in §3 are over sets. In §4, for the class version, at depth zero use finite lists and their atomic diagrams. At the next depth define the subset of the preceding finite palette realized by one further point, using Separation and quantification over the inner universe. This works for a variable finite tuple length at every fixed depth. Substitute these formulas into the construction and use the indicated Separation and Replacement instances. These syntactic operations, including relativization to $L$ or $L[A]$, are uniform on formula codes. Thus reflection supplies an actual finite witness at every height. The class version needs no theory-internal assertion of correctness of all its own formula codes.

**From passing graphs.** Translate a target proof of a machine halt into a relational proof from the closed auxiliary axioms of §§5–7. Free variables are the only nonconstant terms after removing defined operations. The auxiliary theory proves its pure set-theoretic consequences by the preceding standard deductions. Use a Hilbert calculus with generalization, modus ponens, propositional and equality axioms, universal instantiation and the usual distribution of a universal quantifier over an implication whose antecedent has no free occurrence of the variable.

For clarity, bounds may be very wasteful. After all definitions have been expanded take $L\ge 10$ greater than the total symbol count of the proof and of the auxiliary instances used in its translation, including the intermediate $P_j$ and section formulas and the register verification below. Let $K$ bound the palettes in §5 through arity $2L$ and depth $2L$. Take height beyond $100(L+1)^2(K+1)$. Each class construction can wait $K$ steps and then uses at most $L+4$ further steps. Other than class construction the semantic checks advance by the quantifiers in the instance plus the fixed two or three extra stages for testing columns. Each step of the induction in §7 can reserve $4L+20$ more stages in addition to the previous margin. For the assertions about $N$, nested section tests use one further spare evaluation of the section formula. The above bound allows a fresh such margin for every subformula and every generalization in the proof.

Stability proves the logical axioms on available assignments. In particular instantiation uses stability to compare the quantifier's next-stage body with the present one. Capture-free substitution commutes with evaluation since domains depend just on stage. A line with at most $g$ generalizations on any dependency path holds on assignments through the common permitted stage minus $g$. Modus ponens stays at one stage. Generalization advances by one. The closed premises satisfy the required invariant by §§5–7. Thus the conclusion holds early in the finite graph.

**Reading the halt.** Inside the auxiliary theory use the well-ordered set $J$ and its successive points to represent natural numbers. Translate a halt to existence of a finite history with last time $T$ and common register bound $B$ in $J$. Use sets of ordered pairs for register entries and one set of times per control state. Assert single-valuedness, initialization, the deterministic consecutive-step conditions and a halting last state, with times and values restricted to $[0,T]$ and $[0,B]$. Zero and successor use the order, and a specific input can be specified by its successive points. These histories exist for every provable halt by the ordinary set-theoretic interpretation of finite recursion. After obtaining all the history witnesses, the two intervals are actual finite intervals in the graph, since the stage containing their endpoints already includes their full prefixes below $h$. Evaluate entry predicates with the same parameters at a common sufficiently early stage. Stability makes them consistent during the finitely many remaining tests. The bounded quantifiers now check every actual time and register value in the two intervals. The resulting run is genuine, regardless of other members the history vertices may have. This is why the small initial segment condition was retained.

All evaluations, margin bounds, induction on proof lines and extraction of the finite run concern finite objects. Standard primitive recursive proof transformations between halting and existential arithmetic with bounded matrix give the claimed reflection formulation. In particular the claim concerns the code of the program in the proof, even if it searches for a proof of contradiction as one branch of its computation.

## 9. Quantitative consequence and comparison with LT

Let $D(n)$ be the least graph size for height $n$, in any one of the three versions. Assuming existence, the argument gives eventual strict domination of every function computed by a program whose totality the corresponding theory proves.

To see this, replace the program by one returning the maximum of its outputs through $2m+1$ on input $m$. The theory proves this program total as well. In the auxiliary proof take a set $B\subseteq J$ of the images of the finite ordinals, containing zero and closed under immediate successor in $J$. Obtain one sentence asserting existence of such a $B$ and histories for every input in it. The translated proof and all its margins are fixed. At stage $s=\lfloor n/2\rfloor$ the actual prefix through $s$ has arrived. By stability, closure of $B$ can be tested on each pair of successive points there. Induction on the actual prefix puts the point numbered $s$ in $B$. Instantiate the history assertion there, with the remaining half of the stages more than sufficient when $n$ is large. The resulting register value is an actual index below the vertex count. Since $2s+1\ge n$, this proves the claim.

**The upper bound for the moving version is appreciably lower than Hu’s upper bounds for LT.** The single assertion that some $\lambda$ has $o(\lambda)\ge\omega$ suffices in ZFC to carry out §3 uniformly for all heights. It also gives a transitive set model of $T_{\rm fin}$ in $V_\lambda$, since the lower ranks of every finite order occur below $\lambda$.

For a direct comparison a single huge cardinal suffices to prove this upper bound. In the usual huge ultrapower $j:V\to M$ with critical point $\kappa$, the derived normal measure $U$ on $\kappa$ belongs to $M$. Indeed $2^\kappa<j(\kappa)$ by inaccessibility of $j(\kappa)$ in $M$ and its closure under $j(\kappa)$-sequences. The model contains all subsets of $\kappa$ and their lists of that length. For finite $r$, if $M$ sees $M_r(\kappa)$, then $U$ concentrates on the $\xi<\kappa$ satisfying $M_r(\xi)$ in $V$. Hence $M$ also sees $M_{r+1}(\kappa)$, witnessed by $U$, since it agrees on the lower instances. Start at zero. This proves all finite levels in $V$ uniformly as well. The argument can use the set-sized measures coding the huge ultrapower. The uniform predicate for finite levels is obtained by finite recursion on subsets of $\kappa+1$.

Hu [3, Theorem A] identifies LT over PA with arithmetic reflection for $T_H$, ZFC with a separate $r$-huge axiom for each positive $r$. This gives the forward implication from LT to the moving graph assertion by applying reflection to the height-by-height existence proofs. Conversely, if even ZFC proved that the moving graph assertion implies LT, ZFC plus one huge cardinal would prove its own consistency via Hu’s theorem. Thus, assuming consistency of that theory and the cited result, there is no such converse proof. This separation uses the graph upper bound alone and does not rely on the more involved reverse interpretation.

**The three levels separate, conditional on the calibrations.** Along every surviving choice from the top the next ordinary bound is above $h$, because $h$ is in the questions and is below the current bound. Hence the moving test implies the fixed one on the same diagram, and the fixed test implies the empty one. For the reverse implications, a measurable cardinal supplies a transitive model of ZFC, and a cardinal of Mitchell order at least two supplies a transitive model of ZFC plus a measurable cardinal. Thus each stronger theory proves the preceding graph principle. If the preceding graph principle proved the stronger one over PA, the stronger theory would prove its own consistency. This argument uses the reverse interpretations and assumes consistency of the relevant stronger theory.

## 10. What is still missing

The interesting part for the larger research program is the change from fixed $h$ to the newly selected $p$. The back-and-forth test, the column operation, and the survival recursion are identical in the two problems. The fixed allowance can be handled with repeated transfers of one measure. The moving allowance gives a fibre test at $f(p)$ and passes a genuinely stronger property to earlier points. This is a reason to investigate diagonal feedback in other algebras.

The present object remains closer to the earlier graph work than to a classical Laver table. Its column operation builds bounded definable sets and the colour refinement supplies witnesses for quantifiers. The height statistic searches over graphs. The argument does not yet yield a uniquely determined algebra at each size, nor a comparably short algebraic identity. The next useful challenge is to get the first-output and column operations from a common intrinsic multiplication or symmetry of the input rather than include them as separate requirements.

### References

1. Kameryn J. Williams, [Math 655, Part 1.1, Measurable cardinals](https://juliakw.net/teaching/2019/math655/part1.1.pdf), especially Definitions 33–34, Proposition 39 and §6, Lemma 71.
2. Thomas Jech, *Set Theory*, third millennium edition, Chapters 10 and 13, in particular Lemma 10.2 on the least cardinal supporting a nonprincipal countably complete ultrafilter, and relative constructibility.
3. Boyang Hu, [Classical Laver tables and the Wholeness Axiom](https://hexagonmath.org/pdf/2612.03816v1), version 1, December 18, 2026, especially Theorem A. The graph results above are not claims of this paper.

The companion checker is **measure-copy-check.py**. It verifies finite inputs only.
