> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/first-hits-and-partners.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# First hits and partners

Research draft · December 24, 2026

The input is one finite ordered graph with marked vertices and stages. Every table is calculated. The graph supplies its own maps by pairing vertices that point to a common neighbor. The main observation is that a map preserving the tables generated **without** parameters can transport **arbitrary** relations carried by vertices. The proof uses the sets of all pairs with one coordinate fixed.

## 1. Complete finite rule

For $n\ge1$ take a finite ordered simple graph, orient its edges upwards, and write $E$ for the resulting relation. Choose
$$
 h<s\text{ in }X_0\subseteq X_1\subseteq\cdots\subseteq X_{2n+1}=V.
$$
Put $C(a)=\{x:xEa\}$, $N(a)=C(a)\cup\{a\}$, $W_a=\{x:C(x)\subseteq V_{<a}\}$. Require $C(s)=V_{<s}$. On $C(h)$ the arrows give the strict order, and the lists $X_i$ meet it in strictly growing initial segments, starting nonempty.

**Tables.** Start with $E$. Use these products through depth $n$.
$$
 \begin{aligned}
 (A\mid B)(x,y)&=\neg(A(x,y)\land B(y,x)),\\
 (A\star B)(x,y)&=\bigvee_{z\in H} A(x,z)\land B(z,y).
 \end{aligned}
$$
Depth is zero at $E$ and one more than the larger input depth. A depth-$d$ table is computed on $X_{2n+1-d}^2$. For each $\star$ choose $N(y)$, a named $N(a)$ with $a\in X_n$, or all of $V$. Intersect the chosen set with $X_{2n+2-d}$ to get $H$. Call a table **local** if it uses only the first option, and **available at $i$** if all its named centers are in $X_i$. Put $m_A(x)=\min\{y\in X_{n+1}:A(x,y)=1\}$, omitting missing answers.

For each $i<n$ require the following.

**Expose.** For $x,y\in X_i$, the next list meets $C(x)\triangle C(y)$ if $x\ne y$, and $C(x)\setminus V_{<y}$ if nonempty. For every available table it contains $m_A(x)$ when defined, and for a positive search entry $(x,y)$ it contains a witnessing $z$.

**Collect.** For $a\in X_i$ and available $A$, some $b\in X_{i+1}$ satisfies for every $i\le j<n$
$$
 C(b)\cap X_j=X_j\cap m_A[W_a\cap X_{j+1}].
$$

**Move.** For $u\in X_i$, $u\ge s$, some $p\in X_{i+1}$ works for every $i\le j<n$. On $X_j\cap V_{\le u}$ fix points below $s$. Send each remaining $x$ to its unique partner $y\ne x$ in $X_{j+1}$ with
$$
 xEz,\quad yEz\quad\text{for some }z\in N(p)\cap X_{j+1}.
$$
Call the resulting map $f$. Require
$$
 X_j\cap V_{\le u}\subseteq C(f(s)),\qquad
 A(f(x),f(y))=A(x,y)
$$
for every local table and every two domain points.

**Principle $P$.** Passing graphs exist at every height $n$.

---

In Move the partner must be unique, and several intermediate vertices are allowed. A partner found at one stage stays the partner at all later tested stages by inclusion and uniqueness. Products at shallow depth are always read on their own specified lists, even as subexpressions of deeper products. The extra list $X_{n+1}$ gives room for first hits even on inputs just added to $X_n$. The last $n$ lists give room for the table calculations. In particular $X_n$ is not the boundary of the graph.

## 2. What this changes

The earlier hit-product draft needed separate tests for set-building operations, selection graphs, encodings of arbitrary tables, a table assignment on each larger domain, and stability of constituent formulas. In §1 the new columns are all obtained by Collect. The only special map comes from the support of
$$
 E\star_p E^{\mathsf T}
$$
away from its diagonal, where the subscript means search in $N(p)$. The transpose itself is obtainable from $\mid$. The displayed expression explains the pattern. The exact finite search for partners is the next-list search in §1.

The earlier small-generator obstruction still applies to extensions of a prescribed small algebra considered in isolation. In this version the **points moved** include arbitrary tables encoded as vertices. Their images are constrained by the local tests on points. In particular the old relations are not additional constants in those tests.

Here is the proposed calibration, with $T_s=\mathsf{ZFC}+\text{“a strong cardinal exists”}$.
$$
 \mathsf{PA}\vdash P\longleftrightarrow
 \mathrm{RFN}^{\rm arith}_{\Sigma^0_1}(T_s).
$$
The following is a mathematical proof draft. I have not formalized the arithmetic proof transformations or established priority.

## 3. Why a strong cardinal produces the graphs

Work first at a specified numeral $n$ in $T_s$. Use actual sets, membership, and a well-order arranged by rank. Only set-sized initial segments of the order are ever needed. Put $h=\omega$ and $s=V_\kappa$ for a strong $\kappa$, putting $s$ first at its rank. Then $C(s)$ is exactly the segment below $s$. Only the numerals point to $h$.

**The move.** For a request $u\ge s$ choose an elementary embedding $J:V\to M$ supplied by a set extender, with $J(\kappa)$ above the rank of $u$ and $V_{\mathrm{rank}(u)+1}\subseteq M$. In the set-sized order through $u$ form
$$
 p=\{\{x,J(x)\}: s\le x\le u\}.
$$
All $J(x)$ in this display have rank at least $J(\kappa)$, since the old $x$ have rank at least $\kappa$. Thus none of the new endpoints are old endpoints. Distinct old endpoints give distinct new endpoints. Every member of $p$ is above $u$ in rank, so the extra center $z=p$ in $N(p)$ cannot create a false partner for an old endpoint. The genuine pairs are exactly the wanted witnesses. Points below $s$ are already fixed by $J$. Every $x\le u$ belongs to $J(s)=V_{J(\kappa)}^M$.

Local tables have bounded definitions in membership alone. In a local search, the only possibilities for $z$ are $y$ and members of $y$. Transitivity of $M$ therefore implies that the value of every local table in $V$ at the image points agrees with its value in $M$. By elementarity this equals the original value. We need no preservation of unrestricted searches or of the auxiliary order.

**Collect.** For a fixed outer table with set parameters its truth in the universe is given by one set formula. For $a$ the old segment below $a$ is a set $I_a$ and the true $W_a$ is $\mathcal P(I_a)$. For all $x\in W_a$ with a hit, take the first hit in rank-first order. These values form a set $b$. To see this without global choice, collect the least ranks of hits, extend the already ordered rank segment through all those ranks, and use that set order to break ties. Extend orders only by complete new ranks, using Choice. This makes old first hits permanent. The least rank is determined independently of the order on equal ranks.

**Sampling detail.** Start with the designated points, then do the following at stages $i<n$.

* For the finitely many available expressions and old inputs, append the true first hits and one witness for each true outermost search. Append witnesses for the difference and tail tests. Add the requested $b$'s and $p$'s, retaining their obligations. Use the universe interpretation, including unrestricted searches.
* For every outstanding Collect request including new ones, for each member of its true $b$ now in $X_i$ add an input in the true $W_a$ giving that output. For each Move request add the partner and intervening pair for all required points of $X_i$.
* Extend the current order through any additional ranks needed, take the finite prefix of natural numbers through every requested numeral, and add at least one new numeral. Do not close under all the new arguments in this same round.

At stage $n$ add tail witnesses for all $x\in X_n$ and all relevant $a$, and **all true first hits for inputs in $X_n$** for the finitely many tables with centers there. Extend the numeral prefix too. This ensures that the final graph computes $W_a$ correctly on $X_n$ for every Collect request. At each stage $k$ from $n+1$ to $2n$, realize true search witnesses on $X_k$ with centers from $X_n$ for every expression of depth $2n+1-k$ ending in a search. Continue the numeral convention.

A bottom-up induction now gives true entries for every depth-$d$ expression on $X_{2n+1-d}$. True witnesses are present and the two child tables are correct on the next larger list. False searches cannot gain spurious witnesses. The first hits are correct for every input of $X_n$ because they are read on $X_{n+1}$. This includes the preimages in the last Collect comparison. For $y\in X_j$, the implication from left to right there uses the inserted preimage. The converse uses true $W_a$ membership and the true first hit on that input. This is the reason for the spare first-hit list. Restricting the order and membership to the final finite list proves all requirements.

## 4. Why the one collection rule suffices

Consider the unrestricted first-order theory corresponding to §1. The order is linear, $E$ points upwards, $C(h)$ is nonempty and linearly ordered by $E$ with no last element, and $C(s)$ is the segment below $s$. Columns are distinct. Take every fixed table expression in turn, with its named centers as parameters. Use actual existential searches, require first hits on nonempty rows, and require the column $m_A[W_a]$. Require the same partner $p$ for a given $u$ across all local tables. In §7 we explain how to express that uniformity and extract the arithmetic consequence. For now all sets in the interpretation are vertices, with membership $E$.

### Boolean tests, masks and columns

* For any table $A$, $B=A\mid A$ is symmetric, and $B\mid(B\mid B)$ is the all-ones table $1$. Thus $A\mid1$ is complement, and $1\mid A$ is complemented transpose. We have all Boolean operations and transposition.
* Use $\star$ without a subscript for search in $N(y)$. The entry of $(\neg E^{\mathsf T})\star E$ at $x,y$ says a member of $y$ is outside $x$. Negate and intersect with the transpose to get the identity table $I$ by distinctness of columns. The table $1\star(I\land A)$ reads $A(y,y)$, so unary tests can be reused on either coordinate.
* For a named center $r$ the difference of $I\star_r1$ and $E\star_r1$ tests $x=r$. Indeed the only member of $N(r)$ without a successor in $N(r)$ is $r$. This gives singleton masks. Ordinary unrestricted composition with a singleton mask fixes an argument to any parameter.

For any table test $D(x)$, the diagonal $I(x,y)\land D(x)$ collects precisely the points in $W_a$ passing the test. In particular $W_a$ is a column. Any finitely many points are in a common $W_a$, taking $a$ their largest, since arrows point upwards. This gives every finite set by masks. More generally, taking $a$ at least as large as the named parameters, we have the following constructions.

| Wanted column | Test or operation |
|---|---|
| $b\cup\{c\}$ | $xEb$ or $x=c$ |
| $\bigcup b$ | a two-edge path from $x$ to $b$ |
| $\mathcal P(b)$ | $C(x)\subseteq C(b)$, by the difference test above |
| a minimal member of nonempty $b$ | the first hit in row $b$ of $E^{\mathsf T}$ |

In the power-set line $C(x)\subseteq C(b)$ implies $x\in W_b$, even if $x>b$. This explains why the definition uses $W_b$ rather than an initial segment. The first hit in the last line is minimal for membership because arrows point upwards. This gives Foundation. Infinity follows from the chain $C(h)$ without a last element, using the interpretation below.

### Pair reading with local tables only

We need a pair code for which a product can reach either entry in one step. This is an auxiliary construction in the proof. The finite rule has no special pair vertices or tags.

Use $I_0=\{0,1,2,3,4\}$ and $I_1=\{5,6,7,8,9\}$, the two finite blocks of von Neumann numerals. Put
$$
 q(a,b)=\{a,b\}\cup\{\{a,i\}:i\in I_0\}
                \cup\{\{b,i\}:i\in I_1\}.
$$
Let $L(p,w)$ say that $w\in p$ and $\{w,i\}\in p$ for each $i\in I_0$, with no other matching $w$. Define $R$ with $I_1$. On $q(a,b)$ the answers are exactly $a,b$. For a false left answer $w\ne a$, at most two of the five distinct requested sets can be bare entries. At most one can be a left marker because matching it forces the requested tag to be $a$. At most one can be a right marker if $w\ne b$, and none if $w=b$. The argument for the right answer is symmetric.

All these tests are local products. Each fixed numeral is recognized recursively by the presence of all its earlier numeral types and the absence of other members. Testing $v=\{w,i\}$ requires $w\in v$, a member of type $i$ in $v$, and no member unequal to $w$ and lacking type $i$. Test that last conjunction on a candidate member and $w$, then search in $v$. To exclude a second match, search in $p$ for a different matching member. In general the operation
$$
 \exists z\in y\ (A(x,z)\land B(z,y))
$$
is $A\star(B\land E)$. Its two input relations can be transposed. Thus it reads coordinates, as in $\exists z\in p\,(A(x,z)\land L(p,z))$. It can also check that all members of one point pass a binary test with a second point as parameter. None of the numerals in this construction are parameter leaves.

### Interpreting ZFC

Every binary first-order relation in the membership language, with parameters, has an outer table expression. Here are the details needed before using Separation. Store tuples by nested $q$, with a one-point tuple represented by its entry. The decoder paths just constructed read unary and binary predicates of the coordinates. For example a binary test on two paths is pulled back along one path on each side of its table and then read on the diagonal. Terms for the existence of the required paths are local too. Boolean operations are available. For an existential quantifier on a longer tuple, search the entire domain for a point decoding on the left to the parent, with a defined right coordinate and a true child test. This is an unrestricted product with the two child conditions combined on the witness coordinate. Any new value can be appended by $q$. Conversely a successful extension has unique decoded entries. Induct on all points decoding to the required length, allowing more than one code for a tuple. For two final free variables, search for a code with those two entries and the true unary test. Parameters are supplied by the masks. This construction only used finite sets and table operations.

Separation on $b$ is the diagonal test restricted by $xEb$ inside $W_b$. For Replacement, restrict a functional table to rows $xEb$ and collect its outputs from $W_b$. For Choice use the table sending a nonempty $x$ to every Kuratowski pair $[x,y]$ with $y\in x$, on rows in the given family. Collecting the first hits selects exactly one such pair per row. That use of first hits avoids any need for Separation in a language containing the auxiliary order. Finally a nonempty set linearly ordered by membership with no last element is infinite. In ZF without Infinity but with the other axioms, the existence of an infinite set implies Infinity. For example form the well-order types of its well-ordered subsets by Replacement, then separate the finite ordinals among them. Each finite length occurs since an injection of that length into an infinite set can always be extended. Equivalently here one can use the order type of the chain $C(h)$, which is well-founded by Foundation on its subsets and has no greatest element. It is a nonzero limit ordinal. The least nonzero limit ordinal at or below it supplies $\omega$.

## 5. Why moving the points transports whole relations

This is the most important reverse implication. Preserving only the arrows of a few named points would be much too weak. The sets **of** points, and the sets **of fibers**, are themselves points in the domain of a single move.

Choose $u=V_\theta$ at a sufficiently high limit rank, with $s\in u$. All elements of $u$ are below $u$ in the auxiliary order. Move supplies $p$ and the map $f$ on that segment. The restriction of $f$ to $u$ is an actual set function in the interpreted ZFC. Its definition uses $x\in s$ for the fixed part and the unique partner through $N(p)$ for the rest. It does not need the order. We have
$$
 f|_s=\mathrm{id},\qquad V_\theta\subseteq f(s).
$$
The inclusion follows directly from the requirement that $f(s)$ receive every point through $u$. Every local binary test, including unary ones in disguise, agrees on old and moved arguments. We show that $f$ preserves every bounded membership formula on parameters from $u$.

**Set operations.** Inclusion, disjointness and the predicate that one point is a singleton of another are local. For instance to check $A\subseteq B\cup C$, use the point $q(B,C)$ and ask that each member of $A$ belong to one of its two decoded entries. The membership-in-either-entry test searches among the members of the code. Since $f(q(B,C))$ still decodes to $f(B),f(C)$, this inclusion transfers. Now $D=A\setminus B$ is expressed by $D\subseteq A$, disjointness from $B$, and $A\subseteq B\cup D$. Hence $f$ respects difference, and therefore intersections and relative complements. Also $f$ preserves transitivity by the test that every member is a subset.

**Images under decoding.** For $K=L$ or $R$ and a set $P$ of codes with $K$ defined throughout, $K[P]=Q$ is the conjunction
$$
 \forall t\in P\ \exists w\in Q\ K(t,w),
 \qquad
 \forall w\in Q\ \exists t\in P\ K(t,w).
$$
Each inner test is binary and each outer test is another bounded product. Consequently exact images under these decoders are preserved. In particular the equation $L[P]=\{a\}$ on such nonempty $P$ is a binary test on $P,a$, saying $P$ is nonempty and $L(t,a)$ for every $t\in P$.

**The fiber step.** For nonempty $A,B$ put
$$
 P=\{q(a,b):a\in A,b\in B\},\quad
 P_a=\{q(a,b):b\in B\},\quad
 U=\{P_a:a\in A\}.
$$
All are in $u$ for $A,B\in u$ since the extra rank cost is finite. The following three facts are local binary tests.

* Every member of $U$ is a subset of $P$.
* For every $a\in A$ some $T\in U$ has $L[T]=\{a\}$.
* For every $T\in U$ we have $R[T]=B$ with $R$ defined throughout $T$.

They remain true for the images. Thus, given **any** $a'\in f(A)$ and $b'\in f(B)$, first take a fiber in $f(U)$ over $a'$ and then an element of it over $b'$. This is a point of $f(P)$ with precisely those two coordinates. Conversely every point of $f(P)$ has valid coordinates in the two image sets by preservation of decoder images. We have not assumed that $f(P)$ consists only of canonical codes or only of points in the range of $f$.

**From products to bounded formulas.** Fix a nonempty transitive $B\in u$ containing the parameters. Form $P_1=B$, $P_{k+1}=q[P_k\times B]$, using the notation of the preceding paragraph. Each $f(P_{k+1})$ extends **every** exact parent in $f(P_k)$ by every entry of $f(B)$. For a formula on $k$ variables over $B$, let $T\subseteq P_k$ consist of its true codes. Then $f(T)$ consists of exactly the true codes in $f(P_k)$ over $f(B)$.

For atomic formulas this follows by the local coordinate tests. Explicitly, $T$ is included in $P_k$, every member of $T$ passes the unary test, and every member of $P_k\setminus T$ fails it. All three statements transfer. Boolean steps use set difference. Existential projection is the image under $L$ of the child truth set, and the fiber step supplies all new witnesses for every parent. This proves the assertion by induction. A code for a given tuple is sent to a code for its image tuple. Since both $B$ and $f(B)$ are transitive, bounded formulas with the given parameters are absolute to these sets. This proves the stated bounded preservation. The construction can be used separately for any fixed finite list of formulas. No single internal predicate for satisfaction in the universe is involved.

## 6. The extender

Choose a limit $\lambda$ of uncountable cofinality, above the rank of $s$, and take $\theta$ well above $\lambda+\omega$ before making the move. Put $D=V_\lambda$. Only finitely many particular bounded preservation results of §5 will be needed. The relevant set formulas include preservation of subsets, Boolean operations relative to a set, finite tuple coding, pullback, and bounded existential projection.

For a nonempty tuple $\vec a$ of at most three elements of $D$ put
$$
 U_{\vec a}=\{A\subseteq s^{|\vec a|}: \vec a\in f(A)\}.
$$
Here finite tuples use ordinary set codes. A bounded formula for the product $s^k$ says its elements have the specified components in $s$ and every choice of components from $s$ has its code there. Thus $f(s^k)=f(s)^k$ for these fixed arities. The $U$'s are ultrafilters by transfer of Boolean operations. Coherence follows by transferring the membership equivalence for a pullback, with all variables bounded by the corresponding products. Repeated coordinates, permutations and actual equality and membership tests transfer as well. At old coordinates the unary ultrafilter is principal.

The set $s$ contains $\omega$ and is closed under ordinary pairing. Indeed the least nonzero limit ordinal is specified by a bounded formula and is fixed. Its image belongs to $f(s)$ because $f(s)$ contains $u$. Reflection of membership implies $\omega\in s$. For $a,b\in s$, $f$ fixes their pair by bounded preservation and fixation of the two inputs. The pair is in $u$, hence in $f(s)$, so it is in $s$. Likewise all finite pair constructions on old elements are old.

For completeness, form terms $(g,a)$ with $g$ any set function on $s$ and $a\in D$. Test membership and equality of two terms by their comparisons on $s^2$ using the corresponding two-coordinate ultrafilter. Pullback to three coordinates gives transitivity and substitution one representative at a time. Recode two terms at the common index $[a,b]$ by composing with the two ordinary pair decoders, defaulting to $0$. For instance the small graph of the first projection contains $([a,b],a)$ after applying $f$, since the bounded definition of that graph transfers. Repeating this rewriting gives a common index for any finite list. Łoś at one index follows by induction. For an existential witness at a different index, move to the pair index and use its projection back. In the reverse direction use Collection and Choice to pick small-input witnesses. The constant map is elementary. The quotient is set-like because predecessors of a term on $g$ can be represented on common indices by functions taking values in $\bigcup\operatorname{ran}(g)\cup\{0\}$ after changing them off the accepted inputs.

Here is where the original hit question survives. If $(g,a)$ belongs in this quotient to the seed $s_b=(\mathrm{id},b)$, form
$$
 A=\{(x,z)\in s^2:g(x)=z\},\quad
 B=\{(x,y)\in s^2:g(x)\in y\}.
$$
Both are low-rank sets even when $g$ itself has very high rank. Since $s$ is transitive,
$$
 (x,y)\in B\quad\Longleftrightarrow\quad
 \exists z\in y\ ((x,z)\in A)\qquad(x,y\in s).
$$
This bounded equivalence transfers, and $(a,b)\in f(B)$ gives a real $c\in b$ with $(a,c)\in f(A)$. Thus $(g,a)=s_c$. Conversely $c\in b$ implies $s_c\in s_b$. The entire predecessor diagram on seeds is exact.

Consequently before collapse the seed copy preserves bounded formulas. The image of $\omega$ under the elementary constant map is $s_\omega$ and has just the standard naturals as members. If a descending chain $(g_n,a_n)$ existed, the list $\langle a_n:n<\omega\rangle$ would be in $D$ by cofinality. Its seed is internally the sequence of the $s_{a_n}$. Apply the functions in the constant image of $\langle g_n:n<\omega\rangle$ pointwise to that sequence. This is an internal descending chain, contradicting Foundation. After collapse the constant embedding $j:V\to M$ satisfies $D\subseteq M$ and $D\subseteq j(s)$. All ordinals below $\kappa=s\cap\mathrm{Ord}$ are fixed, and $j(\kappa)\ge\lambda$. The arbitrary choice of high $\lambda$ gives strongness. The quotient description abbreviates the usual set-extender formulation. The same $s$ determines the critical point at all heights.

## 7. Finiteness and arithmetic soundness

For the upward implication at numeral heights §3 is a finite construction in $T_s$. Each finite expression has an ordinary formula, and each height needs only finitely many instances. The collection of expressions and the unrolling of the construction can be generated by primitive recursion. The target sentence at a numeral height is existential arithmetic because the finite checker is primitive recursive. Reflection for $T_s$ gives the instances, provided PA verifies the syntactic proof generator. The assertion here concerns one generated proof per numeral.

For the converse, the following details matter. A bare compactness argument would at best give consistency. We need actual standard finite computations.

### Universal clauses and their finite interpretation

Take a function for each required witness and relation symbols for the results of table expressions. Treat the named centers of an expression as free point arguments. Only finitely many shapes occur in the translation of an individual proof. The following prescriptions give universal clauses.

* Include order, arrow and source-cut conditions. Choose a witness to each difference of distinct columns and a point of $C(h)$ above any given member. Use a constant for its first point. For the predicate $x\in W_a$ use its universal implication on predecessors and a witness $zEx,\ z\ge a$ on failure.
* For each search, the positive bit has a witnessing intermediate and any successful intermediate implies the bit. For the reversed NAND the equivalence is atomic. For a first hit use a definedness flag and the universal least-hit comparison, requiring every positive entry to imply definedness. Use fixed default outputs when inapplicable.
* Name the Collect column by a function of $a$ and the center arguments of the expression. Each eligible defined first hit belongs to that column. Each element of the column has a witness input in $W_a$ giving it.
* Choose $p(u)$ once. For $s\le x\le u$ choose the partner $f(u,x)$ and its intermediate. Every pair of qualifying witnesses gives that same partner. Below $s$ set $f(u,x)=x$. Require the coverage of the segment through $u$ and one preservation equation for each local table, using those same functions throughout.

On a height-$n$ graph read all table bits literally on their prescribed lists. For a tuple of arguments from $X_i$, read a needed output no later than $X_{i+1}$. Expose gives the first group of witnesses and the table and minimum witnesses, using the actual $W_a$ and actual first hit on $X_{n+1}$. For the least point of $C(h)$ use the initial segment in $X_0$. For Collect and Move choose a successful answer at the **first** stage containing the inputs. For a later input or proposed member use the later clause of that same answer. In Collect the inclusion from an eligible input to the output column is tested at a stage containing both the input and its first hit. In the reverse direction a proposed member has an input by the very next stage. In Move a later witness cannot change an earlier partner, since both are visible together in the later window. These verifications hold with room for the terms under consideration, including a spare stage for tests at outputs. No rule requires an operation on the last list to close there.

### Translating a proof

Sections 4–6 describe how to derive the axioms of $T_s$ in the unrestricted theory. Each Separation or Replacement instance is translated by recursion on its formula. The strong-cardinal argument uses a fixed finite list of applications of §5. Although §5 is stated for all bounded formulas, the extender predicates in §6 use only fixed arities and fixed bounded formulas. The ordinary proof of Łoś can be used schematically or the set-extender formulation can be used throughout. No uniform truth predicate is assumed.

Translate a proof of a machine halt on a numeral input to existence of a finite history. Use leading witnesses for time and value bounds $t,b\in C(h)$, one column per state and one per register. Below the leading witnesses, use only the order on the two prefixes through $t,b$, point membership and entries $[x,y]\in g$. Require the initial state and input, unique values, the transition checks with successor defined by absence of an intermediate point, and acceptance. The order on $C(h)$ is an infinite well-order in the unrestricted interpretation, which suffices for every genuine finite history. The history only uses its initial segments. Use adjunction and empty-set functions, derivable by the fixed recipes of §4, to make the pair expressions terms. Include the defining universal membership equivalences via those recipes, or expand them into their derivations from the universal clauses.

If there is no genuine accepting run, add the negation of this history assertion. It can be interpreted on the board with witnesses for its bounded failures. Whenever the proposed bounds are valid, their actual finite prefixes are complete from the first stage containing them. Pair terms, even with arbitrary default values at the boundary, define fixed bits for a proposed finite history on those prefixes. If all checks held, they would describe a real finite accepting run. Thus there is a winning response in the negation of the bounded checks, selectable within the two finite prefixes. Invalid bounds fail the leading guards. Use guards before bounded choices and default values for irrelevant branches. The extra witnesses therefore remain available in time. This argument does not require $C(h)$ to be externally closed under successor on its last element.

The translated proof gives a first-order refutation of the universal clauses plus this Skolemized negation. Herbrand expansion with equality gives finitely many propositionally inconsistent ground instances. Take a passing height exceeding the maximum table depth and the maximum expanded ground term depth, with a fixed extra margin. All argument tuples and required witnesses occur in time, by induction on term depth. Their interpreted bits satisfy those instances, a contradiction. This is the proposed reduction to uniform arithmetic $\Sigma^0_1$ reflection. The outstanding formalization tasks are verification in PA of the numeral proof generator, the finite syntax translations, the guards and the proof-transformation bounds.

### Control with Move deleted

The corresponding proposed calibration with just Expose and Collect is reflection for ordinary ZFC. In the upper construction take $s=V_{\omega+\omega}$ first at its rank and omit the embedding and partner requests. Everything else through §3 works in ZFC at each numeral height. The reverse argument in §4 and the arithmetic extraction above never use Move to recover ZFC. Thus the background is still substantial, and the proposed increase from ZFC to a strong cardinal is concentrated in one graph rule.

## 8. A passing graph and a failed one

There is a height-one example with twelve vertices $0,\ldots,11$. Here the numbers are vertex labels in increasing order.

* $C(k)=\{0,\ldots,k-1\}$ for $0\le k\le9$, $C(10)=\{8,9\}$ and $C(11)=\{10\}$.
* $h=6$, $s=8$, $X_0=\{0,6,8\}$, $X_1=V\setminus\{3,4,5\}$, $X_2=V\setminus\{5\}$ and $X_3=V$.

The only requested move has $u=8$. The vertex $11$ supplies the partner $8\mapsto9$ through $10$. The first two points are fixed. The initial local tables are adjacency, the all-ones table and two-edge reachability. In particular the last test checks that the path from $6$ through $7$ to $8$ has a counterpart ending at $9$. Moving vertex $11$ out of $X_1$ while keeping it in $X_2$ breaks the requirement. The accompanying check_partners.py also checks three other negative examples. It merges tables only after testing the search witnesses and only within the same depth and local status for further products. I tested height one. I have no numerical height-two witness or optimal size bound.

## 9. Assessment

The large-cardinal rule now asks for a partner operation on a segment that preserves a collection of graph tests calculated from the original adjacency alone. Its proof uses the fiber argument in §5. The background rule has become collection of first hits, with $W_a$ doing the work needed for power sets. There is still an existential search over graphs and an unrestricted search option in the outer products. The construction has not reached the simplicity of a canonical family of finite multiplication tables.

The natural point of comparison for the extender reconstruction is [Wilson, Definition 2.2 and Lemma 2.6](https://arxiv.org/pdf/1907.00284). For the arithmetic method see [Quinsey, Chapter II](https://arxiv.org/pdf/1904.10540) and [Buss on Herbrand's theorem](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/herbrandtheorem/paper.pdf). The preceding product draft contains the earlier ordered-pair decoder and the small-algebra obstruction. The specific partner rule, fiber argument and calibration here are research arguments. I have not established priority.
