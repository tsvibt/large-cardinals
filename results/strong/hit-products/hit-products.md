> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/hit-products.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Two products on Boolean tables

Research draft · December 24, 2026

The earlier two-question game used an externally specified menu of queries with pair terms. We can replace it by two fixed products. Each output is another table of the same kind. The large-cardinal test asks that a change of domain commute with both products.

The proof at strong-cardinal strength needs a rich supply of initial tables. Section 4 bounds the strength of starting with only a few. Section 5 gives an arithmetic version without the earlier families of graph profiles. It still has a background construction. The equivalences below are proposed results. I give proofs at the level of a research note and make no priority claim.

## 1. The products and the principle

On a directed graph write $E(x,y)$ for an arrow from $x$ to $y$, and $N(y)=\{y\}\cup\{z:E(z,y)\}$. A table assigns a bit to each ordered pair of vertices. All products below are Boolean.

Use just these two products, with no choice of wiring.
$$
\begin{aligned}
(A\mid B)(x,y)&=\neg\big(A(x,y)\land B(y,x)\big),\\
(A\star B)(x,y)&=\bigvee_{z\in N(y)}\big(A(x,z)\land B(z,y)\big).
\end{aligned}
\tag{1}
$$

The first forbids an opposed pair of arrows. The second tests for a two-step path through a point in the closed incoming neighborhood of its destination. The neighborhood always comes from the original graph $E$, even when both input tables are later products.

For a transitive set $X$ use membership as the arrows. Call an enlargement from $S$ to $Y$ **compatible** if it assigns every table $A$ on $S$ a table $A^+$ on $Y$ such that

$$
 A^+|_{S^2}=A,\qquad E_S^+=E_Y,\qquad
 (A\circ B)^+=A^+\circ B^+\quad(\circ\in\{\mid,\star\}).
 \tag{2}
$$

**Claim over ZFC.** For inaccessible $\kappa$ and $S=V_\kappa$, compatible enlargements to arbitrarily high limit ranks $Y=V_\theta$ exist iff $\kappa$ is strong.

Equivalently for existence, there is a transitive set $S$ containing $\omega$ as an element and closed under finite subsets, such that every set $u$ belongs to some transitive $Y$ closed under finite subsets, with $S\in Y$ and a compatible enlargement. Closure here includes the empty subset. One may strengthen both closure conditions to closure under $a\cup\{b\}$ for $a,b$ in the space. This is convenient for a fixed finite definition. The implications below work for either version.

The map may change with $Y$. All entries are fixed before products are compared. There are no pair, projection, witness-selection or truth operations in (1)–(2).

### What happens on the second round

Let $D$ apply one more path product with the original graph. Then
$$
 D(A)(x,y)=(A\star E)(x,y)
     = [\exists z\in y\ A(x,z)].
$$

In particular $D(D(A))(x,y)$ asks whether a two-edge descent from $y$ can end in row $x$ of $A$. For a row with a single hit at $0$, the second product hits $\{\{0\}\}$ even though the first misses it. The enlargement must agree at every round. More importantly, a positive answer for $D(A)^+$ supplies a point at which the very same $A^+$ is positive. This is the operation used for extender normality in §3.

## 2. Deriving coordinates from the products

**Boolean operations and transpose.** Put $C=E\mid E$. It is symmetric, so $C\mid C=\neg C$ and $C\mid(C\mid C)=\top$. Now $A\mid\top=\neg A$ and $\top\mid A=\neg A^{\mathsf T}$. This yields transpose, ordinary NAND and all pointwise Boolean operations. Write $A^{\mathsf T}$ for the transpose.

**Equality and repeated coordinates.** The product $((\neg E^{\mathsf T})\star E)(x,y)$ says some $z\in y$ is outside $x$. Negate it and intersect with its transpose. By extensionality this gives the identity matrix $I$. Now
$$
 (\top\star(I\land A))(x,y)=A(y,y).
$$
This is why the neighborhood includes $y$ itself. Transposition supplies $A(x,x)$. Thus a diagonal can be read as a unary test on either coordinate. For any two relations the test $\exists z\in y\ (A(x,z)\land B(z,y))$ is $A\star(B\land E)$. Reversing either input or the output is already available.

We need to combine two indices into one, and then use a product to recover either component. The usual Kuratowski pair puts the components two edges down. Here is a way to put both components just **one** edge down. It matters that the same construction work when a component is itself a marker.

Use disjoint sets of tags $I=\{0,1,2,3,4\}$ and $J=\{5,6,7,8,9\}$. For $a,b$ set

$$
 q(a,b)=\{a,b\}\cup\{\{a,i\}:i\in I\}
                 \cup\{\{b,j\}:j\in J\}.
 \tag{3}
$$

On a candidate code $p$ test
$$
 F_I(p,w)\quad\Longleftrightarrow\quad
 w\in p\ \land\ \bigwedge_{i\in I}\exists v\in p\ (v=\{w,i\}).
$$
Use $J$ for the other coordinate.

**Collision check.** On $p=q(a,b)$ the left test holds for $a$. For $w\ne a$ the five demanded sets are distinct. At most two can be the bare entries $a,b$. At most one can be a left marker, since equality $\{w,i\}=\{a,k\}$ forces $i=a$ when $w\ne a$. At most one can be a right marker if $w\ne b$. If $w=b$, no right marker can match because the tag blocks are disjoint. Thus at most four of the five sets can occur. The other side is symmetric. In particular this works for $a=b$. Five is a sufficient bound. I make no minimality claim.

**Compiling the tests.** Each fixed finite ordinal is recognized by a unary table using only $E$ and (1). Start with having no members. For $n$ require a member of each earlier type and no other members. To say $v=\{w,i\}$, test $w\in v$, the presence of a member of type $i$, and the absence of a $t\in v$ unequal to $w$ and not of type $i$. For the last test, first make the table on $t,w$ for the two conditions and then search in $v$. Thus $F_I,F_J$ are products too. Delete a match if there is a different match in $p$. This makes both decoders partial functions on arbitrary inputs, still correct on every (3). Write them as $L(p,w),R(p,w)$.

Given a table $A$, the pullback
$$
 B(x,p)=\exists w\in N(p)\ (A(x,w)\land L(p,w))
$$
is $A\star L^{\mathsf T}$. On $p=q(a,b)$ it is exactly $A(x,a)$. One can do the same on either argument and iterate it. Hence all binary tests on coordinates of a nested code are products, correct on actual codes. For the transfer argument no condition on how other codes are interpreted is needed.

As a check of the collision argument I tested every ordered pair from a pool built from the ordinals 0 through 11 by twice adjoining all doubletons with one member from the ten tags. The pool had 815 elements. All 664,225 pairs decoded correctly. In a separate test, I implemented the decoder using just the products on a 228-point transitive graph. It recovered all 144 designated pair codes, and the relation extracted by (4) agreed with its reference on all 51,984 entries. Both tests are in the companion script check_hit_products.py. Neither test establishes the large-cardinal or arithmetic claims.

## 3. Proof of the claim

**From a strong cardinal.** Choose $j:V\to M$ strong past the requested rank with $j(\kappa)>\theta$ and enough slack to have the relevant sets in $M$. Put $A^+=j(A)\cap Y^2$. For $x,y\in Y$ every $z\in N(y)$ still belongs to $Y$. Thus evaluation of every product agrees with evaluation in $j(S)$. This is where the restriction on the search matters. The set-indexed assignment can be obtained from a set extender. Use high ranks for the container formulation too.

**From an enlargement.** Fix $D=V_\lambda$ with $S\in D$ and $\mathrm{cf}(\lambda)>\omega$, and obtain $Y$ containing $D$ as a subset. Put
$$
 A\in U_a\quad\Longleftrightarrow\quad
 (A\times S)^+(a,a)=1\qquad(A\subseteq S,\ a\in D).
$$
The Boolean operations give ultrafilters, principal at old points. The matrix of a unary predicate remains independent of its second argument since repetition of coordinates is a product operation followed by negation. Similarly write $B\in U_{a,b}$ when $B^+(a,b)=1$ for $B\subseteq S^2$. These pair ultrafilters project to the indicated unary ones.

Here are details of the simultaneous use of three indices. Given $a,b,c$ use $d=q(q(a,b),c)$. Pull any predicates on any pair of the three coordinates back to a unary test on the code by §2. Their values under $U_d$ are exactly the values under the corresponding pair ultrafilters. The property that the required decoding paths all exist is itself a product test, true at $d$ on the large side. Intersecting with that property before using Boolean laws avoids relying on the behavior of partial decoders off valid inputs. The same works for repetitions, since equality is a product test. In particular no inconsistent triangle of equality or membership comparisons can occur.

Use terms $(g,a)$ with $g:S\to V$ any set function. Compare $(g,a)$ and $(f,b)$ by whether the relation $g(x)=f(y)$ or $g(x)\in f(y)$ belongs to $U_{a,b}$. The preceding intersection argument gives equivalence and substitution, changing one representative at a time. Equality on a repeated coordinate is literal equality of the two small arguments almost everywhere, since the diagonal is preserved. Rewriting two terms over $q(a,b)$ by the two decoders, with a default on failures, does not change them. Indeed the graph of each decoder is preserved and is correct at the actual pair. Thus every finite list has a common index.

Łoś follows by induction at a common index. For an existential witness at another index, move to the pair index, apply induction, then project the existential predicate back. In more detail, the chosen coordinate decoder at the pair pushes the pair-index ultrafilter forward to the original unary ultrafilter, by the unary pullback formula of §2. In the reverse direction Collection and Choice select witnesses on the accepted small inputs. This gives an elementary constant map $j$ into the quotient. It is set-like since a predecessor of $(g,a)$ can be represented on a common index by a function taking values in $\bigcup\mathrm{ran}(g)\cup\{0\}$ after modification off an accepted set. There are set many such functions and indices.

**The key step.** Write $s_b=(\mathrm{id},b)$. If $(g,a)\in s_b$ in the quotient, let $A(x,z)$ be the table for $g(x)=z$ on $S^2$. Transitivity of $S$ gives $D(A)(x,y)\iff g(x)\in y$. Consequently
$$
 D(A)^+(a,b)=1
 \quad\Longrightarrow\quad
 \exists c\in b\quad A^+(a,c)=1.
$$
The latter says precisely $(g,a)=s_c$. Conversely $c\in b$ implies $s_c\in s_b$ by preservation of $E$. So the seed diagram is a transitive copy of $D$, even before collapse. This is stronger than preservation of all finite Boolean combinations of point observations.

**Well-foundedness.** At old $a$ the term $s_a$ is the constant term for $a$. In particular $j(\omega)=s_\omega$ has exactly the standard naturals as elements. If $(g_n,a_n)$ descended, the list $v=\langle a_n:n<\omega\rangle$ would belong to $D$ by cofinality. The transitive seed diagram preserves bounded formulas, so $s_v$ is internally the sequence of $s_{a_n}$. Apply the $n$th function in $j(\langle g_n:n<\omega\rangle)$ to the $n$th entry of $s_v$. These values give an internal descending sequence since the internal naturals are standard. This contradicts Foundation.

After collapse $s_b=b$ and $D\subseteq j(S)$. With $\kappa=S\cap\mathrm{Ord}$ we have $j(\kappa)\ge\lambda$ and every smaller ordinal fixed. Taking arbitrarily high $\lambda$ proves strongness. The use of class notation here can be replaced by the set system of ultrafilters and the associated set-extender formulation.

The reconstruction is related to [Trevor Wilson, Definition 2.2 and Lemma 2.6](https://arxiv.org/pdf/1907.00284). The point of this version is that the arity never exceeds two for the tables and the bounded projection and coordinate operations come from the same two products. For prior work on three-variable pair recognition see [Formisano, Omodeo and Policriti](https://www.sciencedirect.com/science/article/pii/S0304397504001793). I have not established novelty for the gate or the coding.

## 4. How many tables must we generate?

There are two different meanings of "generate the questions." They have different answers.

### Inside the small space

Suppose $S=V_\kappa$ and fix any family of at most $\kappa$ tables on $S$ before seeking an enlargement. Close under (1), adding $E$. Even permitting old vertex parameters and finitely many additional finitary constructions gives at most $\kappa$ tables on taking all finite expressions. For (1), **strong unfoldability of $\kappa$ already suffices** to enlarge this entire algebra to any desired rank.

Indeed, take a transitive $\kappa$-model closed under sequences of length $<\kappa$ containing $S$ and all these tables. Obtain it by the elementary hull and collapse construction, including all their transitive closures, of total size $\kappa$. A strong unfoldability embedding $j$ reaching past the requested rank gives $j(A)\cap Y^2$ simultaneously for all these tables. The proof of (2) is unchanged. For this conclusion the required equations are those of the local product. Arbitrary extra constructions need not commute with restriction.

This is an upper bound for a precise weakening. It does not rule out adaptive choices that must respect a previously committed assignment, or every conceivable finite coding. It shows why simply closing a few preselected seeds under these products will not detect the intended jump. Even all the parameters in $S$ do not fix this.

**In fact the small-family version has a converse.** Fix inaccessible $\kappa$. Suppose that for every prescribed subalgebra of cardinality at most $\kappa$ containing $E$ there are compatible enlargements to arbitrarily high ranks, only required on that subalgebra. Then $\kappa$ is strongly unfoldable, in the closed $\kappa$-model convention.

To see this, choose a transitive $\kappa$-model $M_0$ closed under sequences of length $<\kappa$, containing $S$. Use the tables on $S$ belonging to $M_0$. This is a subalgebra by Separation there. Repeat §3 with only the functions with domain $S$ belonging to $M_0$. All comparisons and pullbacks needed for these functions are in the algebra. The existential step uses Collection and Choice in $M_0$. The list of functions in the descending-chain argument is in $M_0$ by its external closure, while the list of indices is carried by the large seed diagram as before. The resulting embedding of $M_0$ has critical point $\kappa$ and contains the requested rank in its target. If a given $\kappa$-model $N$ lacks $S$ as an element, take $M_0$ containing $S,N$ as elements using a closed hull and collapse, including their transitive closures. Restrict the embedding to $N$. Its target $j(N)$ contains every seed since $S\subseteq N$ and the seeds lie in $j(S)$. Thus the difference between every prescribed small subalgebra separately and one assignment on the whole algebra recovers the two different cardinal properties. In particular the map is allowed to change between prescribed small subalgebras.

### From a larger surrounding graph

In the ambient universe we can generate **each** table on $S$ from $E$, the products with a vertex parameter as the search center, and **one outside vertex**. Use
$$
 r_A=\{q(x,y):(x,y)\in A\}.
$$
For any pair of vertices $x,y$ ask
$$
 \exists z\in N(r_A)\quad
    \big(L(z,x)\land E(z,r_A)\big)\land R(z,y).
 \tag{4}
$$
Here $L,R$ are the two decoders. For this outer calculation write $A\star_r B$ for (1) with $N(r)$ in place of $N(y)$. This alone makes a vertex available as a parameter. Indeed $(I\star_r\top)(x,y)$ tests $x\in N(r)$, and $(E\star_r\top)(x,y)$ tests whether $x$ has a successor in $N(r)$. The first test minus the second singles out $x=r$. Every other member has successor $r$, and $r$ has no successor there by acyclicity. To obtain the mask $x\in r$, use $E\star_r B$ with $B(z,y)$ this singleton test on $z$. Thus the first input table in (4) is obtained by Boolean products, and (4) itself is a product centered at $r_A$. The edge guard discards $r_A$ itself. On the actual members of $r_A$ decoding is exact. Thus (4) reads $A$ and its recipe is independent of $A$. The parameter still carries its data. The same construction works for any column $r$, giving a table $B_r$ even if some members of $r$ are not valid codes.

Consequently one can state the full enlargement law by asking only about these generated $B_r$ with $r\subseteq S$, provided all such columns in the ambient universe are available. This works since $q(x,y)\in S$ for $x,y\in S$. It is important that the holder $r$ need not itself be in $S$. On $V_\kappa$ the available external holders live within one extra power-set step.

In this version no one declares which vertices encode functional relations, projections or bit combinations. Test every pair of generated tables. The witness row in §3 is the very same construction (4) applied to the column of codes for $g(x)=z$. The question "is its output in $y$?" is generated one step later by $D$. The amount of arbitrary information in the holder is the limitation of this construction.

## 5. Finite graph version

This version removes the previous enumeration of all families of extension profiles. There are no independently supplied Boolean matrices. The only matrix input is adjacency. The cost is an outer search over a whole level, several fixed conditions on columns, and stability as more points appear.

### Board and recipes

Take a finite acyclic graph with nonempty nested vertex lists $X_0\subseteq\cdots\subseteq X_n$ and final vertex set $X_n$. Write $x\in a$ for $E(x,a)$ and call the predecessors of $a$ its column. Distinguish $0,h,S\in X_0$. The actual predecessors of $h$ form a strict linear order by the arrow, starting with $0$. Each list meets it in an initial segment, strictly longer than the preceding one.

Start with the arrow table. Combine tables by (1). For the **outer** construction only, the second product may also search $N(r)$ for an available vertex $r$, or the entire next list. In other words the search domain is the moving neighborhood, a named neighborhood, or the whole next level. The local enlargement law (2) only asks to preserve the two original products.

Read fixed graph tests one level at a time. An arrow or equality is literal. Each "some" or "every" vertex at level $i$ ranges over $X_{i+1}$ and continues there. In $\star$ at $i$, look for $z$ on $X_{i+1}$ in the indicated neighborhood and read the two input tables there. Use the same level on both sides of a Boolean connective, including $\mid$. A test costs its maximum nested search depth. Test only when it fits. A parameter is available from its first appearance onward.

### Requirements

1. **Column shapes.** At zero require distinct columns for distinct points, an empty $0$, a member with no predecessor in the column for each nonempty column, and columns for $a\cup\{b\},\bigcup a,\mathcal P(a)$ for every $a,b$. At $z$ these three patterns are $z\in a\lor z=b$, $\exists y\in a\ z\in y$, and $\forall t\in z\ t\in a$. Require $h$ to be a transitive ordinal containing $0$, closed under successor, with every nonzero member a successor.
2. **Keep one hit.** For each outer table recipe of construction height at most $n$ and each column $a$, form a column of pairs choosing exactly one positive entry in each nonempty row indexed by a member of $a$, and no other entries. This is tested at all levels with the parameters and $a$ present and room for the test. The parameter slots may use any vertices already present. The selected graph is itself a vertex available for further recipes.
3. **Enlarge.** At zero require $S$ transitive, containing $0,h$, and closed under adjunction $a\cup\{b\}$. For every $u$ require a transitive adjunction-closed $Y$ containing $u,S,0$, with one assignment $G$ witnessing (2) on the tables (4). The assignment must be chosen before testing the input columns. See the exact convention below.
4. **Retain answers.** For each preceding test and each of its constituent tests, with free inputs present, require its bit at level $i$ and at level $i+1$ to agree whenever both fit. Include the constituent table entries. All choices of the free inputs from $X_i$ are used. This compares answers within a single board. Different heights may use different boards.

**Coding conventions.** All columns inside these tests are named by vertices. Ordinary graph-of-function records in the requirements use Kuratowski pairs $[a,b]=\{\{a\},\{a,b\}\}$, expanded through the column patterns. Formula (3) is only used to prove the range of the decoder in (4). An ordinal here means a transitive column strictly linearly ordered by membership. In rule 2 use the test that there exists a column $g$ all of whose members are pairs $[x,y]$ with $x\in a$ and positive table entry, with no two different outputs at a given input, and with an entry whenever $x\in a$ and some entry at $x$ is positive. Use a fresh parameter slot at each named search, allowing repeated values. Construction height counts both products, starting at zero for $E$. Search depth counts only $\star$ and quantifiers. Thus even the depth-zero Boolean part has a finite size bound. Include the predicate $[x,y]\in g$ in the pair convention and in rule 4, expanded with membership tests for the Kuratowski code.

For clarity one can implement rule 3 by the following fixed list of conditions. Take $G$ to be a column of records $[r,[x,y]]$. Put $A_r=B_r|_{S^2}$ using (4), and $A'_r(x,y)\iff [r,[x,y]]\in G$ on $Y^2$. The following quantifiers over $r,s,t$ are over named subcolumns of $S$. Compare tables on their indicated squares by checking every pair of points.

* $A'_r$ agrees with $A_r$ on $S^2$. If $A_r=A_s$ then $A'_r=A'_s$. If $A_r=E_S$ then $A'_r=E_Y$.
* For each $\circ\in\{\mid,\star\}$, if $A_t=A_r\circ A_s$ on $S$ then $A'_t=A'_r\circ A'_s$ on $Y$.

These are fixed graph conditions. In (4) use the fixed unary numeral tests, decoder formulas and the products from §§2 and 4, with guard $z\in r$ as written. All displayed subcolumn, pair and function conventions may be expanded with fresh variables, using membership equivalences for the columns, explicit existence for defined outputs, and Boolean combinations of ordinary guarded quantifiers. Choose one such fixed expansion throughout. Different expansions can change small heights.

Write $F_*$ for existence of a passing graph at every positive height. All checks use finite data and can be implemented by primitive recursion. The choice of graph can be very expensive. The small size of the two products gives no useful upper bound on the first passing size.

### Why an external finite graph does not trivialize the hit

Consider, in isolation, one level with a bound $y$ and no visible $z\in y$ for which $A(x,z)$ is positive. At the next level a new $z$ may supply that hit. A stable positive answer has to acquire a witness within the allowed next step. A stable negative answer has to survive every later applicable check. In the earlier compactness counterexample every queried bound was genuinely finite in the infinite source problem, so a single finite fragment could be closed under **all** its members. Here the depth convention only calls for witnesses and continued agreement. The tests inside a board do not interpret every internal column by a closed finite transitive set.

## 6. Arithmetic transfer

Let $T_s=\mathsf{ZFC}+\text{“there exists a strong cardinal”}$. My proposed calibration is

$$
 \mathsf{PA}\vdash F_*\ \longleftrightarrow\ \mathrm{RFN}^{\rm arith}_{\Sigma^0_1}(T_s).
$$

This is an argument for the uniform statement. I have not formalized the proof generators in PA or mechanically checked the claim.

### Removing the finite bounds

Read rules 1–3 in ordinary first-order logic without levels, with an instance of rule 2 for each outer recipe. To derive ZFC it suffices to see that every first-order binary relation in the point language with parameters has a recipe. There is a useful noncircular proof. The elementary column rules already suffice for all fixed finite sets and the decoders in §2. No Separation or Replacement was used in their construction.

Represent a tuple by nested (3), starting with a single point. Build a unary truth table at the tuple code. Membership and equality pull back along decoding paths. Parameter tests use the singleton masks from §4. For example a test at a specific argument is a full search restricted by its singleton mask. Boolean operations were shown above. For an existential extension, if $T(d)$ is the child table at the longer code, test
$$
 \exists d\quad L(d,c)\land \big(\mathrm{dom}(R)(d)\land T(d)\big).
$$
Here $c$ is the parent code and $\mathrm{dom}(R)$ tests whether the right decoding exists. This is an outer product with full search, after a Boolean product. More explicitly use $L^{\mathsf T}$ as the left input, put the unary child condition on the first coordinate of the right input and ignore the output’s second coordinate. To ensure correctness even on inputs other than literal (3), do the induction for **all** points that decode through the required length. Partial functionality makes their values unambiguous, and (3) supplies an extension by every possible next point. For two free variables finish with the full search for $d$ with $L(d,x),R(d,y),T(d)$, absorbing $T$ into one input. For unary formulas use the same value in both positions. One can always add a dummy free variable. This supplies a recursive translation of formulas to recipes.

Selection on the diagonal $x=y$ restricted by a formula gives Separation, since taking the union of the graph of selected Kuratowski diagonal pairs twice gives the selected set. For a functional relation rule 2 gives its graph on a specified set. Separate the range inside its double union for Replacement. Choosing a hit on the membership relation in reversed order gives Choice. Rule 1 gives the remaining axioms. Thus §4's holders $r_A$ exist by ordinary set formation, and by (4) the single $G$ of rule 3 defines a compatible assignment on all tables. The container proof in §3 gives the cardinal. Conversely ZFC gives every selection instance by Collection and Choice, and a strong embedding supplies $G$ by restricting to $Y$ and taking the set of all required records.

### Obtaining boards

For a specified numeral $n$ there are finitely many outer recipe shapes of construction height at most $n$. Replace parameters by variables and expand the recipes into first-order formulas. Take the finite list of fixed checks, these selection checks, and all their subformulas, including tests with a guard for membership in the chosen neighborhood. Universal quantifiers may be written as negated existential quantifiers.

Work in $T_s$ with $h=\omega$ and the actual source $S=V_\kappa$. Begin with the designated vertices. At every step, for each formula on the list beginning with an existential, and each tuple from the current finite list, add one witness if it is true. Include the expanded search tests for products in this instruction. Complete the initial segment of natural numbers through any newly requested natural, and add one more. Induction on remaining depth shows that every test agrees with the true evaluation at every level where it fits, hence also with the next evaluation when it fits there. Actual membership restricted to the final finite list is acyclic.

This is one proof per numeral, obtained by expanding finite lists of formulas rather than using a truth predicate. Building the finite lists, instantiating the corresponding axiom schemes and unrolling the construction are primitive recursive syntactic procedures. Their intended output is a $T_s$-proof of the existential arithmetic instance for that numeral. Uniform reflection then supplies the witnesses for all heights.

### Extracting soundness

Here is the converse proof in sufficient detail to locate the uniformity issue.

1. Translate a given $T_s$-proof to a proof from a finite list of the unrestricted premises. Compile each varying scheme instance as above. The large-cardinal derivation is fixed. The single-index construction in §3 uses a fixed menu of products. It does not ask for an infinitary scheme of tuple operations.
2. Introduce Boolean relation symbols for the subformulas of those premises and their recipes. Use universal defining clauses for atomic and Boolean tests. For an existential bit, a true child implies a true parent, and a true parent has a child chosen by a witness function. Require the premise roots. These are universal clauses in a finite language with functions. For a board with sufficient depth, read each bit at the earliest level containing its arguments. Stability lets one read it later with identical value. Choose the witness at the next level. Conversely, for a child with an extra argument appearing later, start the parent at that later level and shift the child one level using stability. With a reserve for subformula depth and that shift, all these clauses hold on early tuples. Fill unused functions arbitrarily.
3. For the reflection conclusion use the equivalent task of extracting a real finite accepting register computation from a proof that it halts on a numeral input. Translate the conclusion to an existential history with time and value bounds $t,b\in h$, columns of state and register entries, and checks of start, uniqueness, transitions and acceptance quantifying only over the initial segments through $t,b$. Use the order on $h$ with the no-intermediate-point test for successor. Pair entries are fixed point formulas. Such a translation is provable from ordinary set theory. Add the negation of this conclusion to the finite list of premises.
4. If the machine does not accept, that negation can also be evaluated on the board with true root and stable subtests on early tuples. This last assertion requires care, since it is **not** in the list for rule 4. For valid bounds the actual finite prefixes through $t,b$ are already complete at first appearance of the bounds. Assign bits for history entries by reading the pair membership tests **once** on the entire prefix for those parameters. The necessary entry tests are fixed formulas. They can be included as constituents of the graph-of-pairs conventions in rules 2 and 3, using nested pairs of lengths two and three and the corresponding membership atoms. Equivalently use separate state columns and one binary time-value column per register, so that only $[x,y]\in g$ and point membership are required. Read the bounded subtests by calculation on the complete prefixes. For invalid bounds use the failed leading guards. In more formal detail, keep the bounded checks under the guard $t,b\in h$, using guarded predicates for their subformulas, false off that guard. A quantifier over a prefix tests the guard on its argument before reading the child. A true bounded existential and a failed bounded universal have witnesses within the already complete prefix. The negative history assertion says that every proposed leading tuple fails. This is true on all early tuples because otherwise those actual prefix bits would give a real run. Consequently its guarded universal clauses admit the same early interpretation. There is no assumption that an arbitrary point of the graph codes a genuine history.
5. The translated proof gives a pure first-order refutation. A Herbrand expansion with equality supplies a finite propositionally inconsistent family of ground instances. Choose a board of height exceeding the largest recipe construction height used, the largest ground term depth and a reserve for the longest expanded test and shifts, taking the sum plus a fixed margin. Each witness function costs at most one level. Induction on term depth places the relevant tuples early enough. The board satisfies all the inconsistent ground instances, a contradiction.

For the underlying machinery see [Quinsey, Chapter II](https://arxiv.org/pdf/1904.10540) and [Buss on Herbrand's theorem](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/herbrandtheorem/paper.pdf). This approach uses first-order proof transformations on a finite proof. The remaining audit includes the syntactic bounds, guarding and the verification of the numeral proof generator in PA.

## 7. Where this leaves the program

The algebraic core is a reversed NAND and a two-step path test over the closed incoming neighborhood of one vertex. Together they generate Boolean operations and the operation that extracts a new witness. Table coordinates and pair decoding need no additional primitives. The path product with outer bounds and parameters generates the tests for set formation.

The restriction in §4 is substantial. A fixed small family of seeds followed by arbitrarily many finite rounds on the same source is within reach of strong unfoldability. The current construction escapes that bound by using external columns, and those can encode arbitrary relations. The finite board still simulates considerable set theory, including a form of unrestricted quantification. It is not yet a canonical finite table whose growth alone gives the desired reflection.

A potentially useful next experiment is to require extensions for successively larger collections of holders while keeping all old answers. What matters would be the strength of the **coherence** requirement. A family of at most $\kappa$ holders fixed in advance remains covered by the small-algebra argument, while a strategy which implicitly gives a single global assignment risks restating the original requirement. Any intermediate proposal should identify precisely which earlier answers constrain later moves.
