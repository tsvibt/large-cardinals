> **Provenance.** Imported 2026-12-31. Source: branch cardinals/deletion-supercompact, commit 4cc61ff2e11b, path jobs/2026-12-31-deletion-supercompact/maps.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# Ordering the possible seeds of small embeddings

31 December 2026 · Paper argument for review. The logical and rank-interpretation prerequisites are the project's [sets note][S] and [embedding note][E]. The additional array requirement is stated in §5.

The obstacle in the [old supercompactness reduction][C] was to find a well-orderable set of candidate seeds on which a normal fine measure concentrates. Here a candidate is specified by one jump's endpoint. To order the candidates one must **not** assume that the interpreted point order is a well-order. A test using two special cuts makes the minimum argument work.

## 1. The precise conclusion sought

For $\kappa\le\tau$ ordinals let $P_\kappa(\tau)$ be the subsets of $\tau$ of order type less than $\kappa$. Work in the ZF interpretation at the final past cut $n$, and let $\kappa$ be the height belonging to an earlier past cut $m$ as in [E, §§6–7][E]. We seek, for each ordinal $\tau\ge\kappa$, a normal fine $\kappa$-complete ultrafilter on $P_\kappa(\tau)$ containing a well-orderable family. Completeness refers to intersections of ordinal-indexed sequences of length below $\kappa$ and normality to the regressive-function criterion. These suffice for the ZFC trace argument.

Work in the classical calculus of [S, §§2–6][S] and [E, §§2–4][E]. The **ambient language** quantifies over all current objects, points and auxiliary jumps. In it $H_d$ restricts to objects low at $d$, points below $d$, and real jumps with endpoint below $d$, plus the dummy. The set interpretation $N_d$ uses well-founded representatives modulo bisimulation in $H_d$. Whenever the notation $N_d$ occurs in a formula, it abbreviates that fixed translation. The formula exists even at an arbitrary point $d$ where no set axioms are promised. The graph $D(g,u,v)$ below is the ambient local action of [E, §3][E]. We use only the actual jump sort of **good** rows fixing the numerical base, plus its dummy. In particular a real jump is determined by its endpoint. The law that endpoints are injective is a primitive clash on any pair of real jumps with equal endpoints at any query, including after transport.

## 2. Two tests on points

Use the following **ambient**, unrelativized formulas, where $E(x,u)$ says that $u$ is a raw child of $x$.
$$
\begin{aligned}
 \mathrm{Bad}(z)&\iff \forall x\, (E(z,x)\to\exists v\,(E(z,v)\land E(x,v))),\\
 W(x)&\iff \neg\exists z\,(\mathrm{Bad}(z)\land E(z,x)),\\
 R(d,y)&\iff \forall u\,(E(y,u)\leftrightarrow
         (\mathrm{low}(u,d)\land W(u))),\\
 \mathrm{Basic}(b)&\iff \forall d<b\ \exists y\ (\mathrm{low}(y,b)\land R(d,y)).
\end{aligned}
$$
In particular $R(d,y)$ implies $W(y)$. If a bad row contained $y$, it would contain a child of $y$, whereas every such child satisfies $W$. No foundation, transitivity or choice property of ambient objects is needed.

Fix a formula $P(d;p)$ on points with parameters $p$ in the ambient language. It may use Basic. Write $\mathrm{Strong}_P(t)$ for the following sentence with parameter $t$. For every $b<t$ and $p$ in $H_t$ there is an object $z$ low at $t$ with
$$
 \forall y\quad \big(E(z,y)\ \longleftrightarrow\
 [\mathrm{low}(y,b)\land
  \exists d<b\ (\mathrm{Basic}(d)\land P(d;p)\land R(d,y))]\big).
$$
This is **one** small-row test specialized to $P$, with the biconditional evaluated in the full language. We shall choose $P$ without any mention of $\mathrm{Strong}_P$.

**Minimum lemma.** Call $b$ eligible for $P,p$ when
$$
 \mathrm{Basic}(b),\qquad P(b;p),\qquad
 \exists t>b\ (\mathrm{Strong}_P(t)\land p\text{ belongs to }H_t).
$$
If any point is eligible, the eligible points have a least one.

Indeed fix an eligible $b$ and a witnessing $t$. Suppose there is no least eligible point. Apply the displayed Strong test at guard $b$. Every $d<b$ satisfying Basic and $P$ is eligible, with the same ceiling $t$. There is at least one such $d$. By Basic at $b$ the row $z$ has a child $y$ coding $R(d,y)$. All its children satisfy $W$. Moreover, for **each** such $y$ with witness $d$, choose an eligible $d'<d$. Basic at $d$ gives $y'$ low at $d$ with $R(d',y')$. Then $y'$ satisfies $W$, so $E(y,y')$, and also $E(z,y')$ because $d'<b$ and $y'$ is low at $b$. This makes $z$ bad, contradicting the existence of a child satisfying $W$. This argument uses nested existential eliminations. There is no recursive selection along a descending sequence.

## 3. Why both tests hold at upper cuts

Let $A$ be a past column and $T$ the query column. Put $c=c_A$ and $a=e(A,T)c_A$, as in [S, §3][S]. Then both Basic and $\mathrm{Strong}_P$ hold at $c$ and at $a$, for any fixed $P$ as above. The result at $c$ follows from the external-parameter small-row scheme of [S, §5][S] applied to the two displayed row definitions. To transfer it to $a$ we need this refinement of the Tarski–Vaught argument.

Expand each $H_d$ by a finite list of relation symbols, interpreted by restrictions to its domain of fixed **ambient** formulas. The defining formulas have no dependence on $d$ apart from any explicit free variables in the argument list. In this expanded language the proof of $H_c\prec H_a$ works unchanged, as a scheme. In the Tarski–Vaught test, replace the new atoms by their full defining formulas, relativizing only the original structural quantifiers of the matrix to $H_a$. The comparison words $I,J$ of [S, §3][S] agree on the required query prefix, the parameter $a$, and the old parameters below $c$. Transport the existential witness by $I$ and the denial of a low witness by $J$. As in that proof the first witness is below $Jc$ and the two matrices there are identical. Covariance applies to the **whole translated formula**, so no absoluteness assumption about newly introduced predicates is used. Increase the prefix rank to include all these translated tests. This also works for auxiliary jumps by [E, §1][E].

Use the predicate $R(d,y)$ for Basic. For Strong use a single predicate on $(b,p,z)$ which is the full biconditional with its universal quantifier over $y$. The outer quantifiers of Basic and Strong are precisely the quantifiers relativized to $H_c$, then to $H_a$. This distinction matters. We are not asserting that $H_a$ has comprehension for arbitrary parameters outside $H_a$ or that $W$ here agrees with well-foundedness computed there.

These finite schemata at upper cuts are ordinary derived lemmas on the corresponding array with that past column. The special case of two past columns uses each lemma separately, retaining the respective past column, with the usual bound increase for cuts of proofs.

## 4. A definable, well-orderable family

At a designated final lower cut $n$ use the results of [S, §§5–6][S] for $N_n$ with the enlarged language of [E][E]. We can form subsets of a given set, and relations on a given square, by any fixed ambient formula on representatives invariant under interpreted equality in the arguments being selected. Indeed, take a representative of the set or square and apply the external-parameter small-row scheme on its children. The selected row is well-founded and represents precisely the desired subclass. All our outside quantifications are formula translations in this language.

Fix ordinals $\kappa\le\tau$ in $N_n$, represented below $n$. For a point $b>n$ and $z\in P_\kappa(\tau)$ there, define $L(b,z;n,\kappa,\tau)$ as follows.

* Require a real auxiliary jump $g$ with $B(g)=b$ and a point $d<A(g)$ with $g(d)=n$.
* Require that an ordinal $\xi<\tau$ belongs to $z$ exactly when there exist an object $u$ low at $d$ representing an ordinal according to $N_d$, and an object $v$ low at $n$ representing $\xi$ in $N_n$, with $D(g,u,v)$.

This is a fixed ambient formula. Use all ordinals $\xi<\tau$ in the equivalence. No choice of representatives is involved. The first bullet determines $g$ uniquely by the ordered row property and then determines $d$ by strict increase. Thus there is at most one set $z$ per $b$ by extensionality. No elementarity or totality assumption about arbitrary candidates $g$ is needed.

Now specify the one formula used in Strong:
$$
 P(b;n,\kappa,\tau,X)\iff b>n\ \land\
 \exists z\in X\cap P_\kappa(\tau)\ L(b,z;n,\kappa,\tau).
$$
The set quantifiers here are interpreted at $n$ and the argument $X$ is a representative below $n$. Define
$$
 Q(b)\iff b>n\ \land\ \mathrm{Basic}(b)\ \land\
                \exists t>b\ \mathrm{Strong}_P(t).
$$
For any legitimate $X$ the parameters of $P$ belong to $H_t$ whenever $t>b>n$. Thus the eligible points of §2 are exactly those satisfying $Q(b)\land P(b;n,\kappa,\tau,X)$. This is why the choice of $P$ precedes the definition of $Q$.

Let $F$ be the subset of $P_\kappa(\tau)$ given by
$$
 z\in F\quad\longleftrightarrow\quad
 \exists b\ \big(Q(b)\land L(b,z;n,\kappa,\tau)\big).
$$
Existence is by the external separation just discussed. For each $z\in F$ there is a least witnessing $b$, by the minimum lemma with $X=\{z\}$. The comparison of least witnesses defines a relation on $F^2$, so again gives a set in $N_n$. It is a strict linear order by the uniqueness per endpoint. Every nonempty $X\subseteq F$ in $N_n$ has a least element under this order, by the minimum lemma with this $X$ itself. Thus **$F$ is well-orderable in $N_n$**. Points and jumps as such need not be sets there. The order is coded by selecting ordered pairs of sets.

The definition of $F$ did not refer to itself or its well-order. In particular Strong has no occurrence of $Q$, $F$, or Strong in its defining predicate. The definition of $L$ uses the independent rank-interpretation formulas $W_d$, bisimulation and interpreted ordinalhood. None of them uses the family.

## 5. Transporting the family to the common comparison

Take the past columns for $m,n$ as in [E, §§5–7][E]. Define $\kappa$ by the height of the $m$ part inside $N_n$. Write $\Psi(n,\kappa,\tau,F)$ for the ambient defining equivalence in §4, including that $F\subseteq P_\kappa(\tau)$ in $N_n$. This is a single formula with representatives below $n$ for the set parameters. The following order of logical operations is important.

1. Prove §4 first, as a fixed derivation with $n$ a designated lower cut and arbitrary $\kappa,\tau$ below that cut in the interpreted sense. The small-row instances and elementary logic suffice. This proof makes no use of the comparison for the new conclusion.
2. To prove the measure assertion, refute a **strengthened** counterexample with raw witnesses to all of the following in its positive matrix at an initial ordinary column $C$. Give $\kappa,\tau,F$ with the stated height and ordinal conditions, $\Psi$, and the assertion that $F$ is well-orderable. Include a denial that there is a fine normal $\kappa$-complete measure containing some well-orderable family, and include a rank height $\gamma$ and rank sets with ample room for $\kappa,\tau,F$, a witnessing order, the relevant iterated power sets, all measures and test functions. One can use a limit $\gamma>\tau+\omega\cdot 2$ with additional room for the tuple and all its required ranks. These existential enrichments follow from the original counterexample in ordinary proof logic by §4 and the rank axioms. Thus by cut it suffices to refute the strengthened list. This does **not** infer a literal positive test from a classical existence proof at the current column. A positive existential on the strengthened list provides all its witnesses simultaneously. Formula conjunctions on that list are split by the positive conjunction rule.
3. Carry the list by ordinary passage to $T$, waiting the fixed number of edges required for the mobile records in [E, §4][E]. Use the list of formulas in [E, §§5–7][E], including the rank, satisfaction, equivalence and membership tests. Carry $F$ as an actual parameter. Include the finite universally closed small-row instances for the subsequent rank comparison as in [E, §6][E]. If needed use the compression rule on each derived lemma's rejected denial to install its double negation in the block before the two transports. Universally closed lemmas here concern the designated cuts, so their ordinary passage agrees with those cuts. Choose $q$ above every transported rank, in particular the ranks of $\Psi$ and the denials.

Here is the **additional interface** needed from the finite construction. The original comparison $KI,KJ$ with a possible modified $K$ gives a common query with the same mobile-transfer calculation as in [E, §5][E]. There is an additional passage $L_0$ from that query to a query with a sufficiently long private ordinary block for classical refutations. The source and target assignments now include this final passage. Require the following at the new query.

* The paired cuts $n_0,n_1$ and actual auxiliary jump $g$ have $n_0<A(g)$ and $g(n_0)=n_1$. The paired parameters, including $F_0,F_1$, satisfy the local graph condition there. The two-record implications hold for fresh inputs. These are the old comparison properties, with the jump copied to $g=L_0\cdot J$.
* There are past columns $X<Y$ in the private array with upper cuts $\theta=e(X,T^*)c_X$ and $\beta=e(Y,T^*)c_Y$, respectively, where $T^*$ is the new query column, and
$$
                 n_1< B(g)=\beta<\theta.
$$
In the intended construction $c_Y=B(J)$ and $L_0$ acts on that point by $e(Y,T^*)$. The auxiliary array has all its usual reserves needed for [S, §§3–5][S], so §3 here applies.
* The positive matrices transported from $T$ and the exactness assertions still hold at the chosen prefix of $T^*$. The block length covers the proof costs for §3, the classical deductions below and the original [E, §§5–7][E]. The geometric inequalities and identifications with designated cuts persist under passage and common exterior transports.

These are obligations about array geometry, distinct from the ordering argument. The private block may have new designated past columns. The previously transported formulas are used with their explicit assignments, not by reinterpreting their old cuts as these new designated cuts.

At the new query work in the bounded classical inference of [E, §5][E]. The first upper-cut test gives $\mathrm{Basic}(B(g))$ by §3. The other gives $\mathrm{Strong}_P(\theta)$, hence $Q(B(g))$ for the high family. In this application $n=n_1$ and every set parameter in $P$ is represented below $n_1$. In particular the formula selecting $F_1$ has no need to name either upper cut.

By [E, §§6–7][E] the low universe is the actual $V_\lambda$ of the high universe, with
$$
 \kappa_0<\bar\gamma<\lambda<\kappa_1,\qquad
 j: V_{\bar\gamma+1}\longrightarrow V_{\gamma+1},\quad
 \mathrm{crit}(j)=\kappa_0,\quad j(\kappa_0)=\kappa_1.
$$
Here $\bar\gamma,\gamma$ are the low and high versions of the chosen rank parameter. The graph of the low-to-high action on all old classes is available as a formula $h$, whose restriction to the stated source rank is the set $j$ in the high universe. It preserves and reflects interpreted membership on all old classes. The paired parameters and local graph condition give
$$
 j(\tau_0)=\tau_1,\qquad j(F_0)=F_1.
$$
This uses $F$ as a parameter in the graph calculation, not an assumed absoluteness of its external definition. In particular $\Psi(n_1,\kappa_1,\tau_1,F_1)$ is supplied by the **high-side transported assumption** even though arbitrary exterior witnesses to $\Psi$ need not themselves be transported from the source.

Inside the high universe put $z=j\,''\tau_0$. This belongs to $P_{\kappa_1}(\tau_1)$ because $\tau_0<\lambda<\kappa_1$. We claim $L(B(g),z;n_1,\kappa_1,\tau_1)$. The unique preimage cut is $n_0$. Every $\xi<\tau_0$ has an old representative there, and its image supplies the required membership of $j(\xi)$. Conversely a witness representing an old ordinal $\xi$ with $h(\xi)\in\tau_1=h(\tau_0)$ satisfies $\xi\in\tau_0$ by reflection of membership for **all** old inputs. Thus its image is in the set restriction $j\,''\tau_0$. This verifies exactness even for fresh representatives. By $\Psi$,
$$
                        j\,''\tau_0\in F_1=j(F_0).
$$

## 6. The derived measure

Continue in $N_{n_1}$. Form the set
$$
 U_0=\{A\subseteq P_{\kappa_0}(\tau_0)\mid
                       j\,''\tau_0\in j(A)\}.
$$
All relevant subsets, functions and sequences on the small side belong to $V_{\bar\gamma+1}$. The same is true of $U_0$ once formed by separation in the high universe. For example the carrier is a subset of $\mathcal P(\tau_0)$, a measure is a subset of the power set of the carrier, and regressive functions have graphs on the product of the carrier and $\tau_0$. The well-ordering test for $F_0$ also uses only finitely many additional powers and products. Membership in the carrier can be tested by increasing enumerations with domain an ordinal below $\kappa_0$. Consequently these tests are absolute both for the small rank and, with the corresponding parameters, for the large rank. The extra room chosen in §5 works on both sides.

Elementarity gives an ultrafilter, by complements and intersections tested at the seed. Every $\xi<\tau_0$ has $j(\xi)$ in the seed, giving fineness. Every sequence of length $\nu<\kappa_0$ has image of the same length with the pointwise image entries, giving completeness. If $f$ is regressive on a large set, then
$$
                    j(f)(j\,''\tau_0)=j(\xi)
$$
for some $\xi<\tau_0$, so its fiber at $\xi$ is large. This is normality. Section 5 gives $F_0\in U_0$, and $F_0$ has a well-order in the small rank. Transfer **existence** of a measure containing $F_0$ to the large rank, and use rank absoluteness there. This contradicts the high-side denial.

All reasoning in §§5–6 after the common comparison is by fixed finite first-order derivations. The old list of transfer tests for fresh inputs suffices for $h,j$ because the new occurrence of $F$ only needs the paired-parameter calculation. Equivalently, one may add the fixed tests for the indicated ordinal and carrier conditions to that list. The new ambient formulas $R$, Basic, $L$, $P$, Strong, $Q$, $\Psi$ have fixed ranks after expansion, in that order. No uniform truth predicate for larger and larger ambient formulas occurs. The needed upper-cut lemmas are proved by §3 on the private block. Their costs are computed before the comparison and do not depend on the particular jumps found by it. The prior existence proof of §4 runs on ordinary columns and does not require the upper-cut lemmas.

## 7. Consequence with Choice

Subject to the array interface in §5 and the earlier interpretation, use $k+1$ earlier past columns with final cut $n$. For the first $k$ heights $\kappa_i$ take the new assertion, and for the last height $\delta$ take the strengthened weak supercompactness conclusion of [E, §7][E]. The heights are strictly increasing uncountable cardinals there. Apply §6 at each $\kappa_i$ with $\tau=\delta$.

Here are details of the finite-list version of [C, §5][C]. In the ZF interpretation choose the $k$ measures $U_i$ and ordinal enumerations $e_i$ of their respective large families $F_i$. Let $H$ be HOD allowing this fixed tuple as an additional parameter. This gives ZFC. Each $e_i$ belongs to $H$ because its values are sets of ordinals definable from the parameter and ordinal indices. Each $F_i$ thus belongs to $H$, consists of subsets of $\delta$, and has the correct order-type bounds there. In $H$ measure a subset $A$ of its own $P_{\kappa_i}(\delta)$ by the test
$$
                         A\cap F_i\in U_i .
$$
This trace belongs to $H$ by definability and heredity. It is a normal fine $\kappa_i$-complete ultrafilter because $F_i$ is large and all its entries belong to $H$. For normality restrict regressive functions to the portion of their domain in $F_i$. No ambient ultrafilter is required to belong to $H$.

The last height $\delta$ is inaccessible in $H$. In the ambient interpretation no domain of rank less than $\delta$ maps cofinally into $\delta$. Otherwise use the strengthened weak supercompactness embedding with such a function in range and critical point above the rank of the domain. The domain and its entries are fixed, and the image function takes only values below the critical point. This rules out cofinal maps from smaller ordinals, and also injections in $H$ of $\delta$ into smaller power sets, by inverting on the range and using a default value elsewhere.

Project each trace by intersection to every $\sigma$ with $\kappa_i\le\sigma<\delta$ inside $H$. Normality, fineness and completeness pass to the image. These measures and the sets required for verifying their properties have rank below $\delta$. Therefore
$$
 V_\delta^H\models \mathrm{ZFC}
       +\text{“there are at least }k\text{ supercompact cardinals”.}
$$

This is a finite-list argument, with the number of columns determined by the proof under examination. The tuples of parameters, rank interpretations and lists of fixed instances can be expanded by the same finite proof operations as in [E, §8][E]. The final model has the same natural numbers. With the uniform private-block construction this would give the claimed uniform $\Pi^0_2$ reflection via [S, §8][S]. It does not by itself transfer ES to the rank $V_\delta^H$ or yield a single internal assertion of infinitely many supercompact cardinals.

[S]: ../../unf/copying-jumps/UNF-sets.md
[E]: ../../unf/copying-jumps/UNF-embeddings.md
[C]: ../../unf/copying-jumps/UNF-supercompact.md
