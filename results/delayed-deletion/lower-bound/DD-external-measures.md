> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/reading/DD-external-measures.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Delayed deletion and the derived measure

Research draft · 25 December 2026

**The next finite target is in §9.** One internal rule that gives fewer than $\kappa$ possible answer strings for each batch of $\kappa$ questions would recover the correct predicate, even without any compatibility between its lists. For constructible questions a version works in ZF. It would turn the earlier separate stationary partition conclusions into a single internal assertion covering all finite arities. I do not yet have the rule from DD.

**Question.** How far does the following strategy get? Reconstruct elementary shifts from finite delayed deletion, arrange that every pair has an answer on all arguments, and use the shifts to put a normal measure inside the reconstructed universe.

**Answer.** The external shifts alone have a precise limitation. The theory in §2 has the same pure set-theoretic consequences as the finite-arity stationary partition scheme with definable clubs. This remains true when every shift is required to cross every ordinal in finitely many steps from its critical point. The shifts can be chosen to agree on every derived-measure decision at a common critical point. The decision sets on entire lists of length $\kappa$ commute with all transports, including at new indices. Even so, the theory admits models of $V=L$ relative to the stationary scheme. In those models the measure cannot be a set.

The comparison extends the single-embedding conservativity method discussed by [Taranovsky, §3](https://taranovsky.github.io/BTEE.html). Sections 7–8 distinguish a direct soundness bound from the proposed PA proof on codes.

There is a separate well-founded version. Assuming $0^\#$, **every finite mask board** has a faithful action by partial elementary maps on constructible ranks. Every DD equation that holds on the board holds on all set arguments, with the prescribed clipping. The same failure of collection occurs there. The construction works for the classical boards too.

**The short obstruction** is (D). For every $f$ in the source model, a single diagonal subset of $\kappa$ witnesses that $j(f)(\kappa)$ gives a wrong answer. Section 5.5 constructs shifts for which every internal candidate is of this form. This also explains why simply allowing arbitrary parameters from the range of the shift cannot repair the problem.

These are arguments about what an intermediate representation can prove. I have no proof of a lower large-cardinal upper bound for finite DD or of the reverse implication to LT. The conservativity argument below is a new application in this investigation of standard indiscernible and Skolem hull methods. I have not established novelty or independently formalized it. It does not assume the earlier proposed DD lower bound.

## 1. The exact collection problem

Let $j:M\to N$ be an external elementary embedding of models of ZFC with critical point $\kappa$, fixing all ordinals below it. Assume $M\subseteq N$ transitively and $N$ adds no subsets of $\kappa$ to $M$. The motivating case is an elementary rank inclusion together with a different elementary map. The following statements also apply when $M=N$. Work with the models' own membership, even if they are externally ill-founded.

For $A\in\mathcal P(\kappa)^M$, define the external test
$$
U_j(A)\quad\Longleftrightarrow\quad \kappa\in j(A).
$$
It decides complements, respects intersections indexed in $M$ by any ordinal below $\kappa$, contains no singleton and is normal for regressive functions belonging to $M$. For the last assertion, if $f$ is regressive on a large set then $j(f)(\kappa)=\xi<\kappa$, and $j(\xi)=\xi$ shows that the fiber over $\xi$ is large. All completeness claims concern sequences that the model contains.

**The entire answer string for any one $\kappa$-indexed list in $M$ is available in $M$.** For $F:\kappa\to\mathcal P(\kappa)$ in $M$ take
$$
t_j(F)=\{\xi<\kappa:\kappa\in j(F)(\xi)\}. \tag{1}
$$
This is a set in $N$ by ordinary Separation with parameter $j(F)$. It returns to $M$ by the power-set assumption. Since $j(F)(\xi)=j(F(\xi))$ for all $\xi<\kappa$, it is exactly the requested trace. This is the usual weak amenability calculation. It applies to lists selected after the external map is fixed.

Suppose $M$ satisfies GCH at $\kappa$. Choose in $M$ an enumeration $e:\kappa^+\to\mathcal P(\kappa)$. For every $\beta<\kappa^+$ the string
$$
D_\beta=\{\xi<\beta:U_j(e(\xi))\}
$$
exists in $M$. For nonzero $\beta$ reindex by a surjection from $\kappa$ and use (1). All these strings agree on overlaps. The following are equivalent.

1. $U_j$ is represented by a set in $M$.
2. The decision string for this **one** list $e$ of length $\kappa^+$ belongs to $M$.
3. Some set in $M$ contains a cofinal collection of correct pairs $(\beta,D_\beta)$ and no incorrect pairs.

Take the inverse image under $e$, take the union of the strings, or take the image under $e$ as appropriate. The third condition requires a set consisting of correct pairs. Merely having a set of candidates which includes the right one at every stage gives no selection rule. Without GCH replace $\kappa^+$ in the full-list test by $2^\kappa$, retaining the prefix assertion for lengths of cardinality at most $\kappa$.

**A useful caution about the earlier DD draft.** Its final stationary partition argument took place in the constructible parts of the interpreted models to obtain choice. Those parts are unsuitable targets for an internal measure. Scott's theorem rules out measurables in a model of ZFC satisfying $V=L$. A stronger lower bound must change the target or collect the relevant set before taking constructible parts. Even collecting a measure in a ZF interpretation needs a further argument if the intended conclusion includes choice.


### A diagonal test for any proposed construction

Here is a direct obstruction with no appeal to constructibility. For any set function $f$ of $M$ with domain $\kappa$, recursively form $A_f\subseteq\kappa$ inside $M$ by
$$
\alpha\in A_f\quad\Longleftrightarrow\quad
A_f\cap\alpha\notin f(\alpha)\qquad(\alpha<\kappa).
$$
Apply $j$ to the recursion and read the new line at $\kappa$. Since $j(A_f)\cap\kappa=A_f$,
$$
\boxed{\quad U_j(A_f)\quad\Longleftrightarrow\quad
 A_f\notin j(f)(\kappa).\quad} \tag{D}
$$
Thus no value $j(f)(\kappa)$ can represent the measure, even in a larger target where such a code might otherwise exist. The recursion uses an ordinary set parameter, so it is valid internally even if a model is externally ill-founded. This is the diagonal phenomenon behind the failure of a measure to belong to its own normal ultrapower.

In the self-map case this also excludes a unique pure definition of the measure from $\kappa$ together with **any finite list of parameters in the range of $j$**. For such a definition take $f(\alpha)$ to be the unique answer using $\alpha$ and the preimage parameters, with a fixed default whenever uniqueness fails. By elementarity the definition at $\kappa$ would give $j(f)(\kappa)$.

This matters for the finite construction. A recipe that only evaluates an old set-function at the new critical argument, even if that old function encodes arbitrarily much earlier data, cannot possibly supply the full measure. A successful record has to get outside that collection of values.

## 2. A precise external theory

For $n\ge2$, $P_n(\delta)$ means that $\delta$ is regular uncountable and every binary coloring of its increasing $n$-tuples is constant on the tuples of some stationary subset. Use separate sentences for each standard $n$.

- $S$ is ZFC plus existence of a $P_n$ cardinal, for each $n$.
- $T$ is ZFC plus, for every $n$ and every pure formula with set parameters, the assertion that if the formula defines a closed unbounded class of ordinals, some $P_n$ cardinal lies in the class.

Here and below “pure” means the language of set theory. The distinction between a scheme and a single internal assertion about all arities matters.

Define a two-sorted first-order theory $E$. The set sort satisfies ZFC with Separation and Replacement **only for pure formulas**. The row sort is external. It has a unit, composition, evaluation on sets, and a critical-point function on nonunits, with a harmless default of zero at the unit. Its axioms follow.

1. Rows form a monoid of elementary maps on the set universe. Evaluation respects identity and composition. Elementarity is the ordinary scheme for pure formulas. Require extensionality of rows as functions.
2. A nonunit $a$ has an ordinal $p_a>\omega$, fixes $V_{p_a}$ pointwise and strictly raises every ordinal at or above $p_a$. Thus $p_a$ is its critical point. Critical points are unbounded. Require $V_{p_a}\prec V$ for pure formulas, as a scheme.
3. For every $a$ and nonunit $b$ there is a nonunit $c$ such that
   $$
   ca=ab,\qquad p_c=a(p_b). \tag{2}
   $$
   Equality is on all sets simultaneously. For the unit on the right take the unit.
4. For nonunits with $p_a=p_b=p$ and every $X\subseteq p$, require
   $$
   p\in a(X)\quad\Longleftrightarrow\quad p\in b(X). \tag{3}
   $$
   This is a formula in the two-sorted language. It makes no set of the successful tests.

Let $E^+$ also require that for every nonunit $a$ and ordinal $\alpha$ there is a set coding a finite orbit from $p_a$ under $a$ ending above $\alpha$. Each such finite list is an internal set. There is no set of all the iterates.

**Conservativity theorem.** For every pure sentence $\psi$ and arithmetic sentence $\sigma$ in its usual interpretation,
$$
E^+\vdash\psi\quad\Longleftrightarrow\quad E\vdash\psi
\quad\Longleftrightarrow\quad T\vdash\psi,
$$
$$
E^++(V=L)\vdash\sigma\quad\Longleftrightarrow\quad
E^+\vdash\sigma\quad\Longleftrightarrow\quad
E\vdash\sigma\quad\Longleftrightarrow\quad T\vdash\sigma
\quad\Longleftrightarrow\quad S\vdash\sigma.
$$

The main result concerns ordinary theorems. Section 8 gives a proof-code argument for the core comparison. These claims do not identify the arithmetic strength of the original finite-board statement.

**Extra compatibility comes for free.** By (3) write $t_p(F)$ for the set in (1) using any row at $p$. For every row $a$,
$$
a(t_p(F))=t_{a(p)}(a(F)). \tag{4}
$$
Indeed choose $b$ at $p$ and $c$ by (2). Apply $a$ to the pure definition of (1) using the **set parameter** $b(F)$. The transformed parameter is $a(b(F))=c(a(F))$. This proves equality at every index below $a(p)$, including the indices outside $a\,''p$. Thus the strength calculation already covers this full-list version of compatibility.

## 3. From the external theory to stationary partitions

Work in $E$ with $j$ of critical point $\kappa$. The critical point is regular uncountable. Otherwise a cofinal map from an ordinal below $\kappa$ would transform to a cofinal map into $j(\kappa)$ with all its values below $\kappa$. Call sets passing $U_j$ large. Every club is large since its image is closed and unbounded below $\kappa$ on the old points. Every large set is stationary.

For each fixed arity $r\ge1$, every binary coloring of $[\kappa]^r$ has a large homogeneous set. At arity one take the fiber of the color assigned to $\kappa$ by the lifted coloring. Given $f$ of arity $r+1$, form the set function
$$
g(t)=j(f)(t^\frown\langle\kappa\rangle)\qquad(t\in[\kappa]^r).
$$
Take $H$ large homogeneous for $g$, with color $i$. Form by pure Separation
$$
B=\{\beta\in H:\forall t\in[H\cap\beta]^r\ 
       f(t^\frown\langle\beta\rangle)=i\}.
$$
It is homogeneous for $f$. The assertion $\kappa\in j(B)$ follows from $\kappa\in j(H)$ and $j(H)\cap\kappa=H$. This is an induction on proofs at successive arities, with no use of Separation on a row predicate.

For a definable club class $C$, choose a critical point above the ranks of all parameters. By $V_\kappa\prec V$, $C\cap\kappa$ is unbounded in $\kappa$. Closure places $\kappa$ in $C$. This proves each $T$ axiom.

## 4. A single infinite family answering all pairs

We need a concrete supply of simultaneous shifts. The index order is $D=\mathbb Q_{\ge0}$. This step is elementary and involves no models of set theory. It uses the rational construction of [DD-fixed-starter.md, §3](../upper-bound-attempts/DD-fixed-starter.md) without any finite clipping.

Take the identity and the strictly increasing maps $A:D\to D$ with these properties.

- $A$ fixes everything below a rational $p$ and strictly raises everything from $p$ on.
- The rounding map $\pi_A(y)=\min\{x:y\le A(x)\}$ exists everywhere. For $x>p$ its fiber at $x$ has no least element. Its maximum is $A(x)$.
- On every bounded portion $[p,R]$ the displacements $A(x)-x$ have a positive common lower bound.

There is such a map with each rational first move $p$. First make $H(n)=n+1$ at nonnegative integers. Assign the fiber $[0,1]$ to zero. For $n\ge1$, partition $(n,n+1]\cap D$ into consecutive copies of $(0,1]\cap D$ indexed by $(n-1,n]\cap D$. This is possible by the classification of countable dense orders, applied to the lexicographic sum with a greatest point and no least point. Send each index to the maximum of its copy. On the first half of each input interval the displacement is at least $1/2$, and on the second it is bounded below by the image of the midpoint minus the next integer. Translate this construction to $[p,\infty)$ and fix the prefix.

The class is closed under composition. Rounding maps compose in reverse order. Above the first move of a composite, a fiber is a union of consecutive fibers from the outer map. Either the indexing fiber has no minimum, or its least member is above the outer map's first move and the corresponding outer fiber has no minimum. The displacement bound follows by domination of the factor with the earlier first move.

For $A,B$ nonidentity put $\beta=d(B)$, $u=A(\beta)$. Define $C$ to fix the positions below $u$ and set $C(u)=A(B(\beta))$. For $x>\beta$, the fiber of $\pi_B\pi_A$ over $x$ has no minimum, has maximum $A(B(x))$, and is a countable dense interval. Partition it into consecutive no-minimum copies with maxima, indexed by the fiber of $\pi_A$ over $x$. Send each index to its copy's maximum. These rules cover all remaining inputs. They give $C(A(x))=A(B(x))$ for every $x$, and the required rounding property for $C$.

For $u<y\le R$, let $x=\pi_A(y)$, so $\beta<x\le y$. If $\eta$ is a positive rational lower bound for the displacement of $B$ on $[\beta,R]$, take $\max(\beta,x-\eta/2)<w<x$. The successive target fibers give
$$
C(y)>A(B(w))>A(x+\eta/2),\qquad y\le A(x).
$$
The increments $A(x+\eta/2)-A(x)$ have a positive lower bound here, by inserting a pair of successive grid points from a fixed finite grid of mesh $\eta/4$. Include the positive displacement at $u$ separately. This proves the required bound and $d(C)=u$. Identity cases are direct.

Every nonidentity index map consequently has an orbit cofinal in $D$ from its first move. For any finite subfamily, the same positive lower bound on bounded intervals works for all its nontrivial steps. In particular closure of a finite set under such a subfamily, below a fixed cutoff, is finite. This last assertion need not hold for the entire family of answers.

## 5. The reverse construction

Here is the main conservativity argument. In the terminology of §2, we can impose any additional pure sentence $A$ consistent with $T$, or any additional arithmetic sentence $A$ consistent with $S$. We build a model of $E^++A$. The ground model for the construction may be nonstandard.

### 5.1 Good indiscernibles for a finite list of requirements

Use a structure $(V_\delta,\in)$ with a chosen well-order and Skolem functions given by least witnesses, with a default when none exists. Use one Skolem function for each pure existential formula, so the Skolem hull is elementary for the pure language. All the choices used in a finite calculation can be made inside the ambient set theory.

We want constants $c_q$ for $q\in D$ naming strictly increasing ordinals above $\omega$. Impose the following schemes.

1. The constants are order indiscernibles in the Skolemized language.
2. For every term $t$, if its input constants are all earlier than $c_q$, its value belongs to $V_{c_q}$. Include terms with no constants.
3. For $t(\vec u,\vec v)$ evaluated on increasing tuples of constants, suppose the nonempty final tuple $\vec v$ is replaced by another tuple $\vec w$ of the same length, still above the common prefix $\vec u$. If the value for $\vec v$ belongs to $V_{\min\vec v}$, then the two values agree. The tails may overlap. We use repetitions of variables in terms to handle arbitrary lists of arguments.
4. Each $V_{c_q}$ is elementary in the surrounding structure for pure formulas, as a scheme.

Also impose the Skolem axioms, ZFC in the pure language and $A$.

For finite satisfiability, take a finite list of requirements. Choose an arity $N\ge2$ sufficiently large as below. For the pure version work in a model of $T+A$ and choose a $P_N$ cardinal $\delta$ from a reflecting club for $A$ and the needed pure sentences. For the arithmetic version work in a model of $S+A$ and take any $P_N$ cardinal. The arithmetic assertion is absolute to $V_\delta$. In both cases $\delta$ is strongly inaccessible. Indeed $P_N$ implies the ordinary homogeneous-set partition relation for pairs by ignoring the other entries. If $2^\lambda\ge\delta$ for a least cardinal $\lambda<\delta$, color pairs of a list of $\delta$ distinct binary strings of length $\lambda$ by the direction of their lexicographic comparison. A homogeneous list of size $\delta$ would be strictly monotone. The common prefixes at the first differences of successive strings in that list are all distinct, since the list crosses each such binary split at most once. There are fewer than $\delta$ such prefixes by regularity and minimality. This proves the claim.

Inside the ambient model, a club of $\gamma<\delta$ reflects the finite pure formula list between $V_\gamma$ and $V_\delta$. For example close the initial ranks under ranks of witnesses to the finitely many existential subformulas, then take limit closure points. Inaccessibility bounds the ranks needed at each stage.

Take all required truth tests on increasing tuples, including the rank comparisons for item 2, the guard of item 3 and the equality of two term values having the same prefix and **disjoint ordered tails**. Include every necessary order pattern and put $m\ge1$ above or equal to their arities. Use $N=2m$. There is no appeal to preserving stationarity through successive arbitrary thinnings. Color an increasing $2m$-tuple according as its first and second halves have the same finite truth vector, using initial subtuples for shorter tests. A stationary homogeneous set must have the equality color by the finite pigeonhole principle on successive disjoint halves. All its $m$-tuples have the same vector by comparison with a common later tuple. Shorter tuples extend. Intersect with the reflecting club and discard the bounded initial part through $\omega$.

Item 2 holds by homogeneity, since any particular term value in $V_\delta$ lies below some later point of the unbounded set. For item 3 the guard is homogeneous. If true, fix the prefix. For each possible first point $\gamma$ of the tail above it, choose a completion from the stationary set. The rank of the value is regressive on those $\gamma$. By pressing down it is constant on a stationary subset. The possible values there belong to a fixed set of size less than $\delta$ by inaccessibility. Regularity and completeness of the club filter give a stationary subset with a single value. In particular two ordered disjoint tails give equal values. Homogeneity gives the same equality for all such comparisons. Compare two arbitrary tails to a third beyond both. This proves item 3.

Thus we may interpret the finitely many constants on this stationary set. All the finite satisfiability arguments just used are internal to the ambient model for each ordinary finite list. Compactness gives a model of the entire diagram. Take the pure Skolem hull $M$ of the constants in this model. The hull is elementary for pure formulas, satisfies ZFC and $A$, and retains the four schemes on its terms and constants. In interpreting a rank in the hull we use its own sets of that rank.

### 5.2 Lifting the whole family at once

For each index map $F$ from §4 define a map of $M$ by
$$
J_F(t(c_{q_1},\ldots,c_{q_r}))=
 t(c_{F(q_1)},\ldots,c_{F(q_r)}).
$$
Indiscernibility gives well-definedness and elementarity. On terms it gives exact composition $J_FJ_G=J_{FG}$. Different index maps act differently on constants. Consequently (2) holds on the entire set universe.

Suppose $p=d(F)$. For a term of rank below $c_p$, split its support into indices below $p$ and those at or above $p$. The former are fixed. If the latter are nonempty the value is below the first of them in rank, so item 3 fixes the value too. The ordinal $c_p$ is moved to $c_{F(p)}$, giving the required critical point.

The constants are cofinal in the hull's ordinals by item 2. The orbit of $c_p$ under $J_F$ is therefore cofinal, even using ordinary external finite lengths. Every such list exists in $M$ by finite applications of pairing and union. If some ordinal $\alpha\ge c_p$ satisfied $J_F(\alpha)\le\alpha$, it would bound this orbit. Thus all ordinals at or above $c_p$ are strictly raised. Critical points are unbounded since there are index maps starting at every rational. The required rank elementarity follows from item 4.

### 5.3 Why all measure decisions agree

Let $F,G$ have the same first move $p$ and let $X\subseteq c_p$ be arbitrary in $M$. Write $X$ as a Skolem term, sorting its finite support. In both evaluations of
$$
c_p\in J_F(X),\qquad c_p\in J_G(X),
$$
the support below $p$ is fixed, and **all** support at or above $p$ is sent strictly above $p$. The displayed constant $c_p$ therefore occupies exactly the same place in the two ordered parameter lists. Indiscernibility proves equivalence. This establishes (3) even for inputs which use constants far above the critical point. It is the reason we can include measure agreement in the conservativity result.

The model so obtained proves the reverse directions by taking $A$ to be the negation of a purported new consequence. The construction supplies external maps, not extra sets in the Skolem hull. No Separation or Replacement scheme involving these maps was used.

### 5.4 Keeping the external system while removing all measurables

Restrict the constructed universe to its internal $L$ and every $J_F$ to that class. The ordinals are unchanged. The restrictions are elementary by relativization, retain their critical points and are distinguished on the same ordinal constants. The simultaneous equations and measure agreement restrict as well. For each marked $\kappa$, elementarity of $V_\kappa$ in $M$ makes constructibility of every old element agree between $V_\kappa$ and $M$. Relativizing at both levels therefore gives the required elementarity of the corresponding initial rank in $L$. Each ordinary finite critical orbit list again belongs to $L$. Arithmetic truth is unchanged.

This proves the $V=L$ part of the theorem. If any of the predicates $U_j$ were represented on the full internal power set by a set there, the elementary calculations in §1 would make it an internal nonprincipal normal $\kappa$-complete ultrafilter. This contradicts Scott's theorem. In particular (4), even with a dense family of critical points in the indicated index order, cannot by itself justify the missing collection.

**Scope of this model.** The marked ordinals are externally ill-founded because the rational index order has descending sequences. The set model still satisfies Foundation. It is possible to obtain standard natural numbers in this construction by using a true infinite indiscernible template such as that of §6 instead of compactness. No well-founded universe with a dense set of ordinals in this order is claimed.


### 5.5 Every internal candidate in the constructed model is diagonalized

At **every nonunit row** $j$ with critical point $\kappa$ the construction can enforce the coverage property
$$
\forall X\subseteq\mathcal P(\kappa)\quad
\exists f:\kappa\to V_\kappa\quad j(f)(\kappa)=X. \tag{5}
$$
This is an external assertion with a set variable $f$ for each candidate. There is no set in the model enumerating the indicated values of $j$. Such an internal enumeration would raise an immediate cardinality problem.

For the proof use the Skolem functions of the language with an additional well-order predicate, and require the hull's set theory to allow Separation and Replacement for that predicate. The predicate is auxiliary and does not mention rows. This costs nothing in §5.1. At an inaccessible $\delta$, every well-order of $V_\delta$ works for the expanded set axioms, since the range of any function on an old set has bounded rank in $V_\delta$ whenever the values lie there. The auxiliary well-order and these axioms can be forgotten after the construction. For clarity, the auxiliary order is required to give least elements for every nonempty definable class, as a scheme. This holds for each finite fragment by using a genuine well-order of the rank. The Skolem functions can therefore be taken as defined symbols. In particular, on any set of arguments an individual Skolem term defines a set function in the hull. The maps preserve the terms by construction.

Fix $j=J_F$ at $p$ and $\kappa=c_p$. Express $X$ as
$$
t(\vec c_{<p},c_p,\vec c_{>p}),
$$
allowing a dummy middle variable. Its rank is at most $\kappa+1$, below every marked ordinal strictly above $\kappa$. Indeed these marked ordinals are critical points, hence uncountable regular cardinals. In the hull form the function
$$
g(\alpha)=t(\vec c_{<p},\alpha,\vec c_{>p})\qquad(\alpha<\kappa).
$$
Because the lower constants are fixed, $j(g)(\kappa)$ is the original term with the same middle argument and the upper tuple replaced by its $F$-image. Item 3 fixes the value. This gives $X$. Replacing $g(\alpha)$ by a default in $V_\kappa$ whenever its rank is too high does not affect this calculation, since $X\in V_{j(\kappa)}$.

By (D), **no row's derived measure is a set in this model**. The argument applies even with an arbitrary extra pure sentence consistent with $T$ imposed at the outset. It concerns the particular derived measures. It does not exclude unrelated internal measures when the ambient pure theory requires them.

In particular, adding (5) to $E^+$ preserves its conservativity over $T$ for pure sentences. This is stronger than a model in which one accidentally failed to choose compatible shifts. The shifts satisfy (2), (3), (4) and simultaneously defeat every purported internal representative of their common decisions.

## 6. A second obstruction on well-founded ranks

Here we separate the issue of ill-foundedness from the issue of coding a measure. Use $0^\#$ in the background universe and the first Silver indiscernibles $I_0<I_1<\cdots$ for $L$. Write $N_i=L_{I_i}=V^L_{I_i}$. These are transitive models of ZFC and $V=L$, elementary in $L$. Use the standard facts that the Silver indiscernibles generate $L$ by Skolem terms, each is inaccessible in $L$, and an increasing map of the indiscernibles induces an elementary map of $L$. A shift starting at an indiscernible fixes the earlier rank pointwise.

### 6.1 Independence of the unused tail

If two increasing maps of the indiscernibles agree on all indices strictly below $i$, their induced maps agree on $N_i$. To check this, write $x\in N_i$ as a Skolem term. Keep the parameters below $I_i$. The value is of rank below the least remaining parameter, if any. Replacing the remaining parameters by a later disjoint tuple fixes the value, by the usual indiscernible tail property. For a direct verification use a tail shift that starts at the first of the original upper tuple, fixes the entire rank below it and moves that tuple beyond itself. This already gives one equality for disjoint ordered tuples. Indiscernibility transfers that equality, and comparison with one further tuple handles overlapping images.

Equivalently, for the one equality just used, the shift can be chosen with any sufficiently large jump at the first upper index. Its critical point is that first indiscernible. The proof needs no internal definition in $L$ of the map on indiscernibles.

For an increasing injection $a:[p]\to[s]$, with $[p]=\{0,\ldots,p-1\}$, take the induced map restricted to $N_p$ and denote it by
$$
e_a:N_p\longrightarrow N_s.
$$
One can send index $p$ to $s$ and continue the index map increasingly. Thus this restriction has the indicated target and is elementary. By tail independence no further choices affect it. For composable injections these elementary maps compose exactly.

**No loss in a skipped interval.** For $i<p$ one has
$$
e_a[N_{i+1}\setminus N_i]\subseteq N_{a(i)+1}\setminus N_{a(i)}. \tag{6}
$$
For the lower bound use elementarity at $I_i$. For the upper bound use an alternative continuation of just the prefix through $i$ sending $i+1$ to $a(i)+1$. On $N_{i+1}$ it agrees with the original map. This is essential when $a(i+1)>a(i)+1$. The rank $N_0$ is fixed pointwise.

### 6.2 The faithful finite action

For a finite width-$s$ mask $a$ of length $p$ use $e_a$ on $N_p$ and an absorbing marker outside $N_p$ on the common domain $N_s$. Denote the resulting map by $\widehat a$. The empty list still acts identically on the common fixed rank $N_0$. The marker represents an unavailable argument.

For every pair of masks,
$$
\widehat a\,\widehat b=\widehat{ab}.
$$
Indeed (6) gives precisely the domain $N_{|ab|}$ for the visible composite. On this rank composition of the index extensions agrees with the increasing list $ab$ on its visible indices, and tail independence gives equality on all sets. The action is faithful by testing on the $I_i$ for $i<s$. The first moved ordinal of a nonidentity action, with loss to the marker counted as movement, is $I_{d(a)}$. For a cut this is simply the boundary of the domain.

Thus every finite DD board acts by these partial elementary maps with **all** its DD equations valid simultaneously, including the first-move rule with the terminal convention. This conclusion uses no assumption that the board was constructed from elementary embeddings.

### 6.3 Even the exact measure traces are compatible

At each $I_i$ let $U_i$ be the external derived measure on $\mathcal P(I_i)^L$ from the elementary shift deleting that index, meaning the index map fixing all earlier indices and sending each index from $i$ onwards to its successor. Every induced embedding with the same first moved index yields the same predicate. The proof is exactly the support argument of §5.3.

For a constructible list $F:I_i\to\mathcal P(I_i)$, $t_i(F)$ belongs to $N_{i+1}$. If $a(i)<s$, then
$$
e_a(t_i(F))=t_{a(i)}(e_a(F)). \tag{7}
$$
To verify (7), use a continuation of the prefix through $i$ with $i+1$ sent to $a(i)+1$. It agrees on both $F$ and $t_i(F)$ with the given map. Following the source shift by this continuation and following the given map by the target shift agree on all indices through $i$. They agree on $F$ by §6.1. Apply the continued embedding to the pure defining formula in (1). The resulting equality is on the entire new index set.

For every $i<s$, the entire power set $\mathcal P(I_i)^L$ is present in $N_s$. None of these measures is an element of $N_s$, by Scott's theorem. In particular a set representing just its action on the one constructible enumeration of length $(I_i^+)^L$ would already be impossible there.

There is no conflict with Hu's proof for Laver tables. These are externally chosen representations of the masks. Even a classical table has such a representation. Hu constructs a different model with a particular operation for making new labels. An argument about the abstract arithmetic statement can make full use of that choice of model.


## 7. An upper bound for arithmetic soundness

There is a short direct argument that does not require the finer proof analysis below. Let $S_{\rm all}$ be ZFC plus the **single sentence**
$$
\forall n\in\omega\ (n\ge2\ \longrightarrow\ \exists\delta\,P(n,\delta)),
$$
where $P$ uses the length of a finite sequence as a variable. Let $E^*$ denote $E^+$ with (5) and $V=L$.

**Claim.** $S_{\rm all}$ proves that $E^*$ has a set model with the correct complete first-order theory of arithmetic. In particular it proves uniform arithmetic soundness of $E^*$, including uniform $\Sigma_1$ reflection.

Work inside $S_{\rm all}$. Add to the indiscernible diagram of §5 the whole theory of the structure $(\omega,0,1,+,\times,<)$, interpreted in the set sort. This is a set obtained by satisfaction for a set structure. Use the well-order predicate and Skolem functions of §5.5. For each finite fragment, compute the necessary arity $N$ and take a witness $\delta$ to $P(N,\delta)$. Run §5.1 on
$$
(V_\delta^L,\in,{<}_L)
$$
in the ambient universe. The well-order can be any chosen well-order of that rank. We have $\delta$ inaccessible in the universe and in $L$. The rank satisfies ZFC and $V=L$ and has the true natural numbers. The club and pressing-down arguments run in the ambient universe, where $|V_\gamma^L|<\delta$ for every $\gamma<\delta$. We never need the stationary homogeneous set to be constructible. The calculation works for arbitrary coded finite fragments, since all formula evaluations at this stage are on sets. Compactness and the Skolem term construction now produce the desired set model. Using a constructible rank from the start ensures that (5) holds in the final hull.

This argument needs no assertion that the model is an $\omega$-model. Elementary equivalence of its arithmetic with true arithmetic already suffices for soundness. The distinction between the single sentence here and the separate axioms of $S$ matters precisely at the finite fragment step.

**Two calibrations.**

- A measurable cardinal suffices for $S_{\rm all}$. A normal measure supplies the homogeneous sets by the induction of §3 carried out uniformly using the measure as a set. In fact a measurable $\mu$ has smaller witnesses. In its normal ultrapower, all subsets of $\mu$ are present, as witnessed by $j(X)\cap\mu=X$. For each coloring there on $\mu$, a homogeneous stationary subset from the universe belongs to the ultrapower and is stationary there. Regularity is preserved downward. Thus the ultrapower satisfies the simultaneous property at $\mu$, and elementarity gives a smaller cardinal satisfying it in the universe.
- For an $\omega$-model of $E^*$ one can instead use $0^\#$ directly. Take the truth pattern of increasing finite tuples of Silver indiscernibles for $L$ with its definable Skolem functions. Form the term model on the rational indices, identifying terms by this pattern. The truth lemma is by induction, with Skolem terms supplying existential witnesses. All the requirements in §5.1 hold by the initial-rank and tail properties in §6. If a term is a natural number, evaluate it on an actual tuple in $L$. The result is an ordinary numeral, so the pattern identifies the term with that numeral. This yields standard natural numbers even though the rationally ordered marked ordinals are externally ill-founded.

Both bounds concern the external theory. The next argument explains why even passing to the reflection version of this theory need not increase the earlier proposed lower bound.

## 8. The comparison on proof codes

The following is a formalization argument, included to specify the uniformity needed for a strength comparison. It has not been machine checked. The direct result of §7 is independent of this section.

Use a recursive presentation in which the $n$th stationary axiom is $\exists\delta\,P(\bar n,\delta)$, with a numeral and the fixed formula from §7. Use pure formulas with arbitrary finite tuples of parameters for the elementarity schemes. For arithmetic sentence codes $a$, let $\iota a$ be their usual interpretation in the set sort.

**Proposed uniform comparison.**
$$
\mathrm{PA}\ \vdash\
\forall a\in\mathrm{ArSent}\quad
  \mathrm{Pr}_{E^*}(\iota a)\ \longleftrightarrow\
  \mathrm{Pr}_{S}(\iota a). \tag{8}
$$
The intermediate theories $E,E^+$ and $T$ can all be inserted between these two for arithmetic provability. In particular (8) gives equivalence of their uniform arithmetic $\Sigma_1$ reflection principles over PA.

The easy inclusion is a proof construction. From a proof for the large homogeneous conclusion at one arity, the displayed formulas in §3 construct a proof at the next arity, using the predecessor conclusion on the final-coordinate coloring. All occurrences of arities are numerals. Splitting and appending the last coordinate use a fixed proof about finite sequences. Finite recursion on $n$ thus gives a proof of each stationary axiom, verified by arithmetical induction on the proof construction. The club-class addition uses a single corresponding rank-elementarity instance and the existence of arbitrarily high critical points. This also gives the uniform inclusions through $T$.

For the other inclusion work in $\mathrm{ACA}_0$, conservative over PA for arithmetical sentences. Assume $\mathrm{Con}(S+\neg\iota a)$. We show $\mathrm{Con}(E^*+\neg\iota a)$. Three issues are the satisfaction relation, the size of the family of maps, and soundness for proofs in the final mixed language.

### 8.1 The two Henkin constructions

A consistent coded first-order theory has a countable Henkin model with a coded satisfaction relation. In this use of arithmetical comprehension one may decide successive choices using the consistency of a finite extension of the original theory, add fresh witnesses and take truth on closed terms from the completed theory. The consistency test for such choices is arithmetical in the theory. The satisfaction clauses then follow from completeness of the chosen diagram and the witness axioms.

First take such a model $W$ of $S+\neg\iota a$. For the second model request precisely the diagram of §5 with the additional well-order and its set schemes, $V=L$ and $\neg\iota a$. For each finite list of its requirements, take the arity $N$ computed in the arithmetic doing the proof. The corresponding separate axiom belongs to the theory of $W$. Use it **inside $W$** for the construction on $V_\delta^L$ in §7. The finite-list argument there is a fixed set-theoretic calculation on codes. It takes a list, an arity bound and a witness to that arity, and uses satisfaction for the indicated rank. It does not call on $W$ to reflect arbitrary formulas about its own universe.

Here are more details on codes. Map each external number $i$ to the element denoted by $\bar i$ in $W$. Arithmetical induction using the coded satisfaction relation verifies that this map respects the finite syntax operations, the computation of $N$, and the interpretations of coded finite sequences. For a formula on a set structure of $W$, read its internal satisfaction predicate at the image of the formula code and at the tuple of parameters coded in $W$. The Tarski clauses on these codes hold by the set satisfaction theorem of $W$. Tuples indexed by an external finite list can always be coded there by induction, appending a parameter at each step. For $\iota a$ on the natural numbers, induction on the arithmetic formula using the Henkin satisfaction relation of $W$ gives exactly the satisfaction value of that translated sentence in $W$. The interpreted naturals of $V_\delta^L$ and $W$ agree. In particular the extra negated arithmetic sentence is satisfied. This avoids assuming that $a$ or $N$ is standard from outside the arithmetic doing the proof.

Consequently every finite fragment has a countable interpretation with satisfaction for the required codes. Equivalently any proposed contradiction from that fragment fails by induction on its proof, interpreting unused symbols with arbitrary defaults in the internal set structure. This gives consistency of the second diagram and a second Henkin model $K$ with coded satisfaction. Take the term hull as in §5. The satisfaction relation on the hull for the language with the auxiliary well-order is the restriction of that in $K$ to term values, using the least-witness functions. Equality, the maps on terms and this restricted satisfaction are arithmetically definable from the Henkin data.

### 8.2 Countably many rows suffice

Use finite expressions for the identity, the starters at each rational, composition and the answer operation from §4. Evaluation and rounding on the rational order are uniformly computable from an expression. Here are the implementation details to ensure this does not implicitly require a set of arbitrary sets of rationals.

For the basic starter, the orders in each interval have decidable presentations, with a specified maximum. Match the maxima, then alternately match the first unused element on each side to the first available element consistent with the existing finite order isomorphism. Density and absence of minima ensure termination. This computes both directions. The image at an index is obtained from the maximum of its copy, and rounding an output uses the index of its copy.

For the answer at $u=A(\beta)$, coding the fiber at $x>\beta$ uses the decidable predicates $\pi_B\pi_A(z)=x$ and $\pi_A(y)=x$. Apply the same effective isomorphism between the output fiber and the sum of copies indexed by the input fiber. To compute $C(y)$ for $y>u$, first take $x=\pi_A(y)$ and use the maximum of the copy indexed by $y$. To compute $\pi_C(z)$ above $C(u)$, first take $x=\pi_B\pi_A(z)$ and read off the index of the copy containing $z$. The prefix and the first fiber are explicit. Compositions use reverse composition for rounding. The first moves, including the identity case, are read recursively.

Induction over expressions proves totality, the fiber conditions, and the displacement bounds on each bounded rational interval. All are arithmetic predicates of the program codes. In particular the cofinal orbit argument gives finite lengths in the arithmetic doing the construction. Identify expressions with the same pointwise action using arithmetical comprehension. The answer may be chosen on representatives, since only existence is required. This yields a countable coded row family satisfying §4. Lift it to the term hull of §8.1. The proofs in §§5.2–5.5 now use arithmetic induction on syntax and the supplied satisfaction relation. Finite orbit lists in the hull exist by induction on the indicated external finite lengths, using the pairing and sequence-extension operations in the hull.

### 8.3 Soundness without a truth set for the mixed language

An arbitrary coded structure in $\mathrm{ACA}_0$ need not come equipped with a full satisfaction set. The second Henkin model supplies pure satisfaction on the hull. We still need a way to rule out arbitrary proofs in the mixed language, including proofs which use complex cut formulas. Here is one way to do it.

Introduce a relation symbol $R_\varphi$ for each pure formula, with arguments for its free variables. Give it the elementary compositional clauses for atoms, Booleans and one quantifier at a time. Replace each pure axiom, including $\neg\iota a$, by the assertion of its relation. Express elementarity by equivalence of the corresponding relations before and after the map. For rank elementarity use the relation for the syntactically relativized pure formula as well. The remaining mixed axioms, including (5) and the finite-orbit axiom, are fixed formulas. Thus each translated axiom has a universally closed variable list followed by a matrix of **bounded logical depth**, independent of the pure codes and the lengths of their parameter lists.

From a proof of contradiction in the original theory one obtains a proof of contradiction from these clauses by supplying the defining equivalences for the finitely many formulas used. These equivalences have proofs by recursion on each formula, with the quantifier step using the corresponding compositional clause. The translation is a finite proof operation provably total in PA. Interpret the relations by the pure satisfaction set already constructed. The clauses hold and every translated axiom holds.

For precision about the last soundness inference, place the finitely many axiom instances used as antecedents of a first-order sequent with empty succedent. Treat equality by its universal equality and congruence axioms for the symbols used. Apply ordinary first-order logical cut elimination. The reduction by cut rank and proof height is formalizable in PA. By the subformula property all formulas left are substitution instances of subformulas of the antecedents. Their truth is arithmetical in the structure and the relation table. Evaluate any leading universal block by quantifying over a single coded tuple, then use a fixed-depth satisfaction definition for the remaining matrix. Blocks shortened by instantiation are handled the same way. If using a two-sided calculus, keep negations as connectives so signed subformulas cause no issue. Soundness now follows by arithmetical induction on the cut-free proof. This contradicts the alleged empty succedent with true antecedents. No iteration through all finite Turing jumps of the row structure is needed.

The resulting implication of consistency statements is arithmetical. The syntactic deduction theorem and conservativity of $\mathrm{ACA}_0$ over PA give (8). The argument does not claim uniform pure conservativity on arbitrary set-theoretic sentence codes by this method. Transferring a varying arithmetic sentence in §8.1 used equality of the natural numbers between the universe and the rank.

## 9. A smaller target for finite DD

This reduction replaces collecting one full graph by putting a bound on ambiguity. The simplest proof needs neither GCH nor inaccessibility. It works in ZF on any well-orderable set of questions. This last point allows a direct application **before** the passage to $L$ in the DD draft.

### 9.1 List criterion in ZF

Let $M$ be a model of ZF, $\kappa$ an infinite initial ordinal there, and $D$ a set with a well-order in $M$. Let $U$ be any external yes/no predicate on $D$. A batch is an internal $X\subseteq D$ of size at most $\kappa$. A possible answer string is identified with its subset of yes answers.

**Theorem.** $U$ is represented by a set in $M$ if and only if there is one internal assignment
$$
 X\longmapsto R(X)\subseteq\mathcal P(X)
$$
on all batches such that for every batch $X$
$$
 U\cap X\in R(X),\qquad
 \text{there is no surjection in }M\text{ from }R(X)\text{ onto }\kappa. \tag{9}
$$
Under choice the size clause just says $|R(X)|<\kappa$. There is no requirement that the candidate lists respect restrictions or that any procedure recognize the right member. All cardinal comparisons here are internal. The easy direction uses singleton lists.

**Proof.** For a batch $A$ and a pattern $t\subseteq A$, call a bit $i$ possible at $B\in D$ if
$$
\forall X\text{ a batch}\ \bigl(A\cup\{B\}\subseteq X\ \Longrightarrow\
 \exists r\in R(X)\ [\,r\cap A=t\ \land\ \mathbf 1_{B\in r}=i\,]\bigr).
\tag{10}
$$
This is a pure internal test using the list assignment. If $t=U\cap A$, the true bit at $B$ is always possible. If no question admits both bits, Separation on $D$ using (10) recovers $U$.

Suppose $U$ has no representative. For every batch with its true pattern there must be a question admitting both bits. Let $b(A,t)$ be the least such question in the given well-order whenever there is one. A splitting question is necessarily outside $A$.

Run the following recursion **entirely in $M$**, without asking which pattern is true. Start at $X_0=\varnothing$ and take unions at limits. Put
$$
 Q_\alpha=\{b(X_\alpha,t):t\in R(X_\alpha),\ b(X_\alpha,t)
                 \text{ is defined}\},\qquad
 X_{\alpha+1}=X_\alpha\cup Q_\alpha
 \quad(\alpha<\kappa).
$$
Each $Q_\alpha$ has order type below $\kappa$ in the given well-order. Otherwise taking the indices of the first $\kappa$ distinct questions hit by the partial function $b$, with zero as default for other inputs, gives a surjection from $R(X_\alpha)$ onto $\kappa$. Here the indices are in the order on questions, so one never has to order or choose among the patterns. Each $X_\beta$ through $\beta=\kappa$ is therefore a batch. Code a question by the stage at which it was added and its index within that stage, and use $\kappa\times\kappa\cong\kappa$ for well-orderable infinite cardinals. This proves the recursion is legitimate in ZF.

Now take the **one** internal parameter $T=U\cap X_\kappa$, supplied by (9). At every stage $\alpha<\kappa$, the question $b(X_\alpha,T\cap X_\alpha)$ exists and lies in $Q_\alpha$. Both bits are possible, so (10) applied to the final batch gives a candidate in $R(X_\kappa)$ agreeing with $T$ on $X_\alpha$ and disagreeing on $Q_\alpha$.

The map sending a candidate to the first stage at which it disagrees with $T$, with default zero for complete agreement, is thus an internal surjection onto $\kappa$. This contradicts (9). The argument applies also to externally ill-founded models. The recursion and the least-disagreement function are internal and the statement that every stage is hit uses only internal parameters. $\square$

**Two refinements under choice.**

- It suffices that the lists be given on an internal cofinal family of batches. Choose a containing batch for each input and restrict its candidates. Hence any internal assignment covering all true traces of an unrepresented predicate must have at least $\kappa$ distinct candidates on cofinally many batches.
- For strongly inaccessible $\kappa$ and a full domain of batches, one can even allow arbitrarily many candidates if the correct candidate on each batch is isolated by its answers on some subset of size below $\kappa$. Indeed, under nonrepresentation close a batch $Y$ under $b(A,t)$ for all $A\subseteq Y$ of size below $\kappa$ and all their patterns. This takes $\kappa$ stages, adding at most $\kappa$ questions per stage by $\kappa^{<\kappa}=\kappa$. Regularity gives closure. For any proposed small isolating $A$ the splitting question for the true pattern on $A$ lies in $Y$. By (10) a second candidate in $R(Y)$ agrees there on $A$ and takes the wrong answer at the splitting question, a contradiction.

### 9.2 A first gain without a measurable in the interpreted universe

Return to the adjacent ZF segments of the earlier DD lower-bound draft. Write $N_0\prec N_1\prec N_2$ for the elementary rank inclusions and $j:N_1\to N_2$ for the external shift. Write $L_i$ for the internal constructible parts, $\kappa$ for the critical point, and suppose as in that draft that $N_0=V_\kappa^{N_1}$ and $N_1=V_{j(\kappa)}^{N_2}$ under the identifications. In particular $\kappa$ is an infinite initial ordinal in $N_1$ by the cofinal-map argument. The following implication uses only this setup.

Use §9.1 with
$$
 M=N_1,\qquad D=\mathcal P(\kappa)^{L_1},\qquad U(A)\iff\kappa\in j(A).
$$
The set $D$ has its constructible well-order in $N_1$. The **batches and candidate lists are allowed to be nonconstructible** in $N_1$. The upper rank contains all the relevant traces and they return to $N_1$ by the rank comparison. Thus there is no individual-trace obstruction. The open task is to obtain one internal assignment satisfying (9).

**Conditional gain.** Such an assignment would imply
$$
 L_1\models\forall n\in\omega\ (n\ge2\ \longrightarrow\ P(n,\kappa)).
 \tag{11}
$$
Here the universal quantifier is inside the model. The earlier draft gave a different proof for every standard arity.

Indeed §9.1 gives $U$ on $D$ as a **set of $N_1$**. For constructible lists $F:\kappa\to D$, the answer strings (1) belong to $L_1$, by computing them in $L_2$ and using rank return and elementary inclusion. In $N_1$ the set $U$ is an ultrafilter on the constructible subsets, contains all constructible clubs and is closed under diagonal intersections of constructible sequences of its members. For the last assertion apply $j$ to the constructible diagonal intersection and test at $\kappa$. These assertions, including weak amenability for constructible lists, are ordinary statements with set parameter $U$ in $N_1$.

Now run **internal induction in $N_1$** on the assertion that every constructible binary coloring at arity $n$ has a constructible homogeneous member of $U$. The base is the ultrafilter law. For the step and a constructible coloring $f$ of arity $n+1$, color a tuple $t$ of length $n$ by the unique bit $i$ with
$$
 \{\beta>\max(t): f(t^\frown\langle\beta\rangle)=i\}\in U.
$$
The new coloring is constructible by the list property, using a constructible enumeration of the finite tuples. Take a constructible $H\in U$ homogeneous for it. For each $\xi<\kappa$ intersect the selected last-coordinate fibers for tuples in $[H\cap(\xi+1)]^n$. This is a constructible intersection of fewer than $\kappa$ members, hence large by the critical-point calculation for constructible sequences. These intersections form a constructible sequence since the common bit, $H$ and $f$ suffice to define them. Take its diagonal intersection and intersect with $H$. The result belongs to $U$ and is homogeneous for $f$, using $\xi=\max(t)$ for each initial tuple. This proves the induction step without $j$ in the induction formula. Largeness gives stationarity in $L_1$, proving (11).

Elementary inclusion reflects the existence of such a cardinal to $L_0$. With the rest of the earlier soundness argument, this would upgrade the target from reflection for $S$ to reflection for $S_{\rm all}$. The latter theory already proves the former reflection principle by §7 and §3. By second incompleteness the reverse implication between the reflection principles is unavailable over PA if $S_{\rm all}$ is consistent.

This target avoids Scott's obstruction. Only the **questions** are required to be constructible. Their collective answer set is in the surrounding ZF segment. A list assignment in $L_1$ itself covering all its own batches would contradict Scott by §9.1. At the other extreme, if the ambient model has choice and the assignment covers arbitrary questions from its own full power set, the same argument directly yields an internal measurable.

### 9.3 What this asks of a DD record

A candidate record should take a list of $\kappa$ constructible subsets of $\kappa$, in an order that may be nonconstructible, and return possible yes/no strings. Prove that the correct trace occurs and that the distinct strings cannot be mapped onto $\kappa$. Different arguments for inclusion may use different transports. One need not bound the number of transports or choose a distinguished one.

For use in ZF there is a technical point about lists versus batches. An assignment on unordered batches is enough. For an assignment on enumerations, the answer sets must either be invariant under reindexing, or admit a common small bound on the union of possible patterns over enumerations of each batch. There is also a direct way to avoid that requirement. In the recursion of §9.1, give each new question the index pair consisting of its stage and its position within $Q_\alpha$. Use the resulting partial enumeration on $\kappa$ at each stage, with a blank symbol for unused entries. In (10) quantify over **all** partial enumerations covering the indicated questions and compare patterns by question. Discard answers disagreeing on repeated questions. For the successor step take the list returned for the particular partial enumeration just constructed. Apply this version when lists are bounded for every enumeration. The proof with the final enumeration then works verbatim, with no choice of enumerations of arbitrary batches. A blank can be replaced by a fixed question with its answer ignored at the known blank indices.

By §§5.5 and 9.1, in the countermodels every internal proposal covering the correct traces faces at least $\kappa$ alternatives on some batch. That conclusion continues to hold there under $V=L$ with all the transport and list equalities of §2. Success at this target would therefore distinguish a genuine feature of the finite construction.

## 10. Implications for the strength question

The original finite principle asks for every $k$ for a finite ordered set of positions and a last marker, and a family of maps strictly increasing before reaching the marker and constant there afterwards. Every pair $a,b$ must have an answer $c$ in the family with $ca=ab$ and $d(c)=a(d(b))$, where $d$ is the first move with the marker as default. One starter must move the least position and keep its $k$th iterate visible. In particular all the positions, rows and answers at that width coexist in one finite structure.

The proposed lower-bound draft uses finite labels, their slots and a rule for introducing new records. Its conclusion, if correct, is uniform arithmetic $\Sigma_1$ reflection for $T$. By (8) that would also give reflection for the entire external system treated here. Recovering a family of shifts with (2)–(4), even with cofinal orbits, does not by itself improve the arithmetic bound. In particular §7 gives a direct upper bound for that reflection principle far below the finite-hugeness scheme in Hu's comparison. Under the consistency of that scheme, the reflection principle for $E^*$ cannot imply LT over PA. Otherwise the finite-hugeness scheme, which already supplies a measurable, would prove its own consistency by Hu's Theorem 18.1.

This is **not a separation for DD**. There is no proof here that reflection for $E^*$ produces a finite board. Conversely there is no proof that DD produces the narrow lists of §9. The specific next test is whether the finite record construction can keep different transports as possibilities while bounding the number of distinct answer strings as in §9.3. The simultaneous finite enumeration of labels, which disappears when one keeps only the external maps, is the place to look for such a restriction.

### Background and dependencies

- [Boyang Hu, Classical Laver tables and the Wholeness Axiom](https://hexagonmath.org/pdf/2612.03816v1), especially §§6–9 for finite records and Theorem 18.1 for the LT comparison. The lower-bound adaptation for DD remains a separate draft.
- [Paul Corazza, The spectrum of elementary embeddings $j:V\to V$](https://www.sciencedirect.com/science/article/pii/S0168007205000953) and [Dmytro Taranovsky, §3](https://taranovsky.github.io/BTEE.html) for related external embedding theories and stationary partition strength. The simultaneous row family, agreement requirement, coverage calculation and list criterion above require separate arguments.
- [Thomas Jech, Set Theory, chapter 18](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/18-large_cardinals_and_L.pdf#page=13), especially the discussion of Silver indiscernibles and induced embeddings, and [Donald Martin, Determinacy of Infinitely Long Games](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=169) for the indiscernible background in §6.
- [Andrew Marks, Set Theory](https://math.berkeley.edu/~marks/notes/set_theory_notes_4.pdf#page=96) for Scott's theorem. The diagonal (D) and the argument using (5) do not depend on Scott's theorem.
- [Jeremy Avigad, Proof Theory and Proof Mining II](https://www.andrew.cmu.edu/user/avigad/Talks/helsinki/helsinki2.pdf#page=38) for the arithmetical conservativity of $\mathrm{ACA}_0$ over PA used in §8.
