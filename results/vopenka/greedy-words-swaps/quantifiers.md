> **Provenance.** Imported 2026-12-31. Source: branch cardinals/greedy-words-swaps, commit 6f395a6d4be8, path jobs/2026-12-30-greedy-words-swaps/quantifiers.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The theorem of the first part, for each fixed m, is checked by a second reader (Claude, claude-opus-5-6; two reports): over ZFC the closure condition with m intervals is equivalent to GW_m. The version for all m together and the second part, "A graph with a relation algebra", are draft. Changes at import: 1 link remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-gw-equivalent-forms-summary.md](../../../reviews/2026-12-31-claude-gw-equivalent-forms-summary.md), for that claim only.

# Greedy kernels on a countable order

Paper arguments. The first equivalence is directly with [Greedy Words](../../unf/copying-jumps/Vopenka-greedy-words.md). It does not rely on the proposed reversal of GW. The last section gives an independent calibration for a different graph question.

## A single closure condition

On a countably infinite linear order $L$, take a countable family of relations of finite arity, including $<$ and a ternary relation $H$. A **test** is a conjunction of instances of these relations on coordinates and constants from $L$. Allow loops in directed graphs, which have no effect on the earlier-neighbor rule. Ask for one closure property.

> Whenever the edge relation of a directed graph on a power $L^d$ is a test, the family contains a set $K$ satisfying
> $$
> w\in K\quad\Longleftrightarrow\quad
> \text{no lexicographically earlier out-neighbor of }w\text{ lies in }K.
> $$

Call a nonempty initial segment $I$ **good** if for each test $R$ there are arbitrarily high $c\in I$ such that, for every $t\in I$ with $t\ge c$, some section $H(a,-,-)$ restricted to inputs through $t$ is the graph of an increasing map into $I$ fixing points below $c$ and sending $c$ past $t$. It preserves and reflects $R$ on that prefix. Here increasing means strictly increasing.

Ask that $L$ and infinitely many proper segments $L_{<h}$ be good. For the version with $m$ intervals ask for $L$ and $m-1$ distinct such proper segments.

**Theorem (ZFC).** This is equivalent to $\mathsf{GW}_{\rm all}$, and the $m$-interval version to $\mathsf{GW}_m$. The order need not be well-founded.

This removes the finite dictionary, the stages, the pattern list, the copying laws, the frozen-letter clause and the distinction of the last two letters. The quantifier cost is an existential countable structure with arithmetic conditions, hence a $\Sigma^1_1$ presentation. The underlying arithmetic question still has its original $\Pi^0_1$ presentation. As a test of naturalness, this retains a genuine greedy operation, but the projection and Boolean closures make substantial logical expressivity quite visible.

### What the greedy rule already gives

The tests themselves form a family closed under intersections, variable substitution, dummy arguments and sections. They also admit negated projections. Given a test $R(x,y)$ with $x$ a nonempty tuple and $y$ one point, choose $\alpha<\beta$ and draw edges on tuples of length $1+|x|$ by
$$
(i,x)\to(j,v)\quad\Longleftrightarrow\quad \alpha<i\text{ and }R(x,v_1).
$$
All points with first coordinate $\alpha$ are kept. Consequently $K(\beta,x)$ means exactly $\neg\exists y\ R(x,y)$. Ignoring $y$ gives complement. Thus tests are closed under all Boolean operations, projection and first-order definitions with parameters. Equality follows from order.

Every nonempty unary test has a least point. Take the complete directed graph on the points passing the test, with all other points isolated. At least one passing point must be kept, at most one can be kept, and every other passing point must follow it. The same argument after substitution gives least elements in nonempty unary sections.

The greedy set of a given graph is unique within the tests. If two differed, their symmetric difference would have a lexicographically first point by successive minimization, contradicting the greedy equation there.

A single map can preserve any finite collection of tests. Form their disjoint union by padding to a common arity and giving each a distinct low point as a first-coordinate tag. These tags are fixed for sufficiently high critical points. In all subsequent uses of closure, the family can be enlarged to the tests without changing the tests.

### Recovering finite GW

We first recover the product inside the family. We use two elementary consequences detailed in “Absorbing the frozen letter” below. Greedy closure realizes guarded recursion down the order. There is also a pairing injection $p$ whose graph is in the family. Its construction uses only order, greedy closure, least sections and good jumps for the whole order. For each fixed $q$, the codes $p(r,q)$ are unbounded. Indeed, take a critical point above any proposed bound for the pairing graph and put $r$ at the critical point. If the code were below it, a jump through both arguments would fix the code while moving $r$, contradicting injectivity.

At a letter $b=p(r,p(a,t))$ propose the section of $H$ with index $a$ through input $t$ if it gives a strictly increasing map there with both $t$ and its values below $b$. At all other letters leave the row empty. Accept a proposal exactly if the map preserves and reflects product triples on its domain, otherwise leave the row empty. The tests refer only to product triples with first coordinate strictly smaller than $b$. Guarded recursion therefore gives this multiplication graph in the family. Even without external well-foundedness the defining equations give the copying law.

Given any finite list of relations to preserve, add this product graph to the list before taking a jump. Its restrictions through the requested endpoint have a proposal at a sufficiently high letter by unboundedness of the padded codes. The proposal passes the copying test. Hence the good maps can now be taken to be left translations of this very multiplication.

Fix the pattern list. The match relation is in the family by the graph and projection rules, including the convention about undefined products. Take its greedy set $K$. For each rejected word, the earlier kept matches have a lexicographically first member by successively minimizing coordinates. Indeed intersections with the earlier-word relation and projection leave family relations and one can leave the original word and already fixed coordinates as parameters. Write $r$ for this assignment, fixing kept words.

Simultaneous preservation of $K$ and the finitely many desired first-coordinate sections follows from closure under sections and the tagging observation.

Choose the $m-1$ internal cut points and use the entire order at the top. Begin with the interval minima. At each stage first insert all products and representatives from the preceding stage and the names of the translations just required. Then in each interval choose a new maximum that is a good critical point for $K$ with the preceding stage as the finite parameter set. For every pair of maxima $b_i,b_j$ in one interval with $i<j<n$, take the promised translation through $b_j$, and include its name in stage $j+1$. Before choosing the final maxima add the images of all earlier tested points in stage $n-1$ under the appropriate translations. This is possible because each translation already acts on the whole indicated prefix. Here and below, “maximum” means the maximum of the finite sample in the interval.

Keep only the words over the last stage and their representatives. Keep all their letters, all letters in the sample and all defined extra comparison letters. Restrict the multiplication graph to these letters. Copying on triples is hereditary and all comparisons are unchanged. In the finite scan each retained member of $K$ is kept and every other word has its original first blocker. This is ordinary induction in the finite dictionary. Hence the finite instance holds.

### From GW to the closures

First build a family containing order and equality closed under Boolean operations, variable substitution, dummy arguments, projection and greedy kernels, **without** closing under sections. Require least elements of its nonempty unary sections and allow one frozen first coordinate in the preservation clause. Here $H$ will be the original multiplication graph. For one pattern list at unbounded finite heights, take a nonprincipal ultraproduct and use the union of the stages at standard indices. Products, lexicographically first blockers and designated translation names stay in this union by the next-stage rules. On the union, kept status is exactly absence of earlier kept matches, and every rejected word has a least earlier kept match. At each interval, the sequence of standard maxima is cofinal. Beyond any finite set of parameters a maximum has translations through all later endpoints preserving the kept set with any one of these parameters frozen in front. For arbitrary $t$ take a later maximum above it. These translations act on the full prefix in the union, since the finite tests at the penultimate stage included points introduced after the translation was chosen. This construction is just the standard-stage argument of GW §5.

To see what can be done **simultaneously**, consider a finite list of relations obtained successively from the basic relations by the indicated closure operations. Each greedy step uses the graph developed in earlier steps. Include any desired finite collection of one-variable least-member tests. We construct one finite GW pattern list for all these requests.

The following order of registers implements all the requests in a single long word.

$$
(z,\ \text{tags},\ \text{phase},\ w,\ \text{gate},\ \text{comparison},\
  \text{flag},\ \text{data},\ u,v).
$$

The tags form a fixed finite increasing tuple beginning with the minimum, and all control values are tags. The $w$ block has the largest arity needed for a greedy step and is padded at the end by the minimum. States for computations have $z$ equal to the minimum. Unused registers contain the minimum. At the final query states the first register can instead be any external argument. Copy the tag tuple unchanged on every edge. A pattern can require a source register to equal a tag by matching to the corresponding copied tag, or prescribe any target register by matching to a source register. Guard edges by source phase, gate, and active flag. Terminal flags have no outgoing edges. Every target register is prescribed except a deliberately free block at a branching state. Thus malformed states supply no extra successors of a correctly formed state.

A state computes NOR of the kept bits of its permitted earlier targets. For ordinary gates decrease the gate, keeping phase and $w$ fixed. A positive call can use two negations. An equality test sends the two arguments into one slot of a terminal. A product test sets the terminal's last two letters to the inputs and matches the output to the terminal's comparison letter at the appended position. To test $x<y$, enter a state with comparison register $y$ and go to a terminal with the same phase, block and gate, comparison $x$ and increased flag. The terminal is earlier exactly on success. Add a negation when needed. Projection branches to one lower state per possible free value, with the free register copied into any other needed registers in a later deterministic transition. Calls to an already established relation decrease phase, allowing all arguments to be reset.

For a new greedy relation on words $w$, put its root $C(w)$ at the highest gate of a fresh phase with the displayed block equal to $w$. Its only outgoing pattern branches to $B(w,v)$ for every $v$, with lower gate and free $v$ in the data. Use ordinary gates there to compute
$$
R(w,v)\ \land\ [v<_{\rm lex}w\text{ and }C(v)\text{ is kept}].
$$
For the bracket use a state whose single potential target is the canonical $C(v)$, changing the word block from $w$ to $v$ and raising the gate. This edge exists precisely for $v<_{\rm lex}w$. Negate its NOR bit to get the bracket. Thus the root satisfies exactly the greedy equation, without any induction along the possibly ill-founded order. The least-blocker property at $C(w)$ would also select the first successful $v$. For a requested least-member assertion simply branch to the truth test of the requested relation in a lower phase with one free value, keeping all other arguments fixed. If the section is nonempty the branching state is rejected, and the first blocker gives the least value. The free register is the only varying one.

Finally provide a higher-phase query for each relation with its first argument at slot one, or the minimum there for ordinary queries. Use two negations to pass to its canonical state, putting the leading slot back at the minimum. This always goes earlier, including when the outside letter was itself the minimum. The other arguments appear only as ordinary data in the query. The tags are fixed by all sufficiently late critical points. Preservation of query bits therefore gives the required simultaneous preservation, with any one of the previously specified letters held fixed. In particular the apparent conflict between the outside letter and a two-letter word's multiplication slot is absent.

For completeness, apply first-order compactness in a language with a relation symbol for each finite construction expression. Impose the defining clauses, the least-section axioms and good-segment clauses for every finite list of expressions and finite number of frozen parameters. Each finite fragment uses finitely many expressions and their dependencies. The construction above supplies it using a single GW list. For the diagonal case name an increasing sequence of proper cut points and require each corresponding segment and the whole order good. A finite fragment uses only finitely many of them. A countable model suffices. Taking the family of interpreted expressions yields the required closure. No external uniqueness of a greedy set on an arbitrary ill-founded order was used.

### Absorbing the frozen letter

We show that the preceding family $\mathcal B$ admits a binary pairing injection with graph in $\mathcal B$. This is the pair-index argument from GW §6, now using only greedy closure, least sections and jumps.

First, every fixed finite first-order recursion in which recursive calls are guarded by a strictly smaller index admits a solution in $\mathcal B$. For clarity, take vertices $(s,g,\text{data})$ with index $s$ and a gate $g$ among the first finitely many points. Such points exist by the least-section condition and absence of a last point. They are definable without parameters. Use the Boolean gates and existential branching above, with edges now given directly by first-order formulas. At an atom give the query state an edge to a lower terminal exactly on truth and negate its NOR result. Calls to the root at a smaller index give earlier neighbors. For a guarded relational atom use a single potential target at the requested index, and negate the NOR result as before. The graph is in the family, and taking its greedy set and reading its root gives the claimed recursion equations. No least fixed point assertion is involved.

Order pairs by maximum and then lexicographically. Put $P(a,b,s)$ if the graph at indices $u<s$ lists the strict predecessors of $(a,b)$ in this pair order, in order and bijectively. This is a guarded recursion. The accumulated graph through any $s$ is an order isomorphism from an initial segment of indices to an initial segment of pairs, allowing an unused tail of indices. Otherwise take the least failing $s$ by the least-section condition. The earlier union is such an isomorphism, and the equation at $s$ either appends the unique next pair or leaves the index unused. This is impossible at a first failure.

If any pair is missing take the least missing pair, minimizing maximum and then the two coordinates. Take a good critical point in the whole order for $P$ above both coordinates. Every predecessor's index lies below it, since otherwise a translation through the index fixes the pair and moves its unique index. By initiality there are no other occupied indices. Thus an index is unused. At the least unused one the recursion requires the missing pair, a contradiction.

Now close $\mathcal B$ under sections by taking **all** sections of its relations. Boolean operations, variable substitutions and projections still work by keeping the fixed arguments as variables until the end. For a graph $R(\vec a,x,y)$ with parameters $\vec a$, take the disjoint union over all parameter tuples, using vertices $(\vec a,x)$ and requiring identical parameter tuples across an edge. A greedy set for the union restricts to the desired one in each section. Least elements are already supplied. Finally encode a given tuple of parameters by one letter $z$ using iterated $P$. In the original family form the relation on $(z,x)$ saying the uniquely decoded parameters make $R$ true at $x$ (where $x$ may be a tuple). Preservation with this one letter frozen gives preservation of the section. This proves the stated equivalence.

## A graph with a relation algebra

This alternative removes even greedy closure. Its price is explicit enumeration of bounded neighborhoods, which is closely related to set coding. It has an independent proof of the intended diagonal strength. Equivalence for a fixed number of intervals with the original GW is not asserted.

On a countably infinite linear order $L$ draw arrows only to the right, $E\subseteq {<}$. Call a binary relation **visible** if obtained from $E$, $<$ and singleton loops by Boolean operations, converse and relational composition. Here $AB$ means first follow $A$, then $B$. A visible subset is a column of a visible relation.

* Every nonempty visible subset has a least point. Every bounded visible subset is the incoming neighborhood of exactly one point.
* Call a nonempty initial segment $I$ good if every visible binary relation admits arbitrarily high $c\in I$ such that, for each $c\le t\in I$, there is a strictly increasing map from the whole prefix through $t$ into $I$ fixing points below $c$, sending $c$ past $t$, and preserving and reflecting that relation. The graph of the map must itself be visible.

Can the whole order and infinitely many proper segments $L_{<h}$ be good? For $m$ intervals require $m-1$ such proper segments.

**Paper claim over ZFC.** For fixed $m$, $m$ Vopěnka cardinals suffice, and the conclusion implies the consistency of ZFC with $m-1$ Vopěnka cardinals. The infinite version is equivalent to consistency of ZFC with the separate axioms for each finite number of Vopěnka cardinals. The proof uses only the set-theoretic input for the upper direction from GW §4. It bypasses the word compiler and bounded-coding instructions in the original lower direction.

### Upper proof and countability

It is convenient to use a second sort for allowed binary relations, requiring it to contain the generators and be closed under the indicated operations. With this wording the conditions are first order, including the requirement that maps be allowed. We will remove the excess relations below.

Let $\delta_1<\cdots<\delta_m=\lambda$ be Vopěnka cardinals. Take $L=\lambda$, allow all binary relations, and enumerate $V_\lambda$ without repetitions in order of nondecreasing rank. Its order type is $\lambda$ by inaccessibility. Draw membership arrows under that enumeration. A bounded collection of points codes a set of rank below $\lambda$ by regularity. Hence the incoming neighborhoods work. For every $\delta_i$ the ordinal restriction of an embedding for the given binary predicate below $\delta_i$ witnesses goodness, by the same Vopěnka input as in GW §4.

Take a countable elementary substructure in the two-sorted language, retaining the cut points. For the infinite version, finite satisfiability with an increasing sequence of named cuts follows already from the indicated consistency. A contradiction from a finite fragment would contradict the corresponding finite upper proof, which is uniform in the finite number of cuts. This uses first-order completeness, without requiring an externally well-founded model.

### Why binary operations suffice

In any such two-sorted structure, every binary relation first-order definable with parameters from finitely many allowed relations is allowed, and every similarly definable unary subset is an allowed column. Here quantifiers range over points only.

To prove it, the identity $1'$ is the complement of $<\,\cup\,>$. Using converse, composition and intersection with $1'$, one can take domain and range diagonals and restrict relations to such diagonals. Columns and unary diagonals are interchangeable using singleton loops and the universal relation. Ordinary finite subsets are allowed columns and hence have unique codes. For a point $y$ coding a family of sets, let $U(y,x)$ say $x$ belongs to at least one member and $I(y,x)$ that it belongs to every member. These are paths of length two in the converse of $E$, with a complemented last step and outer complement for $I$. Put
$$
P=U\cap I,\qquad
Q=(U\setminus I)\cup(P\text{ restricted to inputs outside }\operatorname{dom}(U\setminus I)).
$$
On every Kuratowski code $\{\{x\},\{x,z\}\}$ these recover $x,z$, including $x=z$. Restrict to inputs with exactly one output for each of $P,Q$, which is allowed since two distinct outputs of $P$ are detected on the diagonal of $P(\neg 1')P^\smile$. Similarly for $Q$. Every pair still has at least one code. Neither injectivity of the representation nor recognition of the genuine codes is needed.

Iterate these projections on left-nested pairs to obtain domains of valid tuple codes and their coordinate maps. For an atomic binary test $A$ on coordinates $i,j$ take the diagonal of $P_i A P_j^\smile$ on valid codes. For Boolean operations use relative complement and intersection, and for existential quantification project valid satisfying codes of $(\vec x,z)$ to their first component. Every valid code of $\vec x$ has extensions for every $z$. This proves the claim, unwrapping a binary result by the two projections. The same argument works inside the generated algebra itself, given the finite set codes.

### The interpreted universe

Use $E$ as membership on $L$. Each neighborhood is bounded because arrows point right. Uniqueness gives Extensionality, while least elements give Foundation. The empty set, pairing, union and separation follow by bounded coding, using the binary closure argument. In particular a member of a member of $x$ is below $x$.

For a definable function on a bounded set, use its allowed graph and a good critical point $c$ in the whole order above the domain. No value can be at or above $c$, since a map through that value would move it and fix its argument. The image is therefore bounded and coded. This proves Replacement. The argument works with arbitrary fixed allowed relations as additional predicates, and so does Separation. For Infinity use the successor function $x\mapsto x\cup\{x\}$ and a critical point above the empty set. The segment below that point is coded and closed under successor. Least-member selection gives Choice.

For Power Set at $x$, use the single binary relation consisting of $E$ together with loops at precisely those $y$ whose members are all members of $x$. This is allowed by the closure argument. Take a critical point above $x$. If such a $y$ were at or above it, a map through $y$ would move $y$ to a different subset of $x$. All possible members are fixed and the off-diagonal arrows are preserved and reflected, contradicting Extensionality. Hence all subsets can be collected. This proves ZFC.

Every bounded allowed binary relation is a set of this universe. Place its arguments in a coded initial segment and use expanded Separation on the square. In particular this applies to every map used in goodness since both domain and range are bounded. Conversely the relation coded by any set of ordered pairs is visible in the **generated** algebra, by first-order definability from $E$ and the code as a parameter. This last use of binary closure needs only the finite set codes already present. Thus all maps witnessing goodness remain visible when the excess second-sort relations are discarded. The other requirements clearly persist. This justifies the upper proof for the actual generated algebra.

For each $a\in L$, the segment below $a$ with its order is internally a well-order. All its nonempty internal subsets have least points. Its internal order type $o(a)$ is definable with $<$, and $o$ identifies $L$ with the entire internal ordinal order. Indeed the range is initial, and if bounded by an ordinal, expanded Separation followed by Replacement on the inverse would give a set of all points. That contradicts the absence of a last point and the direction of membership arrows.

### From one binary test to Vopěnka

At a good proper cut $h$, put $\delta=o(h)$. In this universe, every binary relation on $\delta$ admits the indicated arbitrarily high critical points with prefix maps. Pull the relation back along $o$ using binary closure, take the allowed map, and transport its graph back by expanded Replacement. This uses actual internal set maps.

Internally, successor as the binary test forces nonzero critical points to be limits. A cofinal map from a smaller ordinal is impossible, since preservation of its graph fixes all values witnessed by arguments below the critical point, even a value at or above that point. Similarly an injection into the power set of a smaller ordinal is impossible by preserving its incidence bits. Thus $\delta$ is an uncountable regular strong limit cardinal.

One binary test can impose any fixed finite list $A_1,\ldots,A_k$ of binary tests. Use $w=k+1$ initial tag points followed by consecutive blocks of width $w$, one per $\xi<\delta$, with positions $b_i(\xi)$ for $0\le i\le k$. This has order type $\delta$. Draw edges from tag $i$ to all positions $i$, from $b_0(\xi)$ to $b_i(\xi)$ for $i>0$, and from $b_i(\xi)$ to $b_0(\eta)$ precisely for $A_i(\xi,\eta)$, $i>0$. With the tags fixed, every full block in the domain maps positionwise to a single full block. For a critical point above the tags take an endpoint through its entire block. The critical point must be at position zero, since otherwise its block's position zero was fixed. Taking endpoints at the ends of blocks now gives the desired simultaneous maps on block indices, with the same critical index for every requested endpoint at or above it.

For each relation on $\delta^5$, take binary projections of an enumeration of all five-tuples and a unary truth bit on their indices, coded by loops. For a desired endpoint first enlarge it to cover the indices of all tuples below or at that endpoint using regularity. Restrict the resulting map back to the desired prefix. Preservation of the projections and bit gives preservation and reflection of the five-ary relation.

Finally use the ordinal criterion of GW §8. Enumerate $V_\delta$ by $\delta$ and code a family of small structures, carriers, finite assignments, evaluation, lengths and satisfaction by a tagged five-ary relation. Choose a critical point beyond the tags, natural numbers and formula indices. Pick a family member at an index at least that critical point and go through all indices of its elements and finite assignments, possible by regularity. Its image is a different family member, and evaluation and satisfaction give an elementary embedding of the first into the second. This proves Vopěnkaness internally. Distinct good cuts give distinct cardinals, completing the lower direction.

This graph question makes the importance of an outside parameter particularly transparent. Singleton loops allow the point coding an arbitrary relation on a smaller cut to enter a test **without** being moved by a map of that cut. Its chief aesthetic weakness is equally transparent. Enumerating bounded visible subsets by neighborhoods supplies a direct set interpretation, so this is a comparison result for GW rather than a solution to the model-fragment concern.
