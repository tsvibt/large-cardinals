> **Provenance.** Imported 2026-12-31. Source: local working notes of the Codex sessions, file notes/2026-12-30-finite-stars.md. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for two claims, which are checked by a second reader (Claude, claude-opus-5-6): the upper bound, assuming Friedman's published Theorem 4.18; and the step from the star principle to the statement of his Lemma 5.2. The further step to Con(T) stays draft. Changes at import: 1 link remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-ds-subtle-bounds-summary.md](../reviews/2026-12-31-claude-ds-subtle-bounds-summary.md), for those two claims only.

# A finite insertion rule on disjoint stars

[Back to the literature search](finitary-search.md)

**Status.** This is my extraction from Harvey Friedman's [March 1998 tree manuscript, §§A2, A4 and D](https://u.osu.edu/friedman.8/files/2014/01/FinTreNec98-1ia73bv.pdf#page=9). The star restriction is visible in his Lemma D.15. I use a weaker test on the output, give a direct upper bound and propose a repair to the last step of the lower bound. This is a research argument for checking. I have no independent verification or priority claim for this version.

## The finite question

For every $d,p\ge 1$, is there an $n$ with the following property? Use as vertices all $d$-element subsets of $\{0,\ldots,n-1\}$. Compare them by the largest element on which they differ. The set containing that element comes later. This is colex order.

1. At any time, each vertex already inserted is either a **center** or points to a center. Start empty. Choose which vertices to insert, in increasing order, with skips allowed.
2. An arbitrary table takes a configuration and a later vertex $x$. It proposes a center of that configuration or passes. For the actual move, consult it on **every** configuration obtained by deleting vertices, including deleting none. Deletions must keep the target and the pointer of every retained noncenter. Use the earliest center proposed. If all pass, make $x$ a center.
3. Give $x$ label $\max y$ if it points to $y$ with $\max y<\min x$. In every other case give it a blank label.

**For every table, can one insert all $d$-subsets of some $p$-element set $E$ with a single common label?** Extra inserted vertices are allowed. Blank throughout is a success. All the data, including the table, are finite. There is no hidden online choice against an opponent. We may see the table before choosing the subsequence.

The test forgets the identity of the center. For example, vertices pointing to $\{0,4\}$ and $\{2,4\}$ get the same label if their own minima exceed 4. The table still sees the full pointers.

## What would follow

Let $T$ be ZFC with an axiom asserting a $k$-subtle cardinal for each standard positive $k$. Write $T^+$ for ZFC with one internally universally quantified assertion covering all $k$. The proposed comparisons are

$$
T^+\vdash \text{star principle},\qquad
\mathrm{ZFC}+\text{star principle}\vdash \mathrm{Con}(T).
$$

The argument below goes from Friedman's **finite** Proposition B in its lexicographic form to the star principle, and from stars to [Lemma 5.2, pp. 836–837](https://arxiv.org/pdf/math/9811187#page=35) of the [Annals paper](https://annals.math.princeton.edu/articles/13028). The remaining consistency argument is Friedman's Part 5, which the tree draft invokes at D.23. I have not checked all of Part 5 or a formalization in a weaker base. These comparisons alone give neither an exact equivalence to consistency nor a reflection theorem.

## Upper bound in one step

Given a table, use the full tuple space $\{0,\ldots,n-1\}^d$. Code each vertex by its strictly decreasing listing, so lexicographic order on codes is colex order on sets. For each subset $A$ of the tuple space, run the rule on precisely its codes. Define $U_A:A\to A$ by sending each pointer to its target code and fixing all centers and all noncodes.

Adding a noncode changes no old output. After adding a code $x$, consider the first old code $z$ whose output changes, if any. It comes after $x$. All earlier old vertices still have their original status and targets. Every deletion allowed before at $z$ is still allowed by also deleting $x$. Hence the chosen target can only get earlier, with a pass represented by $z$ itself. A change is a strict decrease. This is exactly the hypothesis of [lexicographic Proposition B](https://arxiv.org/pdf/math/9811187#page=6).

Ask for a grid $Q^d\subseteq A$ with $|Q|$ large enough for finite Ramsey with $d^d+1$ colors and target size $p$. There are at most $d^d$ distinct outputs strictly below their inputs' minima in maximum norm. Color each $d$-set of $Q$ by such a target, using one extra color for blank. Ramsey yields $E$. This even gives a common actual target when the label is nonblank.

## Lower bound, first step

I spell out the simulation because it identifies what the table must see. It reorganizes [D.3–D.18, pp. 37–51](https://u.osu.edu/friedman.8/files/2014/01/FinTreNec98-1ia73bv.pdf#page=37) around configurations that can actually arise.

For a finite partial numerical function $h$ on $k$-tuples, a rule $H(h,u)$ returns a number occurring in the graph of $h$ or in $u$. It can only decrease weakly as $h$ extends. On a finite domain $A$ its recursion $F$ is uniquely determined by

$$
F(u)=H(F_{\lt\max u},u),
$$

where $F_{\lt b}$ keeps inputs of maximum strictly below $b$. Each output belongs to the coordinates of the domain by induction. The Annals definition permits numbers in the graph. The draft uses domain coordinates. On recursive histories either convention works here.

**Intermediate goal.** For any $k\ge2$, $H$ and $p$, get a finite $A$ containing $P^k$, $|P|=p$, on whose strictly increasing tuples the recursion has one behavior. Either every value is at least the first coordinate, or all values are one constant below $\min P$. This is the part of D.2 we need. The final step uses arity $2k+1$, so no unary interpolation is needed.

### Encoding a recursion

Let $r$ be the number of order types of $k$-tuples, counting ties. Enumerate them from 1. Put $d=k+r+2$. Display each vertex in **increasing** order as

$$
x=(a,c_1,\ldots,c_k,b_1,\ldots,b_{r+1}).
$$

The last $r+1$ entries form a block $B$. Keep a separate partial function $F_B$ for each block. The rank $j$ of an inserted vertex counts the vertices with the same entries except possibly the first and with first entry at most $a$, including itself. It is fixed at insertion. Call a number $i$ available for $B$ if an earlier vertex ends in $i$ and for every $\ell=1,\ldots,r$ some earlier vertex ends in the pair $(i,b_\ell)$. Availability is fixed while processing $B$, because these witnesses end strictly below $b_{r+1}$. Every available $i$ is less than $b_1$.

First define a deterministic insertion algorithm on any chosen increasing sequence. We implement it by a table below. If $j=1$ or some $c_i$ is unavailable, make $x$ a center and record nothing. Otherwise use these two cases.

- **Ranks $2$ through $r+1$.** Let $u$ be the tuple of type $j-1$ using the last $s$ members of $(c_1,\ldots,c_k)$, where the type has $s$ distinct entries. Compute $v=H((F_B)_{\lt c_k},u)$. Point to the earliest vertex ending in $(v,b_{r+2-j})$ and record $F_B(u)=v$.
- **Higher ranks.** Use $u=(a,c_2,\ldots,c_k)$ and the same expression for $v$. Point to the earliest vertex whose maximum is at least $v$. Record $F_B(u)=v$ only if $a$ is also available.

In the first case all input coordinates and earlier recorded values are available. The requested pair therefore exists. In the second case $v\le c_k$ and a vertex ending in $c_k$ exists. When $a$ is available, so is $v$, and the chosen maximum is exactly $v$. Either chosen vertex has rank one, since a smaller first entry with the same remaining entries would be an earlier candidate. Thus each target really is a center.

Within a block the $c_k$ are nondecreasing in colex order and equal $\max u$ whenever we record. Consequently the records, even if repeated, satisfy precisely the recursion on their domain. All recorded values remain available. These statements follow together by induction starting from empty records.

### Why the least proposal implements the algorithm

For any subconfiguration, replay the algorithm on exactly its vertices in order. If it produces the displayed configuration, propose its algorithmic answer for the new vertex. Otherwise pass. This defines a finite table on the chosen board. Only finitely many queries to $H$ are needed.

Compare two replayable configurations $U\subseteq V$ with pointers preserved. Availability and ranks can only grow. Every recorded pair in $U$ remains recorded in $V$.

- For an old recording of rank $2$ through $r+1$, the target maximum is a marker $b_\ell$. The preserved target determines the rank, because the higher ranks use a maximum at most $c_k<b_1$. Its second-largest entry determines the recorded value.
- For an old recording of higher rank, its input is unchanged, availability persists, and its target maximum determines the recorded value.

Thus each old $F_B$ extends as a graph. For a new vertex, a pass on $U$ is the largest possible answer. If its rank in the first recording case increases, its proposed maximum strictly drops to a smaller marker or to at most $c_k$. If it stays in that case at the same rank, $v$ can only decrease. A smaller second-largest entry at fixed maximum comes earlier, and with unchanged $v$ the old candidate still competes. In the higher ranks the input remains the same and the lower cutoff $v$ can only fall. This proves that the algorithm's answer on $V$ is at least as early as on $U$.

Starting empty, the whole current configuration competes against all its deletions and hence always wins or ties. Induction proves that actual insertions follow the algorithm.

### Reading out a homogeneous set

Ask the star principle for a set $E$ large enough to reserve, in order, $3d$ initial elements, $2p$ middle elements and $r+1$ final elements. Use the final elements for $B$ and every other middle element for $P$. Every middle element is available for $B$ by filling the beginnings of the required vertices from the initial elements. All these vertices occur, since they are $d$-subsets of $E$.

For any $u\in P^k$, fill out its $s$ distinct values to a $k$-list $c$ by prepending $k-s$ late members of the initial segment. These are also available, with ample earlier elements left. There are at least $r+1$ vertices with suffix $(c,B)$, by varying the first coordinate in the remaining initial segment. In the **full** configuration the vertex of the desired rank $j=1+\text{index of the type of }u$ therefore exists. Its first coordinate need not belong to $E$. It records $u$. So $P^k\subseteq\operatorname{dom}(F_B)$.

For every strictly increasing $u\in P^k$, take the vertex formed by inserting a spare middle element between $u_1$ and $u_2$ and appending $B$. This time the vertex lies in $[E]^d$, its rank is at least $r+2$, and it records $u$ by the higher-rank rule. Its target maximum is $F_B(u)$ and its own minimum is $u_1$. The common star label therefore gives exactly the intermediate goal. A nonblank common label is below $\min E$ by considering a vertex containing $\min E$.

## Getting all order types

**Why adjust the draft?** In [Lemma D.22, pp. 53–55](https://u.osu.edu/friedman.8/files/2014/01/FinTreNec98-1ia73bv.pdf#page=53), the first eligible order type is selected. Its value need not decrease under extension. For $k=2$ take the comparison tuple $(5,6,7,8)$. Of the two types with two distinct coordinates, call the earlier one $\alpha$ and the later one $\beta$. Put values 1 and 3 on the two coded $\beta$ inputs from the two halves. Then extend by putting values 2 and 3 on the corresponding $\alpha$ inputs. Include constant coded inputs at 1 and 2 in both domains to meet the field condition, with no constant-type witnesses on the comparison blocks. The reported value rises from 1 to 2. These partial graphs are legitimate tests of monotonicity even though a recursive history would have further restrictions. Also, a second-block input using the last coordinate is invisible at the strict recursion cutoff. The following argument uses the **least value** and **one spare coordinate**.

**Closure.** One may ask for the intermediate domain to be closed under forming tuples from the coordinates of any one of its members. For an arbitrary rule, feed it just the restriction of the history to its largest closed subdomain. This operation preserves extensions. On the resulting domain take its largest closed subdomain, which still includes the grid. Closure commutes with cutting off by maximum, since forming tuples from a tuple never increases its maximum. Hence the restricted recursion is the desired one. This is [D.20](https://u.osu.edu/friedman.8/files/2014/01/FinTreNec98-1ia73bv.pdf#page=52).

**Comparison rule.** Given the original $k$-ary problem, use the intermediate result in dimension $m=2k+1$. Code $u$ by $e(u)$, the tuple $u$ padded to length $m$ with copies of $\max u$. For a partial history $h$ put $h^*(u)=h(e(u))$ where defined.

1. At $e(u)$ return $H(h^*,u)$.
2. At a strictly increasing tuple $(L,R,t)$ with $|L|=|R|=k$ and final spare coordinate $t$, try every order type $\tau$. Form $y_\tau$ and $z_\tau$ of this type from the first $s$ elements of $L$ and $R$, respectively, where $s$ is its number of distinct entries. An eligible type has both values defined, $h^*(y_\tau)<\min y_\tau$, and $h^*(y_\tau)\ne h^*(z_\tau)$. Return the **minimum** of the eligible left values, defaulting to $t$.
3. Elsewhere return the input maximum.

Codes and strictly increasing tuples are disjoint. This rule is decreasing under extension. Eligible witnesses persist, and any new eligible value is below $t$. Outputs are in the graph field or the query as required in the Annals definition. For the domain-only convention add the eligibility test that the left value occurs as a domain coordinate. This persists and is automatic on recursive histories. The code clause preserves either convention.

Apply the closed intermediate result with a sufficiently large grid. Denote the recursion by $f$. Its decoded part $f^*$ is the original recursion on a closed domain containing the corresponding $k$-grid, since padding preserves maxima and commutes with the history cutoff.

Color the increasing $m$-tuples on the grid by a type attaining the minimum, breaking ties by index, or by a default color if none qualifies. The spare coordinate makes **both** comparisons visible. Thin by finite Ramsey to a set large enough for three consecutive $k$-blocks and a spare point, and also for the thinning below. A constant nondefault color $\tau$ is impossible. Comparing the first with the second block and the second with the third gives two regressive outputs. The intermediate result makes these equal. They are the respective $\tau$-values of the first and second blocks, which the first comparison requires to differ.

So the color is default. Thin further to make the predicate $f^*(y)<\min y$ constant within each order type, by finitely many Ramsey applications to the $s$ distinct entries of each type. Reserve $k$ elements for filling the left block, another $k$ for a common right block and one last spare point above a target $p$-set. Every regressive tuple from that target can be put at the start of a left block by listing its distinct entries in order and filling from the reserve. Default color forces its value to equal the fixed right value of the same type. This proves regressive regularity in the precise [Annals sense](https://arxiv.org/pdf/math/9811187#page=34), with comparison to the minimum, for all types at once.

**Where the published proof takes over.** The argument above ends at the statement of Lemma 5.2. I checked that [Lemma 5.3](https://arxiv.org/pdf/math/9811187#page=38) invokes 5.2 on decreasing rules defined by bounded existential formulas. I also searched the rest of Part 5 for uses of Proposition A, decreasing assignments and Lemma 5.1. I found no second invocation of that combinatorial hypothesis in the intervening argument. [Theorem 5.91](https://arxiv.org/pdf/math/9811187#page=90) cites Lemmas 5.84 and 5.90 for the consistency conclusion. This supports the dependency claimed in [D.23–24](https://u.osu.edu/friedman.8/files/2014/01/FinTreNec98-1ia73bv.pdf#page=56). A reference check cannot exclude an implicit use. I would keep this as a proposed reduction until separately reviewed.

