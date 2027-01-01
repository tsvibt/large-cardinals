> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rw-extremal-trees, commit e38482883862, path jobs/2026-12-30-rw-extremal-trees/README.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for two claims. The claim that PA proves the main theorem on largest families (section "The principle"; proof in sections 1 to 4) equivalent to RW is checked by a second reader (Claude, claude-opus-5-6). The failure of covers with no bound on overlap, for the stronger sibling condition (last paragraph of “Stronger cover theorem”, for d = 2, k = 6 and every n), is checked by a second reader (Claude, claude-opus-5-6, two reports). Changes at import: 2 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-rw-equivalent-forms-summary.md](../../../reviews/2026-12-31-claude-rw-equivalent-forms-summary.md), for the first claim only.
>
> Report: [reviews/2026-12-31-claude-nearby-versions-refuted-summary.md](../../../reviews/2026-12-31-claude-nearby-versions-refuted-summary.md), for the second claim only.

# Replay Windows as an extremal theorem about finite trees

30 December 2026 · Paper reductions over PA · [Other static forms](Alternatives.md) · [Small checks](check.js)

## The principle

For all positive integers $d,k$ there is $n\ge1$ for which the following holds. Put $m=2^n$ and $A=\{0,\ldots,m^2-1\}$. Color $A^d$ arbitrarily with four colors.

Use finite rooted subtrees of $A^{<\omega}$ containing the empty word and closed under prefixes. Every internal vertex has exactly $m$ children, with edge labels the distinct letters appended there. Two trees **conflict** if their union has a vertex with more than $m$ children.

**Every largest family of pairwise conflicting trees with $k$ internal vertices each contains a tree $T$ and a scale $1\le t<2n$ such that both of these numbers always have the parity of $t$:**

1. $\nu_2(a-b)$ for every pair of distinct sibling edge labels in $T$.
2. The number of colors in the residue class of $x$ modulo $2^t$, for every internal vertex $x$ of $T$ at depth $d$.

Here $\nu_2$ counts factors of 2, and residue classes are taken coordinatewise in the entire colored set $A^d$. Trees can have leaves at different depths. Largest means maximum cardinality in the unrestricted conflict problem, before looking at the coloring. Its value is exactly
$$
 \binom{m^2}{m}^{k}.
$$

Equivalently the maximum size strictly drops when we forbid the trees satisfying the two parity conditions at any common scale. The statement is $\Pi^0_2$. Trees with $k$ internal vertices have height at most $k$, so all quantifiers after $n$ have explicit finite bounds.

### A variant in which only one level matters

Put $L=T_{\rm int}\cap A^d$. Replace condition 1 entirely by

* for every distinct $x,y\in L$, if $i$ is the first coordinate in which they differ, then $\nu_2(x_i-y_i)\equiv t\pmod2$.

Thus both tests now concern just the same set $L$. In matrix language write each letter as a row of $2n$ bits, low bit first. Require the parity of $t$ for the common prefix lengths of pairs in $L$ reading **row by row**, and for the numbers of colors visible at points of $L$ fixing the **first $t$ columns**. The variant is weaker on an individual tree. Both principles above are equivalent to RW over PA. Either can also take $k=d^2$ throughout.

## Why this works

The previously established input is the paper equivalence of the diagonal RW statement with the uniform finite offer test $V_4(d,r,n)$ and with the pile assertion $B_4(d,n)$ in [One column, §§1–3](../three-questions/MATRIX.md). We give the new transfers explicitly. No large-cardinal reversal or Lean development is used here.

### 1. The sharp count

Write $Q=\binom{m^2}{m}$. Choose an $m$-subset of $A$ independently at every word of length below $k$. Starting at the root, follow the chosen child sets to get a full tree of height $k$. A given pattern $T$ with $k$ internal vertices occurs precisely when the choices at its $k$ internal vertices are the designated sets. This has probability $Q^{-k}$. Two patterns can occur together exactly when they do not conflict, by filling unspecified choices arbitrarily.

Disjointness gives the bound $Q^k$. It is attained by fixing one internal shape of $k$ vertices in an abstract ordered $m$-ary tree, then choosing the $m$ outgoing labels arbitrarily at every fork and assigning them in increasing order. At a first differing choice two resulting trees conflict. A chain of forks along the smallest child suffices. Consequently the largest conflicting families are exactly the **exact covers** of full trees by such patterns. The counting argument is just finite counting, including choices at unreachable words.

### 2. Finding a member of an exact cover

Begin with just a root, and suppose that whenever we specify a current leaf an arbitrary set of $m$ children is attached there. We can force the resulting tree to contain a member of any given exact cover after at most $k^2$ expansions. We choose the positions to expand, with no control over their children.

Maintain the patterns compatible with the tree so far. At least one survives, by completing the current tree arbitrarily. Choose one surviving pattern $P$. Visit its internal vertices in order of increasing depth, expanding those currently present and still leaves. Skip absent vertices. **Continue this pass even after a disagreement.** It costs at most $k$ expansions.

If $P$ is still compatible, it is contained. Otherwise every still compatible pattern $R$ disagrees with $P$ at a common internal vertex $u$. This vertex could not have been expanded before the pass, since both patterns were compatible then. It was expanded during the pass. Indeed, follow the prefixes of $u$, which are internal in both patterns. At every such expansion compatibility with the surviving $R$ guarantees that the next prefix is present. This also works if an earlier expansion disagreed with $P$.

Thus every survivor has gained at least one fixed internal vertex per unsuccessful pass. After $k$ passes one is contained. Equivalently this is a direct tree proof of the familiar bound from subcube partitions to decision depth.

### 3. From RW to the stronger extremal theorem

Use $V_4(d,k^2,n)$ at the given coloring. This gives a parity $p$ and a method to produce $k^2$ points, one row at a time, by presenting $m$ possible next letters with pairwise difference valuations of parity $p$. Each selection is unrestricted. The same prefix retains the same set. At the end all selected points have a common scale of parity $p$ giving the required color condition. The last column $2n$ is automatically unusable because the palette is a singleton there.

Use this method to supply the children in §2. An expansion at depth less than $d$ costs one path. Follow the prefix, attach the offered children and finish that path arbitrarily. This is possible because all earlier offers are retained and every edge of the prefix was offered. At depth $d$ use one path to record that point and attach any legal sibling set. Below that level just attach any legal sibling set. Such sets exist by varying exactly the bit indices of parity $p$ with indices starting at 0. Fill unused paths arbitrarily.

The subtree found in §2 inherits the parity on every sibling pair. Every one of its depth-$d$ internal vertices has been recorded, giving the second condition. This proves the stronger theorem. The first differing entries of two depth-$d$ vertices are siblings, so the one-level version follows.

### 4. Back to RW using just the one-level version

Take $k=d^2$. Use the same $n$ and coloring as in the one-level theorem. In the earlier pile problem $B_4(d,n)$ the opponent removes one word on each of $k$ turns. At a short word the response is any $m$-set of next letters. At a length-$d$ word record it. The final test is exactly the one-level condition on the recorded words, with no separate restrictions on responses. There are enough nodes for all turns since $1+2+\cdots+2^d\ge d^2$.

Suppose a counterstrategy forces failure. Form a family by branching over all $Q$ choices at **every** removal. At each recorded word attach an arbitrary dummy $m$-set as well, with its children permanently ignored in the simulation. In the resulting tree the recorded words are exactly the internal vertices at depth $d$. Its $k$ internal vertices are the $k$ removals.

There are $Q^k$ pairwise conflicting trees. At the first different choice, the same word was removed on both histories and received different children. The corresponding trees conflict there, even for a dummy choice. Every resulting tree fails the one-level condition. This contradicts the extremal theorem. By finite backward induction $B_4(d,n)$ holds. The existing reduction gives RW.

The case $d=1,k=1$ may be vacuous for the one-level test. The uniform reversal uses larger dimensions. The quantitative cost of replacing sequential inspections by arbitrary exact covers is at most quadratic in the inspection count in the forward proof.

## Why largest families are genuinely more general

Here is a largest family that cannot arise as the transcripts of six successive leaf expansions in which a rule selects the next leaf and all possible child sets are allowed.

Take $m=2$, $Q=6$, $k=6$. First prescribe the root and both child sets at depth one, in every possible way. Each fixed scaffold leaves four grandchildren in lexicographic order. Index their possible child sets from 0 to 5. Partition the four-index cube by the following five parity patterns, where stars are unrestricted.
$$
 00**,\qquad *10*,\qquad 1*1*,\qquad 011*,\qquad 100* .
$$
The five cases partition by the first three bits. Within each case fix the exact indices at all positions **except the first star**, in every possible consistent way. Thus precisely three grandchildren branch. Each cell has size 6, and each scaffold gives $6^3$ patterns. Over all scaffolds there are $6^6$, and they conflict pairwise by disjointness.

For a fixed scaffold no grandchild branches in every pattern. A sequential rule would have to select a first grandchild using only some or all of this scaffold. For the fixed scaffold it would always be the same grandchild, a contradiction. Hence the universal quantifier over extremal families strictly exceeds the families obtained by writing down the original inspection orders. The upper proof really does need a transfer argument.

### The quadratic search cost is close to sharp

This concerns the auxiliary search lemma, independently of the four-coloring. The exponent 2 cannot be reduced by any fixed positive amount uniformly in $m$. Use [Kothari, Theorem 2](https://arxiv.org/pdf/1512.01210#page=3) on Boolean functions of deterministic query complexity at least $s^{2-o(1)}$ with a monochromatic subcube partition fixing at most $s$ bits per cell. Refine cells by splitting extra variables to get exactly $s$ fixed bits apiece.

Take $m$ a power of two at least the number of input variables. For every possible root set, use its first children in increasing order to index the variables. Map each possible child set at such a vertex onto a bit via a fixed two-valued surjection. Lift each subcube to patterns by prescribing the root and one exact child set for each of its $s$ fixed bits, including all choices over those bits. These patterns give a largest conflicting family with $k=s+1$. Indeed every full tree determines a unique Boolean cell and then a unique pattern.

Fix a root set. A search for the contained pattern by leaf expansions computes the Boolean function. Simulate the tree by answering each queried variable with a representative child set for its bit, and every other query with fixed filler data. Each expansion costs at most one input query. Therefore some such families need $k^{2-o(1)}$ expansions. This shows a real cost to extracting a pattern from an arbitrary maximum family. It does not give a lower bound on the least RW board width.

## Stronger cover theorem

For every $d,k,\ell\ge1$ some $n$ works even if the patterns have **at most** $k$ internal vertices and cover the full trees of height $k$ with multiplicities between 1 and $\ell$. The conclusion is unchanged. In particular a cover entirely by bad patterns must have a full tree containing more than $\ell$ members. The overlap bound is chosen before $n$.

In each pass take a maximal pairwise compatible collection among surviving patterns. Its union extends to one full tree, so the collection has at most $\ell$ members. Inspect its union in increasing depth as before, using at most $k\ell$ expansions. If no selected member is contained, every survivor conflicts with a selected member by maximality and has gained at least one fixed vertex. Hence $k^2\ell$ paths suffice. The exact-cover case gives the reverse implication.

Dropping every overlap bound fails. For example, at $d=2$ consider the four-coloring in the [fixed-tree obstruction](../../program/quantifier-tradeoffs/RW.md#why-we-still-need-adaptive-offers). On a finite board take its prefix counts below $2n$ and set the final leaf count to one. Any full tree either has conflicting sibling parities, witnessed at two nodes, or has a single parity and two paths without a common good scale (one failing path also suffices). In the first case expand both paths through the offending nodes, using at most six internal vertices when those nodes are at depth at most two. Only inspect the first two levels of choices for this dichotomy. In the second case expand through the two depth-two points, costing at most five internal vertices. These bad patterns cover every full tree of height six, for the stronger sibling condition. Thus arbitrary overlap would falsely force a static global solution.

## Verification and scope

Run `node check.js` with no dependencies. We ran the JavaScript directly in V8. The scaffold test enumerated 216 cells on 1,296 assignments and checked the disjoint cover and lack of a common free-choice query. Recovery used at most four probes and two passes. Adding a second partition gave 252 cells of multiplicity two and recovery in one pass. On all 256 four-colorings at $n=d=1,k=2$ the maximum bad-family sizes were 32, 34 and 36, occurring 16, 96 and 144 times respectively. The finite expansion test agreed in each case.

These checks cover small configurations. The equivalence proofs are mathematical drafts, not formalized, and import the previously stated RW–matrix equivalence. No stronger consistency bound is inferred. The near-quadratic lower bound allows the branching number to grow. The sharp behavior at fixed branching remains a separate question.
