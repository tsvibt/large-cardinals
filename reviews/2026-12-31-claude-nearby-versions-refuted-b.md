# Report: nearby versions of Arrows and Extremal Trees are false (reader b)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the files listed under "Read", in the working copy at commit 6b0b1e7fca9e. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated in the sources)
reader: Claude (claude-opus-5-6), an AI system
other vendor: yes
claim: five variants of A Family of Arrows and of Extremal Trees are false: same-row selection, a clique short by one diagram, arrow covers with unbounded overlap, tree covers with unbounded overlap (stronger sibling condition), and families of partial maps closed under restriction.
verdict: holds as written

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

## The claim as I understood it

Each original statement says "for all parameters some dimension $n$ works". To refute a variant one needs one choice of parameters for which every $n$ fails. The five variants are these.

1. **Same row.** In Two Equal Maxima the chosen set $U$ for a row $x$ comes from a row $y$ that agrees with $x$ on the first $2h$ bits. The variant demands $y=x$. Claimed: for $k=4$ and every $n\ge4$ there is an input relation such that every allowed block $C$ carries a largest conflicting family with no good map.
2. **Short by one.** In Arrows every block of $2^n$ rows must contain $|Y|^k$ pairwise conflicting diagrams. The variant asks for only $|Y|^k-1$. Claimed false for every $k\ge4$ and $n>k$.
3. **Arrow covers.** The conflicting family is replaced by a family such that every total horizontal function on the block contains at least one diagram, with no upper bound on how many. Claimed false for every $k\ge4$ and $n>k$.
4. **Tree covers.** The largest family of conflicting trees is replaced by a cover of all full trees of height $k$ by patterns with at most $k$ internal vertices, with no bound on overlap. The sibling condition is the strong one, on all sibling pairs. Claimed false at $d=2$, $k=6$ for every $n$.
5. **Hereditary maps.** A family of partial maps from rank tuples to tuples of offers contains the empty map, has the coherence and common-level conditions on each map, and extends each map of size below $h$ at any new input. The variant adds that every restriction of a member is a member. Claimed: at $d=h=2$ and every $n$ some four-coloring admits no such family for either parity.

## Verdict on each part

| part | verdict | valid for |
|---|---|---|
| same row | holds as written | $k=4$, every $n\ge4$ |
| clique short by one | holds as written | every $k\ge4$, every $n>k$ |
| arrow covers, unbounded overlap | holds as written | every $k\ge4$, every $n>k$ |
| tree covers, unbounded overlap | holds as written | $d=2$, $k=6$, every $n\ge1$ |
| hereditary partial maps | holds as written | $d=h=2$, every $n\ge1$ |

Errors: 0. Gaps: 0. Minor points: 3.

## Read

- `results/measurable/arrows/Rows.md`, `results/measurable/overlapping-covers/notes/2026-12-30-arrows.md`, `results/rw/conflicting-trees/README.md`, `results/rw/conflicting-trees/Alternatives.md`, `results/program/quantifier-tradeoffs/RW.md`. I read all five files. I checked line by line only the parts that carry the five refutations.
- For the definitions: the question in `results/measurable/arrows/Arrows.md` and in `Maxima.md`, sections 1 and 3 (palette construction) of `results/rw/three-questions/MATRIX.md`, and the pages `principles/arrows.md` and `principles/et.md`.
- I read the code of `check_exact_rows` in `check_maxima.py` but did not run it.
- I did not open the other reader's report.

## Checked

**1. Same row.** The fiber at $x$ is $B=[5,n]$, the set $U_b(t)$, and $Q(t)$ when $b=1$ and $t\le n$. $B$ has $n-4$ members, as required for $k=4$. The third member of $U_b(t)$ is 4 in both cases. The third member of $B$ is 7. $Q(t)$ has three members, so it never reaches $m\ge4$. So parity even allows only $U_b(t)$ and parity odd only $B$.

- *Even.* $C$ has $2^n$ rows and can split only at the $n$ even positions, so it splits at each of them at every occupied prefix, in particular at the last bit. This gives two rows with one $t$ and both values of $b$. On the row with $b=0$, four visible marks need $h\ge t$, which fails when $t=n+1$. On the row with $b=1$, the value at $T_h=Q(t)$ is $Q(t)$, while $m\le t-2$ removes $t$ from $T_m$. So the two maxima differ for every $h\ge t$.
- *Odd.* $C$ splits at all odd positions, so every $t$ occurs. $B$ needs $h\ge8$ and then $m=h-4$. The argument $U_b(t)$ contains 1 and so beats $B$. The two maxima agree only if it has no mark in $[h-3,h]$. This gives $h<t$ for $b=0$ and $h\ge t+3$ for $b=1$. The ends $b_5=0$ and $b_{n+1}=1$ are impossible alone. Otherwise some neighbours have $b_t=1$, $b_{t+1}=0$, which needs $t+3\le h\le t$.
- The level $h$ is common to all rows used by a map. The obstruction names at most two arguments and holds for all answers. All $2^{4n}$ answers on four fixed arguments form a largest family, and every member is bad. The case $n=4$ has one value $t=5$ and $B=\varnothing$, and still works.

**2. Short by one.** Since $h>k$, every start $\{i\}$ with $i\le k$ is unchanged by cutting at $h$. Condition 1 then forces each end to have one visible mark. Advancing needs more than $a\ge k$ marks, so every arrow stops and $S=\{i\}$. Only the all-loop diagram does this, and it was removed. The remaining $|Y|^k-1$ diagrams on one row conflict pairwise. The stated fraction $q^{-k2^n}$ of uncovered functions is right.

**3. Arrow covers.** Every start has at most two marks, so again every arrow must stop. For a descent $b_i=1,b_{i+1}=0$ the left arrow gives $i\le a<h$. The right one gives $h<i+1$, because $S=(T_{i+1})_h\ne T_{i+1}$. At the two sentinels the same bounds come from $k<h\le n$. So no level is left. Since $n>k$, at least one arrow is a real one. There are $k$ dummy starts and at most $k-1$ are needed. Every function has a descent, and contains exactly one padded diagram for each. The multiplicity bound $\lfloor(n-k+2)/2\rfloor$ is right. It grows with $n$, so there is no conflict with the theorem for bounded overlap, where $m$ is fixed before $n$.
I also checked the lower bound $(n-k)/b^k$ on the overlap in the same section. It is correct.

**4. Tree covers.** The coloring has palette sizes 4 at column 1, 3 or 2 or 1 on the interior, and 1 at column $2n$. The sizes depend only on visible bits, also for the default $j=n$, and they decrease. With $d=2$ each node has 4 children and at most 4 colors, so the cyclic palettes cover the parent and the sizes are realized exactly.

- If the nodes at depth 0 and 1 of a full tree have sibling pairs of both parities, a pattern with at most three internal vertices contains two such pairs and is bad at every scale.
- Otherwise all these pairs have one parity $p$. Each child set then has $2^n$ members, so it is a maximal offer: bits at positions of parity $p$ are forced and the others are free. For $p$ even, one first row and both values of bit 1 of the second row occur. They need an even scale $\ge2j$ and one $\le2j-2$. For $p$ odd, all $j$ in $[2,n]$ occur. The good indices are $i<j$ or $i>j$, so the index $j$ itself is always excluded. These are intervals of integers, so one is empty or two are disjoint.
- The bad pattern through the two depth-two vertices has at most five internal vertices. It contains sibling pairs of parity $p$, so no scale of the other parity can rescue it. At $n=1$ the only scale is $t=1$, where four colors are visible, so it fails.
- Badness passes to larger patterns in the same full tree. So the example also works with exactly $k$ internal vertices, and for every $k\ge5$.

**5. Hereditary maps.** For parity even a singleton is extended at a second input with the same first rank. The coherence condition keeps both offers, and bit 1 is free in the second offer, so the same $j$ occurs with L and R. This needs no restriction. For parity odd the first offer is fixed for the whole run, and the even bits of the first row are free, so each $j$ occurs. Extension and restriction give a singleton at $j=2$, which must be R. Extending at $j+1$ cannot give L, since $j<i<j+1$ has no solution. So R moves up to $j=n$, where no scale is good. The case $n=1$ has no good scale at all.
The use of restriction is real. By hand, for this same coloring, $n=5$ and parity odd, suitable choices of L and R for each pair exist if restriction is not demanded (take R at $j=2,3$ and L at $j=4,5$ for the singletons).

**Small computations** (my own script, exact set operations):

- Same row: for $4\le n\le14$, all $t$ in the even case and all $2^{n-3}$ choices of $(b_t)$ in the odd case. A bad pair of arguments always exists.
- Short by one: $k=4$, $n=5$, all $30^4$ diagrams on the singleton starts. Exactly one is good, the all-loop diagram.
- Arrow covers: $k=4$, $5\le n\le9$. All descent diagrams are bad, and the largest multiplicity equals the stated bound.
- Trees: the coloring was built and its palette sizes confirmed for $n\le3$. Random fixed trees of offers ($n\le4$, both parities) always had two paths with no common good scale.
- Hereditary maps: the largest candidate family was computed by repeated deletion for $n=1,2$ with both parities, and $n=3$ with parity odd. It is empty each time.

## Not checked

- The positive theorems in the same files: bounded overlap, the same-row equivalent, the graph lifting and prefix forms, the equivalence of the non-hereditary form with section 2 of `Alternatives.md`, and the single computable coloring with its reversal. The five refutations do not use them.
- The near-quadratic search bound and the theorem of Kothari cited for it. No published theorem is used in the five refutations, so I looked nothing up.
- The scripts in the repository were not run.

## Findings

1. Place: `results/rw/conflicting-trees/README.md`, "Stronger cover theorem", last paragraph.
   Problem (minor): the text says the offending nodes are "at depth at most two" and allows six internal vertices, then says only the first two levels of choices are inspected. The nodes needed are at depth 0 and 1, and three internal vertices suffice. Both offending pairs may also lie at one node, not two. The stated bound six is true, only loose.
   Repair: say "at depth at most one, using at most three internal vertices".
2. Place: `results/measurable/arrows/Rows.md`, "Even first differences" and "Odd first differences", first sentence of each.
   Problem (minor): that all positions of one parity split at every occupied prefix is stated with no reason. It follows from $|C|=2^n$ and is explained in `Maxima.md`.
   Repair: add the one-line count or a link.
3. Place: same paragraph as finding 1, and `principles/et.md`, "Known problems".
   Problem (minor): the parameters of the refutation are not stated as a claim. What is shown is failure at $d=2$, $k=6$, for every $n$. This is enough to refute the statement for all $d,k$. The principle page gives no parameters, and a reader could take it as failure for all $d,k$.
   Repair: name $d=2$, $k=6$, every $n$.

Remark by the reader, outside the verdict: the text claims the tree-cover failure only for the stronger sibling condition. The same coloring seems to defeat the one-level version too, with $d=2$ and $k=9$. Expand one depth-two vertex below each of the at most four offending siblings, so that the recorded vertices show both parities. In the other case record two distinct depth-two vertices. This was not read by anyone else.

## Confidence

About 98 percent that all five refutations are correct. It would change if the imported definitions differ from the ones quoted on the principle pages, or if a good level were allowed to differ between the rows or arrows of one member.

## What the result depends on

- The definitions in `Arrows.md`, `Maxima.md` and `conflicting-trees/README.md`.
- The palette construction, written in `RW.md` and in `MATRIX.md`, section 3. I rechecked it for this coloring.
- The description of maximal offers in `MATRIX.md`, section 1. I rechecked it.
- No large cardinal bound, no determinacy, and none of the equivalences with RW or Leftmost Paths. The arguments are finite and can be carried out in PA.
