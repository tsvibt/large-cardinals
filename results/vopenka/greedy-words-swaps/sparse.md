> **Provenance.** Imported 2026-12-31. Source: branch cardinals/greedy-words-swaps, commit 6f395a6d4be8, path jobs/2026-12-30-greedy-words-swaps/sparse.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The equivalence with GW_m over ZFC, for each fixed m, when every triple meets both words and each position occurs in at most seven triples, is checked by a second reader (Claude, claude-opus-5-6; two reports). Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-gw-equivalent-forms-summary.md](../../../reviews/2026-12-31-claude-gw-equivalent-forms-summary.md), for that claim only.

# Seven occurrences per position

**Proposition.** The matching statement in [README](README.md) is still equivalent over ZFC to $\mathsf{GW}_m$ if every triple meets both words and each of the $2d$ positions occurs in at most seven triples. One may simultaneously allow boundedly many errors and ask only for forward preservation in the moves. The triples can have three distinct positions. The constant seven is an upper bound.

It suffices to restrict the finite test used in [swaps §§2–4](swaps.md). We first make the triples meet both words. Then we bound the number of occurrences. Both transformations take place before the height or the error bound is known.

## 1. Crossing between the words

Call the lexicographically larger word the source and the smaller one the target. Allow a literal of either form

* equality of a source letter with a source or target letter,
* $D(a,x,y)$ with all three letters in the source.

These suffice. Each permitted machine transition from [swaps §4](swaps.md) tests only the current state and copies source letters to target positions, leaving any requested free variable unconstrained. It can do its order test by priority, and evaluates the ternary predicate only on data already in its source. A variable to be copied twice can first be chosen in a free position and copied at the following gate.

Here $T$ is the repeated-letter test from §2, implemented by two orders of the same triple. Source tags are available, and every new variable is in the target suffix.

**Two equalities.** The construction for $(x=y)\lor(z=w)$ in §2 already crosses if at least one side of *each* equality is a source position. In $T(x,y,u)$ and $T(z,w,v)$ the fresh variables are in the target. Each remaining triple uses tags and target variables. This includes the case of two source-only equalities.

**One literal or a target value.** We can therefore impose $B\lor(u=q)$ for any allowed literal $B$, target slot $u$ and source tag $q$. For the ternary case use
$$
 D(a,x,z),\qquad (z=y\lor u=q)
$$
with $z$ a target slot, $a,x,y$ in the source. Every triple crosses.

**Three alternatives.** Given three allowed literals $B_1,B_2,B_3$, take distinct source tags $p,q,r$ and the three ordered pairs $(p,q),(q,r),(r,p)$. With a common target variable $h$ and private target variables $u_i$ impose for the $i$th pair $(s_i,t_i)$
$$
 B_i\lor (u_i=t_i),\qquad T(s_i,h,u_i).
$$
A false literal confines $h$ to $\{s_i,t_i\}$. A true literal allows $u_i=s_i$, leaving $h$ free. The three pairs intersect two at a time and have empty total intersection. This realizes precisely the disjunction of the three literals, using only crossing triples.

**Transition list.** Use a chain from tag $p$ to distinct tag $q$, with one link per transition. For every internal variable $v_i$ impose $T(p,q,v_i)$. For each literal $B$ in transition $i$ impose
$$
 (v_{i-1}=q)\lor (v_i=p)\lor B.
$$
Every clause has the required form. Some link must go from $p$ to $q$, where all its transition's literals hold. A single successful transition allows a chain with just that change. At endpoints the equality literals can involve two source tags. This proves the crossing restriction. To implement an empty transition list, use two incompatible requirements on one target slot, forcing it to equal each of two distinct source tags. Direct copying between source and target can also be imposed by the crossing equality test in §2.

The head must change on every passing transition out of a formatted source, exactly as in the original proof. Repeated *positions* in a tautological triple can be dropped.

## 2. Bounding the number of occurrences

We give an equality test for arbitrary target letters $x,y$ costing only three crossing triples. For any three source anchors $p<q<r$, impose
$$
D(p,x,y),\qquad D(q,x,y),\qquad D(x,r,y).
$$
If $x=y$ all pass. Otherwise the middle test requires both letters below $q$ or one equal to $q$. In the first case the last test fails. In the second case the first test forces the other letter to be $p$, and again the last test fails. This uses the requirement that a letter swaps only earlier letters, including when the values are themselves anchors.

Replace each original head position by a contiguous block, with enough copies for every occurrence of its source position, and also for every occurrence of its target position. Use the larger of those counts or one. Replace each suffix position by a block large enough for its target occurrences, retaining at least one copy. As before, suffix positions are never read on the source side. Distribute the triples so that each physical position on each side is used at most once so far. Impose equality between consecutive positions in each **target** block by the three tests above. A target position now occurs at most $1+2\cdot3=7$ times. At a formatted source all head copies are equal within each block. Every passing target must have equal copies throughout each of its blocks.

Here is how to supply arbitrarily many distinct anchor *positions* without unbounded reuse. For each equality link append a private group of three positions at the end of the head, before the suffix. All groups in a formatted source carry the same three fixed, increasing low letters. In each group force the corresponding target group to copy these values. For source anchors $a_1<a_2<a_3$ and target anchor slot $b_i$, for each $j\ne i$ impose
$$
 D(\min(a_i,a_j),\max(a_i,a_j),b_i).
$$
The min and max here select positions by the known indices $i,j$, with no order test in the input. Each condition means $b_i\in\{a_i,a_j\}$, since the smaller anchor cannot swap the larger. Their intersection forces $b_i=a_i$. A source anchor occurs four times in these copy conditions and once in its private equality test. A target anchor occurs twice. Thus the degree bound holds throughout. The anchor-copy conditions require no further copies of themselves.

Lexicographic comparison of expanded formatted heads agrees with the old one. The old heads decide all intended comparisons before the appended anchors. The first occurrence of the free tag still avoids every erroneous equation, and the unused suffix still has an untested position. Repeating arbitrary source data in blocks causes no issue because the matching formulation tests every coordinate of words including all fixed parameters. Every satisfying suffix of the earlier construction extends by repeating its letters, and every passing target decodes to an earlier allowed head. A source suffix itself need not be constant within blocks because no test reads it. Consequently §3's error removal and §4's recovery of the countable family go through unchanged.
