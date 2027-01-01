> **Provenance.** Imported 2026-12-31. Source: branch cardinals/virtual-woodin-partial-swaps, commit ac280d448445, path jobs/2026-12-31-virtual-woodin-partial-swaps/stages.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Partial swaps with birth dates

31 December 2026 · Paper reduction, subject to the [Partial Swaps interpretation](virtual.md)

**Only one unbounded natural number is needed.** The word length, number of days and number of initial letters can all be $n$. The same letter can serve as an endpoint, a matching label and an argument of the graph. No partition into intervals is specified. The diagonal retains the proposed calibration over ZFC with $\operatorname{Con}(T_{\rm fin})$ for virtually Woodin cardinals. A separate elementary reindexing in §5 avoids the set-theoretic calibration if the word length and the number of cuts remain independent.

## 1. Statement

For each $n\ge3$ and set $F$ of ordered triples of distinct positions in $[2n]$, find a finite chain $A$ of size at most $2^{2^{n^2}}$.

Each letter $a$ has a birth date $r(a)\in\{0,\dots,n\}$ and a matching $M_a$ on earlier letters in the chain. Let $D_a$ be its endpoints and $s_a$ its permutation swapping partners. Exactly $n$ letters, including $\max A$, are born on day zero. On **each** subsequent day the largest available letter strictly below each day-zero letter $h$ must exist and be new. Call it that day's record below $h$.

A word is born with its last-born letter. Join distinct words in $A^n$ if, reading their concatenation with the lexicographically larger word first, in each triple of $F$ either a letter repeats or the first swaps the other two. Find an independent set $K$ in this graph.

**By tomorrow** means by day $t+1$ whenever the inputs are available by day $t<n$.

* By tomorrow, $s_a(x)$ must be available given $a,x$, and a word outside $K$ must have a lexicographically earlier neighbor in $K$ given that word.
* For two records $u<v$ below the same $h$, by tomorrow given $u,v$ find a letter $a<h$ and one member of $D_a$, with the following properties of the **whole** family $D_a$.
  * For every $b\in D_a$, $M_b$ matches part of $[u,v]$ into $(v,h)$ and has no other pairs. Applying $s_b$ letterwise preserves membership in $K$ on words whose letters are each **covered in** $[u,v]$, **smaller than** $u$, or **born before** $u$.
  * Given $b\in D_a$ and $x\in[u,v]$, by tomorrow some $c\in D_a$ has $M_c\supseteq M_b$ and $x\in D_c$.

In the last line the clock uses the dates of $b,x$ alone. The family is fixed once for $u,v,h$, independent of the extension requests. In formulas, for every $b,x$ with $\max(r(b),r(x))<n$ we require $r(c)\le 1+\max(r(b),r(x))$. A pair with the later record born on day $n$ has no family requirement.

For example, at $n=3$ take $A=\{0,\ldots,26\}$, day-zero letters $8,17,26$. Below each $h$ use the seven letters $h-7,\dots,h-1$, writing them locally as $1,\dots,7$. Make 1 available on day 1, 2 on day 2 and all remaining letters on day 3. In each copy let 7 swap 5 and 6, let both 5 and 6 swap 1 with 3, and use no other swaps. With $F=\varnothing$ take the lexicographically first word alone. Of the three remaining letters make $0$ available on day 1 and $9,18$ on day 3. Thus the first word is already available on day 1, meeting the earliest possible deadline. The only required pair of records per copy is $1,2$, and its family first appears on day 3. See the [28-letter example](virtual.md#1-finite-question) for incompatible continuations in the uncompressed version.

## 2. Why this is a bounded search

First allow arbitrary finite sizes. Write $X_l$ for all letters born by day $l$. Fix the chosen families, and let $H=n^3$ bound their number. Thin to $Y_l\subseteq X_l$ starting with $Y_0=X_0$. Retain old letters. In passing from $l$ to $l+1$ do the following.

1. Keep the next $n$ records, all swap images of pairs in $Y_l$, and one earlier kept witness for every rejected word over $Y_l$.
2. For each family whose later record has date $l$ keep its label and one available member. For every family, for each member $b$ and requested point $x$ already in $Y_l$, keep an extending label $c$ due by day $l+1$. In this step use the **original** supports, even for families whose own labels have yet to be retained.
3. For labels newly required on day $n$ keep the partner witnessing membership in the family and, for an extension, the partner of its requested point. For earlier deadlines these partners are retained automatically at the next step.

Restrict to $Y_n$ and set birth dates to first retention. All dates weakly increase and all records and their dates persist. The members retained as witnesses still belong to the relevant supports. Newly discarded pairs cannot create a new extension obligation, and inclusion of old matchings persists under restriction. Tested words use covered points with the same images, and the set of letters born before a given record only shrinks. Triple tests among retained letters are unchanged. The induced $K$ is independent and still supplies the required earlier witnesses.

Consequently a size bound is $q_n$, with
$$
 q_0=n,\qquad
 q_{l+1}=q_l+n+q_l^2+n q_l^n+3n^3(1+q_l^2).
$$
For $n\ge3$, this is at most $n^5q_l^n$ per step, so $q_n\le n^{4n^n}$. Its binary logarithm is at most $4n^{n+1}\le 2^{n^2}$, checking 3 directly and using $\log_2 n\le n/2$ thereafter. This proves the stated **$\Pi^0_1$** bound by elementary finite reasoning. At fixed $n$ even $F$ has a bounded search space.

## 3. Upper direction

Use $n$ virtually Woodin cardinals $\delta_1<\cdots<\delta_n$, with alphabet $\delta_n+1$ before sampling and just these $n$ cardinals as day-zero letters. Before computing $K$ in lex order, index every bounded collection of finite matchings below each $h=\delta_j$ by $h$ disjoint copies below $h$. Place the copies for $h$ strictly above the previous day-zero letter, if any, and above the endpoints of their matchings. As in [§3 of the original argument](virtual.md#3-upper-proof), give each member two fresh labels and let a fresh family label swap those copies in pairs. There are at most $h$ collections, each of size less than $h$. At each step fewer than $h$ labels have been used within that interval, by regularity. Never use day-zero letters as labels.

Each day add the provisional points required by the deadlines, then choose each new record below $h$ above the previous endpoint and all provisional letters below $h$. Take it to be a critical point for the restriction of $K$ below $h$ and all sections obtained by fixing any positions at letters already present **yesterday**. This includes higher endpoints, even the top letter. The choices for different $h$ are in disjoint intervals. As before, for an earlier record $u$ and a later one $v$ below the same $h$, the virtual jump through $v$ gives a bounded collection of finite matchings all of whose members can be extended to each point in $[u,v]$. The new deadline begins only when both records have been chosen.

For the next day take a copy with its family label and **all** member labels disjoint from the entire current sample. Arbitrary earlier greedy blockers or swap images can have included some labels of other copies. Only finitely many copies could have been touched, so a fresh one exists. Thus no obligation involving an already born member of this particular family has been missed. Include the family label and a starting member, and on later days extend every currently present member for every currently present request. Include the partners witnessing membership and coverage on the last day as in §2. The global greedy set restricted to the final sample is independent. Every retained family member, even a last-day one, is a restriction of a genuine finite part, so the global preservation rule holds. This proves each instance uniformly under the corresponding numeral axiom, hence the full finite assertion from $\operatorname{Con}(T_{\rm fin})$ over ZFC by the bounded search.

## 4. Lower direction with word length tied to the clock

We explain the changes to [§§4–5 of the original argument](virtual.md#4-from-the-finite-problem-to-a-linear-order-with-partial-symmetries). They matter because the number of ceilings grows with the word length and a naïve projection of $K$ need not preserve all the required equivalences.

**Keep a fixed number of ceilings.** To obtain a model with $m-1$ virtually Woodin cardinals use the first $m$ day-zero letters $h_1<\dots<h_m$, in instances with $n>m$ tending to infinity. In the union of standard stages of the ultraproduct, which we first form with all letters available at those stages, do the ordinary model construction on the segment **strictly below** $h_m$. Regard $h_m$ as an external parameter to the word tests. Every quantified variable in the ordinary queries can be guarded by $x<h_m$, with the order and swap tests on smaller letters unchanged. Recursive definitions can use the guarded earlier references. The first $m-1$ ceilings are now proper boundaries. At each $h_j$ its daily records are cofinal in the segment below it, since each letter appears by a standard day. Crucially, every designated family label for that segment is below $h_j$. Its members and their endpoints are even smaller, so the family and all its extensions remain available inside the segment used for coding. All the needed parameters, including the frozen $h_m$, can be accommodated by taking a late enough record. Each root has a starting member and every old member, even one covering nothing, can be extended to any one more point by a standard later day.

**Padding the tests.** For a finite fragment fix the original compiler's word length $d$. For each $n\ge d$ place every triple in the first $d$ slots of each half, shifting second-half indices to start at $n+1$. For words $w$ of length $d$ define
$$
 K^*(w)\quad\Longleftrightarrow\quad \exists\sigma\in A^{n-d}\quad w\sigma\in K .
$$
Two different adjacent $d$-words cannot both be in $K^*$, since all their extensions are adjacent. If a word over $X_l$ is outside $K^*$ for $l<n$, pad it by the maximum day-zero letter. Its earlier kept blocker by day $l+1$ has a different $d$-word prefix by the definition of $K^*$. This gives an earlier blocker in $K^*$ over $X_{l+1}$. Therefore the full greedy equation holds for $K^*$ in the union of the standard stages.

For the particular graph compiled in the original proof, a correctly formatted query head has **no transition to itself**, even allowing arbitrary auxiliary suffixes. This is the gate change, phase change or flag change in the compilation. In particular the order comparison has a different terminal flag even on a tie. On such a query $w$ of nonterminal letters the following holds already in the finite sample:
$$
 K^*(w)\quad\Longleftrightarrow\quad w(\max A)^{n-d}\in K.
$$
If the padded word were rejected, its blocker cannot have the same prefix by the head change, and a different prefix would contradict independence of $K^*$. Every matching fixes $\max A$, and that letter was born on day zero. At late records the tags are fixed and the image of the root query has the same correct format. Swap closure keeps each of its letters available at a standard later day. Thus preservation transfers to the required queries on $K^*$ in the limit. This argument does not presume preservation on arbitrary projected words. The original finite compiler now supplies the requested first-order family assertions for every finite fragment, so compactness and the internal forcing argument apply. Arbitrarily many proper boundaries give the claimed consistency conclusion.

## 5. Two controls on the simplification

**A direct arithmetic reindexing.** A less aggressive version removes the partition data from the original problem with no change of proof theory and no appeal to the proposed calibration. Use $m$ day-zero letters including the minimum, one cut immediately below each day-zero letter except the minimum, and one extra cut above the alphabet. Use records on days $1,2,\ldots$ below each cut. Keep the original word length and day count independent, keep the original deadlines (including the lower limit $j+1$ on extension tests), and permit labels anywhere. Use the original penultimate-stage tests. This version is equivalent to the original family over PA. From old to new take just the interval minima as day-zero letters and keep $X_i$ unchanged for $i\ge1$. The preserved extra parameters at the first record now form a subset of those originally required. For the reverse take one extra day, split into intervals beginning at the day-zero letters, and use $X'_i=X_{i+1}$. The maxima below the successive cuts are the maxima in those intervals. Since every untouched interval minimum is present there are no empty blocks. This reindexing is separate from the stronger changes in §§1–4.

**Why exact global greediness fails.** Requiring a full greedy scan of every word on the finite alphabet would destroy the candidate. Choose the graph compiling the immediate-predecessor relation by the original finite gates. The nonempty earlier-neighbor equation now holds at every word, so the query computes literal succession in the entire finite chain. The finite compiler requires finitely many low tags, available below a sufficiently late record $u$ by the many previous records. Take a later record $v$ early enough to make one extension. A family member covering $u$ must send it past $v$ while fixing its immediate predecessor. Both letters can be used in one query. This contradicts preservation of literal succession. With padded words the same unchanged-head argument applies at every word. The present global **independence** condition with a deadline for rejections leaves final-day rejections unrestricted, exactly where that obstruction can be avoided. Choosing every stage to be an initial segment is also untenable. The day-zero maximum in §1 would already exhaust the alphabet. In the original one-interval formulation the union of standard stages would have immediate predecessors at every nonminimal point, yielding the same contradiction by the compiled query there.

No Lean verification. The negative result, size bound and reindexing are separate from the set-theoretic comparison. The main review points in §§3–4 are the freshness of a whole chosen family, the guarded interpretation below an actual ceiling and the distinction between query preservation and arbitrary projected-word preservation.
