> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rw-choose-scale-last, commit aedc9a664cf5, path jobs/2026-12-30-rw-choose-scale-last/README.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for two claims, which are checked by a second reader (two reports, both by Claude, claude-opus-5-6). First: PA proves that this pile game is equivalent to RW. Second, in "Where simplification stops": the version that scores every full tuple entering the pile is refuted. Changes at import: 2 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-scale-last-and-immediate-scoring-summary.md](../../../reviews/2026-12-31-claude-scale-last-and-immediate-scoring-summary.md), for those two claims only.

# Replay Windows with the scale chosen last

30 December 2026 · Paper proof over PA · [Previous integer game](../../program/quantifier-tradeoffs/RW.md) · [Earlier finite pile game](../three-questions/MATRIX.md)

## Question

For every computable four-coloring of $\mathbb N^d$, $d\ge1$, can you win the following game for any prescribed finite number of turns?

Start with just the empty tuple in a pile. Each turn your opponent removes a tuple $u$. If it has length $d$, record it. Otherwise choose **any nonempty finite** $S\subset\mathbb N$ and put all $u^\frown a$ with $a\in S$ into the pile. Stop early if it empties.

Win if some $t\ge1$ satisfies both conditions.

1. In every set $S$ you played, for every $a\in S$,
$$
 \{\nu_2(a-b): b\in S,\ a\not\equiv b\pmod {2^t}\}
 =\{t-2,t-4,t-6,\ldots\}\cap\mathbb N .
$$
2. For every recorded tuple $x$, the number of colors in its residue class modulo $2^t$ is congruent to $t$ modulo 2.

Here $\mathbb N$ includes zero. Congruence on tuples is coordinatewise. The coloring and turn count are known in advance. You only score complete tuples actually removed.

### Without valuations

Read the lowest $t$ bits of members of each $S$ from least significant to most significant. At each bit, among numbers matching any given earlier bits that occur, either both choices must occur or just one must occur. **Alternate these two requirements, ending with just one.** For example at $t=5$ the numbers of choices are $1,2,1,2,1$. The digit at a one-choice step can depend on the earlier bits. Equivalently at $0\le i<t$, each occupied class modulo $2^i$ has two occupied lifts modulo $2^{i+1}$ if $t-i$ is even and one otherwise.

This is the first condition exactly. A difference of valuation $i$ supplies the other lift above the class of $a$ modulo $2^i$. No uniform upper bound, choice of parity, offer size, or repeated-prefix rule appears in play.

## Equivalence

The previous integer game chooses a common $n$ and parity $p$ before play. It produces $k$ tuples of length $k$ from $[0,4^n)$ by offering $2^n$ choices with all pairwise difference valuations of parity $p$ at each new prefix, reusing the same choices there. A win needs $0<t<2n$ of parity $p$ with the color condition above. Use its diagonal assertion for all $k\ge3$.

**From the previous game.** For dimension $d$ and $r$ turns take $k\ge\max(3,d,r)$, padding the coloring by ignoring the last $k-d$ coordinates. Simulate one full tuple per removal. Its initial entries can follow the removed tuple since all earlier offers were stored. For a short tuple use the next offer as $S$, then complete the simulated play arbitrarily. For a complete tuple simply pad it. Finish unused simulated plays arbitrarily. Each recorded tuple now has a tested extension, and padding does not change the palette of any class.

In a previous-game offer, above an occupied class at bit index $i$ starting at zero, a split is only possible if $i\equiv p\bmod 2$. There are $n$ such indices. Attaining $2^n$ elements forces every allowed split at every occupied prefix. Consequently every winning $t$ works on every set played in the pile.

**Back to the previous game.** Fix $k$ and the coloring. Take a winning pile strategy for $d=k$ and $r=k(k+1)$. The strategy has a finite tree of plays since all choices made by the opponent come from finite piles and the number of turns is bounded. Choose one $2n$ larger than every terminal witness $t$ in this tree. The witnesses can also be bounded directly. The root set must have at least $2^{\lfloor t/2\rfloor}$ elements, so $2n$ can be chosen from the root set alone.

For a nonempty set $S$ call a length admissible when condition 1 holds on $S$. Each set reached by the strategy has at least one admissible length by taking any terminal continuation. All admissible lengths of the root have a common parity $p$. Two occupied classes modulo 2 force Even and one forces Odd. The same $p$ works on every reached set, since every terminal witness works at the root too.

When an offer is needed, let $j$ be the largest admissible length for its $S$ below $2n$. Project $S$ modulo $2^j$. Extend this set to $2n$ bits by taking both choices at each further index of parity $p$ and taking zero at the other indices. This is a legal offer of size $2^n$. For each offered integer $z$ choose a representative $a\in S$ agreeing with it modulo $2^j$.

**Crucial point.** The representative agrees with $z$ at every possible final scale of the continuing history. Different $z$ may use the same representative. All admissible positive lengths through $j$ of parity $p$ survive by truncation in pairs of bits. We never need a guessed final scale.

Simulate the $k$ tuples of the old game. Map the empty prefix to the empty tuple of the pile. At each mapped prefix remove it once to learn its $S$ and use the preceding extension as the offer. Cache this offer and its representative map by the **pile** prefix. A selection $z$ goes to the child labeled by its representative. If that child was already removed, reuse the cached result. Likewise remove each mapped full tuple once for recording. These removals are legal because the parent was expanded and each as yet unremoved child remains available. Different real prefixes may coalesce, while identical ones always receive identical offers. At most $k(k+1)$ removals are needed. A completely exhausted pile has every required result cached. Otherwise finish any leftover turns arbitrarily.

A terminal witness $t$ has parity $p$ and is below $2n$. Each simulated full tuple agrees with its recorded representative modulo $2^t$ at every coordinate, so their color sets coincide. This yields the desired strategy. All operations use finite histories and finite arithmetic induction. Together with the earlier integer-game proof the new statement is equivalent to RW over PA. The direct argument here concerns just the change of games. It does not reverify the older RW reductions.

**Quantifiers.** One may use primitive recursive four-colorings. A winning strategy can be coded by one finite tree with a scale per terminal node. For each of its finitely many palette queries, guess the palette and occurrence witnesses, and universally exclude any additional colors. This gives a $\Pi^0_3$ presentation. With arbitrary program indices the additional disjunct that the program fails on some input is $\Sigma^0_2$. No effective uniform map from coloring indices to strategies is required.

## A second formulation using addition only for the set test

Let $D_t$ be the subset sums of $2^{t-1},2^{t-3},\ldots$ down to nonnegative exponents. Condition 1 is equivalent to requiring every residue modulo $2^t$ to have a unique representation as the sum of one residue from $S\bmod 2^t$ and one from $D_t$.

In one direction, solve a sum bit by bit with carries. Exactly one of the two summands has a free bit at each index. For the converse use the polynomial $P_A(X)=\sum_{a\in A}X^a$ for $A=S\bmod 2^t$ with canonical representatives. Unique representation gives $|A|=2^{\lfloor t/2\rfloor}$. For each $0\le i<t$ of parity $t$, evaluate $P_A P_{D_t}$ at a primitive $2^{i+1}$-th root of unity. The product vanishes and $P_{D_t}$ does not, since its factors are $1+X^{2^h}$ with $h$ of opposite parity. Thus $1+X^{2^i}$ divides $P_A$ by the cyclotomic polynomial formula. Reducing modulo $X^{2^i}+1$ shows equal counts in the two lifts of each class at index $i$. All those splits are forced. The cardinality of $A$ leaves no room for extra splits at any other occupied prefix. This observation is optional and the main reduction needs no algebraic number theory.

## Where simplification stops

* If one only forbids wrong-parity differences and drops required splits, play singleton sets along a fixed tuple. Its positive palette sizes stabilize, so some large $t$ has the required parity. This is elementary.
* With at most three colors, at most three bits suffice. If any first-bit tuple sees an odd number of colors, force it by singletons and take $t=1$. Otherwise every first-bit tuple sees exactly two. Solve the finite perfect-information game on the two lowest bits of each coordinate, with Odd choosing the first bit then Even the second. Odd wins if the resulting palette has odd size. If Even has a winning strategy use its two-bit offers at $t=2$. If Odd has one the resulting palettes are singletons, so append a forced third bit and take $t=3$. A strategy for consecutive bit choices gives the required sets by listing all responses to the free bits at the current coordinate.
* If all full tuples entering the pile are scored immediately, the assertion is false. Take $d=2$ and two removals. Prescribe palette size 4 at the root and at depth 1 of the tree of low-bit prefixes of pairs. From depth 2 on let $b$ be the index of the first 1 among the even-numbered bits of the second coordinate (positions start at 1, default infinity). Use size 3 before depth $2b+1$, 2 there, and 1 afterwards. These sizes are prefix determined and weakly decreasing. Realize them by the cyclic palette construction in the previous integer game. Explicitly give child $i\in\{0,1,2,3\}$ the requested consecutive colors of its parent's ordered list of size $s$, starting at $i\bmod s$ cyclically. Child 0 corresponds to two zero bits. Color an integer pair by the first remaining color when its digits end. Further zeros preserve it, and every requested color occurs by choosing a child starting with it and then zeros. Column 1 has even count and every even column has odd count. At any odd $t=2j+1\ge3$, a valid final set must allow all choices of the first $j$ even-position bits. Some child therefore has $b=j$ and sees exactly two colors. It defeats that $t$ if every child scores. The same example in dimension three works by ignoring an initial coordinate in the coloring.

Run `python3 check.py` with assertions enabled. The script compares the valuation, splitting and tiling tests for all 65,535 nonempty subsets of $[0,16)$ at lengths 1–4. It tests extension to six bits and agreement of representatives at every admissible length. Output was 262,140 set/scale checks, 1,410 sets admitting a tested scale and 11,280 lifts. These local tests do not prove strategy equivalence. No Lean check.
