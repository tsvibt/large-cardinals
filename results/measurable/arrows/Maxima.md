> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-prefixes, commit 533829f921a5, path jobs/2026-12-30-measurable-prefixes/Maxima.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Two equal maxima

30 December 2026 · Paper equivalences over PA · [Previous two-map version](README.md) · [Finite tests](check_maxima.py)

The integer map disappears. A single set-valued map expresses both selection and stopping by the same operation. The gap parity becomes the parity of one position. There is no need to compare information from different rows of the partial map.

## The question

Write $[n]=\{1,\ldots,n\}$, $X=\{0,1\}^{2n}$ and $T_j=T\cap[j]$. Write $U\vee V$ for the lexicographically larger membership string, reading position 1 first with $1>0$. In particular $\vee$ here means maximum. Two partial maps conflict if they disagree at a common argument.

**For every $k\ge4$, does some $n\ge k$ work?**

Take any $A\subseteq X\times 2^{[n]}$ in which each string occurs with a set of size at least $n-k$.

Find $C\subseteq X$ of size $2^n$ whose pairwise first differences have a common parity $p$, numbering bits from 1. Put $A_C=\{(x,T)\in A:x\in C\}$.

Every family of $2^{nk}$ pairwise conflicting $k$-entry partial maps
$$
 f:A_C\rightharpoonup 2^{[n]}
$$
must contain an $f$ admitting a single $h\in[n]$ with the following property.

For each row $x$ used by $f$ there is a point $(y,U)\in A$ such that $y$ agrees with $x$ through bit $2h$, the third smallest member of $U$ has parity $p$, and, with $m=|U_h|\ge k$,
$$
 \boxed{\qquad f(x,T)= U\vee T_m= U\vee T_h\qquad}
$$
for every entry in that row.

Here $k$-entry means domain of size exactly $k$. Both $h$ and the single $U$ per used row matter. All maxima compare full $n$-bit strings including trailing zeros, and $U$ itself is **not truncated**.

## Why this is shorter

The number $2^{nk}$ is the maximum possible family size. Equivalently, **every largest conflicting family contains such a map**.

At a point where $T_h\le U$ the answer has to be $U$. At a point where $T_h>U$ the answer has to be precisely $T_h$, and all of $T_h$ must lie in $[m]$. Indeed $T_m\le T_h$ and the only way the smaller maximum can equal $T_h>U$ is $T_m=T_h$. Thus the answer itself records the entire initial segment that has stopped growing. No separate last-mark value is needed.

For example take $U=\{2,4,7,9\}$, $h=9$, $m=4$. An input $T=\{3,6,8\}$ gives $U$. An input $\{1,4\}$ gives $\{1,4\}$. An input $\{1,5\}$ makes the equality fail.

The identity also says that $U\vee T_j$ stays constant for every $m\le j\le h$. The two endpoints suffice by monotonicity. Both matter. If either endpoint is omitted the resulting uniform question has an elementary proof in PA, given below.

## Can we take the selection from the same row?

For arbitrary relations this fails at $k=4$ for **every** dimension. [The obstruction and a same-row equivalent](Rows.md) give the example and the precise variant in which this works.

## Exact claim

Separate the parameters by replacing the lower bound $n-k$ on the size of one set per fiber with $n-d$, retaining width $w$ and $m\ge w$ in place of $k$. Call the finite property $M(d,w,n)$ for $d\ge1$, $n\ge w\ge4$. Write $L_d$ for the [one-board leftmost-path principle](../grid-and-path-windows/One-board-leftmost-paths.md#1-finite-question), restated in [the previous proofs](Proofs.md#the-starting-principle).

The paper reductions below give
$$
 L_d\quad\Longleftrightarrow\quad
 \forall w\,\exists N\,\forall n\ge N\ M(d,w,n)
 \quad\Longleftrightarrow\quad
 \forall w\,\exists n\ M(d,w,n).
$$
The question above is equivalent to $\forall d\,L_d$. In the diagonal-to-fixed direction use any width at least $\max(d,w,4)$ and the refinement argument below. This gives the same fixed-$d$ hierarchy as the previous two-map problem. The [plus version](#the-plus-version) needs one extra restriction. These are equivalences of sentences. The transformations need not preserve the individual dimensions or witnesses. The paper does not rely on the earlier proposed reflection bounds.

## The extremal family

Set $B=2^{[n]}$. Among all total maps $A_C\to B$, a partial map on $w$ arguments has exactly the fraction $|B|^{-w}$ of all completions. Two completion sets are disjoint exactly when the maps conflict. Equality in the bound $|B|^w$ means these sets partition the total maps. The bound is attained by fixing any $w$ arguments and using all possible values there. There are at least $2^n$ arguments.

Call a partial map good at $h$ if it satisfies the row condition, keeping $m\ge w$ even for smaller domains. Restriction preserves goodness at that same $h$. A partition into parts fixing at most $w$ entries can be refined to one fixing exactly $w$ entries by assigning fresh coordinates within each part in all ways. Consequently the exact-width conclusion also works with partitions of width at most $w$, and a larger width implies the corresponding smaller width when the dimension is large enough.

Here is the finite transfer used in both directions.

* The extremal-family conclusion gives a way to answer up to $w$ successive coordinate queries, retaining answers, such that some common good level exists after every prefix. Otherwise finite backward induction produces a query procedure forcing failure. Its terminal partial maps partition the total maps into bad parts of width at most $w$, contradicting refinement. Repeated queries reuse their answers.
* Conversely the ability to answer $w^2$ queries suffices for the conclusion. Pick a still compatible part. Query every unknown coordinate it specifies, even after finding a disagreement. If the part is realized, restrict to it. Otherwise every surviving part has gained at least one known coordinate, since it conflicts with this part at a previously unknown coordinate. In $w$ passes a part is realized. There is always a survivor by completing the answers arbitrarily.

This is the product case of the earlier [Conflicting Trees search](../../rw/conflicting-trees/README.md). The sets $C$ are precisely the sets of plays compatible with one bit strategy. There can be splits only at positions of parity $p$. Having $2^n$ plays forces all those splits at every occupied prefix. Even $p$ means Keeper controls A, the first bit of each pair, and odd $p$ means Keeper controls B.

## Changing the default side

We will want the default to have the parity of $d+3$. Let either side own the final default in the definition of $L_d$. Retain the usual ownership of grid columns. In the plus game the extra entry always belongs to the side opposite the default. The two default conventions give equivalent principles.

To derive the convention with the other default for $k$ rounds, take the available convention for $k+1$ rounds with horizon $N$. In a board to be solved of horizon $N-1$, use bits $2,3,\ldots,2N-1$ of the simulating play, so ownership of the bits is reversed. Represent grid entry $(i,j)$ by $(i,j+1)$, the extra entry by the extra entry if present, and the default by the default. Put each nondefault mark $t$ at $t+1$. Unused entries allow only empty paths. The delay requirement holds, and the data for pair $t$ are available by pair $t+1$. The default retains all prefixes of the full path.

Project the commitment by fixing the skipped opponent bits and simulating the other skipped bits. Every compatible target play has a compatible lift. A live reply in an unused entry cannot occur in the first $k$ rounds because a further inspection is possible. Project nondefault replies by subtracting 1 from their times and use the full target default on a default reply. No path in that same default entry can precede the full one. All target attacks therefore translate to attacks on the stored replies. Subtract 1 from the cuts. Old live counts suffice, and quiet windows translate exactly. This works in either direction.

We also use persistence of a winning horizon for fixed round count. Restrict any larger board to the smaller horizon, truncating paths and retaining only the smaller grid indices. Use the smaller winning strategy, extending bit choices arbitrarily and using its nondefault paths unchanged. Paths are legal by the prefix condition. Use the full default whenever the smaller strategy returns a default. An attack in a retained entry truncates to a legal attack, with a visible first difference preserved. An attack in an omitted grid entry has no marks at the smaller horizon by delay. Simulate an arbitrary filler play for that action, since the actual quiet record will pass all inspections. Thus all sufficiently large horizons work.

## Forward proof

Take $r=w^2$, and use the original game with the chosen default, for a sufficiently large number $K$ of rounds. For instance $K=2^{10(r+1)}(2d+30)$ suffices. Take any working horizon $n$. Use the convention with default parity $d+3$ modulo 2.

For a point $(y,S)\in A$ with first three elements $g<a<c$ and $g\le d$, put the remaining tail at grid $g$, entry
$$
 (i,j)=(a-1,c-2).
$$
The legal nonempty paths on play $x$ are exactly initial segments of such tails ending at a time $t$ for which the witnessing $y$ agrees with $x$ through bit $2t$. Always allow the empty path. The indices are in range, both below every tail mark, and the triple order is exactly the entry order. The column parity is the third-position parity.

Use the winning bit commitment to define $C$. To answer queries, on the first use of each row $x$ submit its play, keep its live path $P$, and take one filler round by submitting any compatible play. For a grid reply choose a single witnessing $(y,U)$ for the entire $P$. At every eventual cutoff $h$ leaving a spare round, $P$ must have a further mark after $h$, by the next live inspection. Hence $x,y$ still agree through bit $2h$ and $U_h$ is the header followed by the marks of $P$ through $h$. Its header is visible after the filler.

For a default reply take $(x,[d+1,n])$ with inclusive interval notation. Indeed a set accompanying $x$ with at most $d$ omissions either is this interval or has minimum at most $d$. In the second case, after deleting three positions the tail supplies an earlier grid attack missing at most $d+3$ times. The next $d+4$ disjoint inspection windows could not all miss it. This contradicts the available reserve. Thus the required interval occurs, and its third position has the right parity.

### Answering one entry

At an intermediate cut we can decide whether a time $t$ will be seen by the eventual cutoff. With $2s$ usable rounds, if some continuation following the strategy reaches $t$ in at most $s$ rounds, simulate it now. Otherwise limit the remaining simulation to $s$ rounds so it will stay below $t$. Each decision costs at most half the reserve. Every earlier decision persists within the remaining budget.

For a query $(x,T)$ the selection $U$ in its row is already fixed. If $T\le U$, give $U$. Otherwise decide visibility of the first difference. If invisible give $U$ again. In both cases $T_h\le U$ at any eventual cutoff under consideration.

In the remaining case $T_h>U$ is already forced. Decide visibility of the first three positions of $T$, or all its positions if fewer. If fewer than three will be seen then the entire trace is now fixed, so return that trace. Otherwise the minimum of $T$ is at most $d$, since no set starting later can beat a grid selection or the default interval. Its tail is a legal path on **this same play** $x$. It precedes the stored path, either by entry or by a first difference already visible in the tail. In the latter case the representative and the stored path agree through the current cut after the header by the spare inspection argument. Submit this tail as a quiet record and return $T_q$ where $q$ is the new cut. All three initial positions have been reached. No later inspection can see an additional mark of this tail. Consequently the returned set is exactly $T_h$.

After the queries take $d+2$ final filler rounds, ending at $h$ with a spare round left. For each grid reply the last live inspection gives $m=|U_h|$ greater than every cut at which a stopped trace was returned. For a default reply $m=h-d$ has the same property. All these counts are at least $w$. Thus for every stopped trace we have $T_m=T_h$ and every other query gives $U$ at both endpoints. This proves the identity. Per query we used at most two setup rounds, four visibility decisions and one attack. The stated $K$ leaves the spare rounds required throughout, even charging a factor of two for each single round or decision, with the final fillers taken directly. The extremal-family transfer finishes the forward proof.

Unlike the two-map proof, there is no need to make choices in neighboring rows agree. Each queried competitor is evaluated against a selection stored on its own row.

## Reverse proof

To play $k$ rounds of $L_d$ with the same default convention, take
$$
 D=d+8,\qquad w=1+k(D+k+1).
$$
Use the asserted dimension $n\ge w$. Put $N=\lfloor n/D\rfloor>k$. Project a long play $z$ onto its bit pairs at times $D,2D,\ldots,ND$.

### Encoding a board

For each $z$ include in its fiber of $A$ the following sets.

* For every grid path $P$ on the projected play in grid $g$ at $(i,j)$ include
$$
 \{g,\ d+2+i,\ d+4+i+j+((d+i)\bmod 2)\}\ \cup\ \{Dt:t\in P\}.
$$
* Include the default interval $B=[d+1,n]$, supplying the size hypothesis.
* Include $\{1,2,t\}$ for every $4\le t\le n$.

The third header position has parity $j$ and is smaller than every tail position by the delay rule. Even for an empty path it is at most $d+3+2N\le DN$. The header orders the entries correctly. Each candidate with $|U_h|\ge w$ has a visible header, cannot be a three-element set, and misses at least one of positions 1 and 2. In particular
$$
 m=|U_h|<h.
$$

Obtain $C,p$ and answer up to $w$ queries by the extremal-family transfer. Restrict the strategy represented by $C$ to the projected play, fixing skipped opponent bits to zero and simulating the other skipped bits. This gives one commitment for the board and a canonical lift $x\in C$ of each compatible play.

### Forcing selection and forcing progress

A query $(x,B)$ forces its answer to be the selected $U$ at **every** later good level. Indeed $B_h$ has last position $h$ since $h\ge w>d$. If $B_h>U$ the equality of maxima would force $B_h=B_m$, impossible for $m<h$. Consequently the answer fixes the entire set $U$, even though a witnessing first coordinate $y$ could vary with $h$.

At every stage with such an answer let $H$ be the least good level for all entries queried so far. It exists and never decreases because the set of good levels can only shrink. Suppose the selection at $x$ is fixed. For $4\le t\le H$ query
$$
 (x,\{1,2,t\}).
$$
At every subsequent good level $h$ this set beats $U$ by its first two positions. The equality of maxima forces $m\ge t$. Since $h>m$, taking $t=H$ forces the least good level to increase strictly. Such a query at $H$ could not already have been made on this selected row. The strategy for answering queries guarantees room for every increase within budget.

### Simulating the rounds

First fix the selection at an arbitrary $x_*\in C$ using $(x_*,B)$. We start with $H\ge w\ge Dk$. At the start of a round let $H_0$ be the current least level, with $Dp_0\le H_0$ for the current board cut $p_0$ (initially $k$).

* On a request for a play with lift $x$ query $(x,B)$, reusing any earlier answer. If $U=B$ use the full default. Otherwise the header determines the entry. Of all $y$ with $(y,U)\in A$ choose one with longest agreement with $x$ in pairs. Truncate the encoded path to marks $t$ with $Dt$ at most this number of pairs. This is legal by prefix dependence. At every later good level $h$ the longest agreement is at least $h$, so the fixed reply agrees with the encoded tail through projected time $\lfloor h/D\rfloor$.
* On an attack against that record query $(x,T)$ with the code of the attack on the lifted play itself. There are no attacks from the default, since all default replies are full.

For each strictly older live record make the three-element query at its lift with $t=H_0$. Then force $D$ successive increases of the current least level at $x_*$. Let $H_1$ be the resulting least level. The new board cut $q=\lfloor H_1/D\rfloor$ is strictly above $p_0$ since $H_1\ge H_0+D$. At most $1+k(1+k+D)=w$ queries suffice in all. The inequalities use the old cut before the moves of this round, even if the first query already raised the least level.

### Checking both kinds of record

An older live grid selection now has $m\ge H_0$ marks through $H_1$, including its three header positions. Therefore its decoded path has at least $H_0-3>p_0$ marks through $q$. Full defaults have $q$ marks.

For a quiet record let $H_a$ be the least good level at the end of the attack round. Its code $T$ satisfies $T_{H_a}>U$. For an earlier entry, its first differing header position is smaller than the corresponding visible position of the selected header. Against the default the first position is already decisive. At the same entry the attack's first difference was visible at the old board cut, so it is preserved at $H_a$ by the time dilation and the choice of longest agreement. These first differences persist at all later good levels. Thus in every strictly later round
$$
 T_{H_a}=f(x,T)=T_{H_1}.
$$
Since $H_a\le H_0$, the attack has no mark at $Dt$ for $H_0<Dt\le H_1$. This is exactly the required silence in the projected window. No new record needs inspection in its own round. This proves the reversal.

## The plus version

For $L_d^+$ allow $d+1$ omissions. For every set of size at least three with minimum $d+1$ require its third member to have parity $d+3$ modulo 2. Nothing else changes.

In the forward proof use the default parity $d+4$ modulo 2, the opposite parity at the extra entry, and the interval $[d+2,n]$. Put the sets starting at $d+1$ with at least three marks into the extra entry, **removing just the first position** to form the tail. Include its initial segments by the same prefix rule. Even a one-mark prefix has a witness with a third position of the right parity. All comparisons within the entry are comparisons of the tails. Allow $d+3$ final fillers and use $d+1$ in the reserve estimate. A near-full set beating the default now yields an attack with at most $d+4$ missing positions. In the query procedure only minima above $d+1$ are too late to beat a selection.

In reverse add the codes $\{d+1,d+2,d+3\}\cup\{Dt:t\in P\}$ for paths at the extra entry, change $B$ to $[d+2,n]$, and otherwise proceed unchanged. The three-element queries have minimum 1 and $d\ge1$. The new codes have the required parity and miss position 1. This supplies the same two implications.

## Both endpoints are essential to this argument

If the equation requires only one of the two maxima, take $n\ge 2k$ in the diagonal problem and choose at every $x$ one $U_x$ from its fiber of size at least $n-k$. Color $x$ by the parity of the third position in $U_x$. Finite backward induction in the bit game where A wants even and B wants odd gives a compatible set $C$ of size $2^n$ with this parity equal to the parity of every first difference. Set $h=n$, $y=x$. For whichever endpoint remains, the prescribed maximum now defines a **total** map on $A_C$. Every largest conflicting family contains its restriction to a member's domain, by the partition count. This proves each one-endpoint version by elementary finite reasoning. No unproved strictness assertion is needed.

## Checks and handoff

Run `python3 check_maxima.py` in this directory with assertions enabled. It uses the Python standard library. The run checked 524,288 instances of the maximum identity, 2,044,040 comparisons of codes and 306,434 three-element tests with one to three grids, both default conventions as determined by parity, both plain and plus versions, and all delay-compatible tails through time 4. It also checked 400 query-budget instances and 72 maximum-family/input pairs for partial Boolean maps on three arguments. The same-row check covers 83,204 triples of parameters.

The reductions are paper arguments using finite searches and primitive recursive bounds in PA. The checks concern local finite steps. There is no Lean formalization or new verification of the reflection results. For review, focus on the two possible times at which a larger input stops, the longest-agreement choice in the reversal and the change of default side. Further simplification might try replacing the arbitrary relation by a more familiar class of finite objects. Omitting either endpoint of the identity already leads to the elementary argument above.
