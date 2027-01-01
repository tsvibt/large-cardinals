> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-prefixes, commit 533829f921a5, path jobs/2026-12-30-measurable-prefixes/Complement.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Eliminating the fallback by taking complements

These are finite paper reductions over PA from the [one-board principle](Proofs.md#the-starting-principle). They use [Two equal maxima](Maxima.md) for the counting and query arguments. No relation, default candidate or fiber-size hypothesis occurs in the questions. The second version keeps the number of grids fixed.

## Statement

Let $X=\{0,1\}^{2n}$, $T_j=T\cap[j]$, and let $\vee$ take the larger membership string in lexicographic order, with position 1 first and $1>0$. Write $\bar T=[n]\setminus T$. Two partial maps conflict if they disagree at a common argument.

**For every $w\ge 6$, does some $n\ge w$ work?** Put
$$
 W=\{T\subseteq[n]:2\le |T_w|\le w-2\}.
$$

Take any family $\mathcal H$ of $w$-entry partial maps
$$
 X\times W\rightharpoonup 2^{[n]}
$$
such that every $2^n$ rows support $2^{nw}$ pairwise conflicting members. Support means every argument of each of those members has its first coordinate in the given rows.

There must be $f\in\mathcal H$, $h\in[n]$ and a parity $p$ such that distinct rows of $f$ first differ at positions of parity $p$, numbering from 1. For each used row $x$, take an argument $(y,S)$ of **any** member of $\mathcal H$, with $y$ agreeing with $x$ through bit $2h$. It must be possible to choose such an argument and $U\in\{S,\bar S\}$ with fourth smallest position of parity $p$ and $m=|U_h|\ge w$, satisfying
$$
 f(x,T)=U\vee T_m=U\vee T_h
$$
at every entry in that row. The same choice works throughout the row.

**Fixed level.** For $d\ge1$, instead use
$$
 W=\{T\subseteq[n]:\min T=1,\ 6\le\text{second smallest member of }T\le d+5\}.
$$
Require $n\ge\max(w,d+6)$ and quantify over $w\ge6$ as before. Only arguments are restricted to $W$. A selection $U$ can also be a complement. This statement is equivalent to $L_d$, while the first question is equivalent to $\forall d\ L_d$. For $L_d^+$ use the fixed-level condition with upper limit $d+6$, requiring an even fourth position whenever the second is $d+6$ and a fourth position exists.

## Why the support condition works

For any $2^n$ rows, a conflicting family of the indicated size partitions the maps on those rows into cylinders. A partial map with $w$ entries specifies the fraction $2^{-nw}$ of all completions. As in [the extremal family lemma](Maxima.md#the-extremal-family), the ability to answer $w^2$ successive queries with some common good level implies a good member of every such partition. At each pass inspect every coordinate of one still possible member. If it fails, every survivor has gained an entry. A partition into bad members can conversely be obtained if $w$ successive queries cannot be answered. Branch over every response to the counterstrategy, then pad every shorter terminal domain to width $w$ in all ways. Goodness at a common level survives restriction with the width parameter held constant.

In the forward direction the permissible selections come from the union of domains and their complements in the second coordinate. In the inspection argument, query only actual arguments of the chosen partition. Thus every queried row really has an available pair.

For the reverse direction a board will specify a set of permitted arguments at each row, including an anchor. Provisionally allow selections from this whole set of arguments across all rows, and also from their complements. If for every $2^n$-element parity clique the query game fails for its parity, take the union of the bad partitions just described. Each map has its rows in that clique. To rule out a witness of the **other** parity, first request the anchors at two distinct rows in each clique. Equivalently, use the query game with those two forced initial requests and only $w-2$ additional requests. The two distinct rows determine the parity of every terminal member. For every $2^n$-element row set without uniform parity, include all $2^{nw}$ assignments on a fixed $w$-entry domain there using anchors on rows exhibiting both parities. At most four rows suffice, and there are enough distinct anchor arguments for padding. None of these extra members can witness the conclusion. The union uses only permitted arguments, so it cannot supply an extra selection that repairs any bad member. This contradiction yields a parity clique with the answering property including the two initial requests. It gives the usual single bit commitment because all splits of its parity must be full.

## Forward, balanced condition

Use $\binom w2$ ordered grids indexed by the first two positions of $U$ in lexicographic order. Both positions are at most $w$. For every available point, including complements, place the tail after the first four positions at entry $(a-1,c-2)$ where $a,c$ are the third and fourth positions. Include each nonempty initial segment when the point's row agrees with the play through its last mark in pairs. Allow the empty path everywhere. Both indices are below each tail mark. This is a legal board and the entry order agrees with the first four positions.

For sufficiently many rounds, fix the winning bit commitment and the corresponding row clique. Use its supported partition. On first use of a row submit the play and take a filler round. A default reply is impossible with enough rounds left. Indeed the argument on this row and its complement give two earlier paths covering every time except at most eight deleted positions. Attack successively with both. The next nine disjoint quiet windows are impossible. For a set of fewer than four positions use an empty attack at any grid entry. So a stored live path yields a full witnessing selection $U$ of the right parity, with the witnessing row agreeing through every eventual cutoff by the spare inspection argument.

Handle queries as in [Answering one entry](Maxima.md#answering-one-entry), deciding visibility of the first difference and at most four initial positions. If $T_h\le U$ is forced, answer $U$. If $T_h>U$ and fewer than four positions are visible, return the fixed visible trace. Otherwise attack with the tail after the first four positions and return the trace through the cut just after the attack. All subsequent quiet windows exclude further marks. A final inspection gives every stored live selection more marks than every previously returned stopping cut. Thus the two maxima agree.

## Forward, fixed level

Use grid $g$ for raw sets with second position $g+5$. The same two indices and tails work. In the plus case put the extra sets at the last A entry and remove just the first two positions from their tails. Use raw sets only to construct the board. Every complement starts with $2,3,4,5$ and has the parity of the B default.

On a default reply, keep the complement of the **first queried set on that row** as $U$. Every raw argument $T$ beats $U$ at position 1. Answer each by the stopped-trace procedure above. In particular $\bar U$ itself stops. If the last stopping cut is at most $q$, at an eventual level $h$ we have $|U_h|\ge h-q$. Here we require $h>2q$. The following short clock construction gives this without a bound on the numerical sizes of individual cuts.

### Obtaining a late last inspection

Use the preliminary clock from [the one-board argument, §3](../grid-and-path-windows/One-board-leftmost-paths.md#the-clock). Here are details to keep the transfer finite. With $N$ bit pairs in the game use $n=N-1$ in the question. First pair $11$ selects our board, shifting its marks up one time. First bit 0 selects a clock for B. Pair $10$ selects a clock for A. On a clock for side $S$, its opponent writes $1^m0$ followed by $m$ bits for $i<2^m$, starting at time 2. Let $b$ be the first bit of $S$ strictly after this message. From time 3 until the answer mark everything, and from the answer onward mark $t$ exactly when $b=[i\le t]$. Use prefixes of this list at $(0,0)$ for A or $(0,1)$ for B in grid one. On B's clock also allow the dense A list from time 3 at $(0,2)$. All other nondefault entries allow only empty paths.

The side controlling the clock input cannot commit to enter that clock. Two plays differing at the answer give paths covering every time from 3, also when the input never finishes by using the same play twice. Any sustained reply of the input side is later. Two attacks and one more inspection refute it. Thus the commitment yields access to pair $11$ and to the clock for its own side. On the latter, a sustained reply must use the clock path. A B default reply loses to the dense A path.

At an old cut $P\ge32$ with at least eight rounds left choose $m=\lfloor P/4\rfloor$. All input and answer bits fit by $P$. Fix all unused opponent bits. The answer for 0 must be 1 or there is no fresh mark. If $i$ is the least zero answer, submit $i-1$ and $i$ consecutively. Each of two further disjoint windows must contain $i-1$, impossible. Thus all answers are 1. The largest input followed by a filler forces the cut to at least $2^m-1$. Apply this after all queries. The final level $h$ is the resulting cut minus 1. It exceeds twice every preceding projected stopping cut, with room for a spare inspection. Therefore the default selections as well as the grid selections have enough positions. In both forward arguments one may take $K=2^{12(w^2+1)}(2d+2w+50)$ rounds, replacing $d$ by $\binom w2$ in the balanced case. Each decision about visibility retains at least half the remaining reserve. The clock's final two rounds and its contradictory continuations fit within that reserve.

## Reverse constructions

To obtain $k$ rounds in the game with $d$ grids choose $D=d+16$ and $w=4+k(D+k+1)$. At the supplied $n\ge w$, use the board horizon $N=\lfloor n/D\rfloor>k$, projecting long plays to the pairs at times $D,2D,\ldots,ND$. For every long string $z$ permit the arguments below on its row. A grid path $P$ at $(i,j)$ in grid $g$ on the projected play is coded by a four-position header followed by $\{Dt:t\in P\}$. Write $e=(d+i)\bmod2$.

### Balanced version

Use header
$$
 1,\quad g+1,\quad d+4+i,\quad d+6+i+j+e.
$$
Let $b$ be the least odd integer at least $d+4$. Include the anchor $B=\{1\}\cup[b,n]$ for the default, and the tests $\{1,2,3,t\}$ for $5\le t\le n$. Every permitted argument has at least two marks and at least two omissions by $w$. The anchor's fourth position is odd. The tests themselves are too short to be selected.

Query $B$ before using each row. All possible selections have $m<h$ by their two omissions through $w$. Since $B_h$ ends at $h$, the identity forces $U\ge B_h$ and fixes $U$ to be the answer at every future good level. Every complement misses position 1, so no complement can now be selected. The default reply is exactly $U=B$. All other possible selections are grid codes.

### Fixed-level version

Use header
$$
 1,\quad g+5,\quad d+8+i,\quad d+10+i+j+e.
$$
In the plus version use the extra header $1,d+6,d+7,c$ with $c$ the least even number at least $d+8$. Write $s=d+5$ in the plain case and $s=d+6$ in the plus case. Include the anchor $B=\{1,s\}$ and the tests $\{1,6,7,t\}$ for $8\le t\le n$. All arguments satisfy the indicated restriction. All possible selections miss either position 1 or position 2, so again $m<h$.

Query the anchor before using each row. A selected raw set must be a path code. Its visible trace beats the anchor, since its second position is at most $s$ and it has more positions. A selected complement always loses to the anchor at position 1 and $s\le w\le m$. The answer therefore fixes either the entire raw selection or the fact that a complement was chosen, according as it differs from or equals $B$. In the latter case reply by the full default. The particular complement need not stay fixed. Every raw challenge beats **every** possible complement at position 1. This is enough for all quiet checks.

### Common verification

In both encodings the fourth header position has parity $j$ and is below each encoded mark by $i,j<t$. It is at most $d+9+2N\le DN$ even for an empty path. The headers order the entries correctly. Every applicable test at $t$ beats all possible selections by its first three positions. The analysis applies on rows with the anchor fixed. In the balanced case this qualification rules out complements.

Apply the support argument with two initial anchor requests obtaining a clique and sustained answers. Fix one of those rows $x_*$ for forcing increases. Restrict its clique's bit commitment to the projected play by fixing skipped opponent bits. Whenever a compatible original play is submitted use its canonical lift $x$, query its anchor, and use the reply described above. In case of a path code choose a permitted occurrence of that raw code on a row with longest agreement with $x$ in pairs. Truncate the path to times whose multiples by $D$ are at most this agreement. By causality this gives a fixed legal reply, still matching the visible code at every future good level. A challenge against this play queries its own raw path code on $x$.

At the start of a round let $H_0$ be the least good level of the partial assignment so far. It is at least $w$, and never decreases under extension. If the old board cut is $p_0$, maintain $Dp_0\le H_0$. After the new action query the test at $t=H_0$ on every strictly older live row. On its row the equality of maxima forces $m\ge t$, since the test beats every selection and its final mark $t$ is visible. A test on $x_*$ at the current least good level therefore increases that least level strictly by $m<h$. Make $D$ such increases. The resulting least level $H_1$ gives the new cut $q=\lfloor H_1/D\rfloor>p_0$. The budget $2+k(1+k+D)\le w$ suffices.

Older live path codes have at least $H_0-4>p_0$ actual marks through $q$. Full defaults have $q$ marks. For a quiet record created at end level $H_a$, the challenging code $T$ already beats the selection through $H_a$. For an earlier grid entry the first differing header position precedes the corresponding visible selected position. At equal entries the old first difference has been seen since its dilated time was at most the level before that action. Against a default this holds by the ordering of headers in the balanced case, and by position 1 in the fixed-level case. It persists at all later good levels, even if a negative selection changes. Consequently $T_{H_a}=f(x,T)=T_{H_1}$. For a strictly later window $H_a\le H_0$, so no mark lands in $(p_0,q]$. This verifies all inspections and proves both reversals.

The reductions concern finite statements and use only finite choices, searches and induction. They have no new formal verification. The delicate steps are the two forced anchor rows in the support argument and the last clock jump in the fixed-level upper direction.
