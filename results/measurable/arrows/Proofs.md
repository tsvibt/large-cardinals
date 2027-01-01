> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-prefixes, commit 533829f921a5, path jobs/2026-12-30-measurable-prefixes/Proofs.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Proofs for the prefix problem

Use the notation of [the question](README.md). These are finite paper arguments over PA. Write $S>T$ when the least position of their symmetric difference belongs to $S$. A partial assignment of the two maps is **good at $h$** if it passes the tests on its fixed entries. This property survives restriction at the same $h$. Thus adding information can only shrink the set of possible levels.

## The starting principle

Here is [the original $L_d$](../grid-and-path-windows/One-board-leftmost-paths.md#1-finite-question) in the conventions used below. For each $k\ge1$ some $N>k$ must work for every board at that horizon.

A play consists of $N$ pairs of bits. A writes the first and B the second in each pair. The board has $d$ ordered grids with entries $(i,j)$ in lexicographic order, $0\le i,j<N$. A owns even columns $j$, B odd. For each play each entry admits a nonempty tree of paths, meaning increasing lists in $[N]$ closed under initial segments. All marks must exceed $\max(i,j)$. Legality at the last mark $t$ depends only on the play through pair $t$. After the grids is a B default admitting the path $[N]$ and its initial segments.

Knowing the board, Keeper chooses a side and a strategy for its bits once. Starting with cut $p=k$, repeat $k$ times.

* Challenger submits a compatible play. Keeper gives a path on that play at an entry of the chosen side. This is a live record.
* Alternatively Challenger submits a path on the play of an existing live record at an earlier entry or at the same entry with larger membership string through $p$. This is a quiet record. Either side is allowed.

Keeper then advances to $p<q\le N$. For every strictly older record, a live path must have more than $p$ marks through $q$ and a quiet path must miss $(p,q]$. Keep all records. Keeper must survive. The plus version inserts an extra A entry before the default with no delay.

## Two elementary reductions

### Dimension

Assume $P(d,w,m)$ and $n\ge m$. Project each point of $A$ to its first $2m$ bits and first $m$ positions by $\pi$. The projected relation $A'$ still has a set missing at most $d$ positions at each string, by taking any lift of that string. Get $C'$ at size $m$. Extend each of its members by using arbitrary bits at positions of parity $p$ and zeros at all other new positions. The resulting $C$ has size $2^n$ and the right first differences.

Choose a section $s:A'\to A$ of $\pi$. Embed the smaller product in the larger by
$$
 f(x)=s(f'(\pi x)),\qquad b(v)=b'(\pi v).
$$
The preimage of a part fixing at most $w$ entries is empty or a part fixing at most $w$ entries. Fixed values at arguments with the same projection must agree, each fixed output of $f$ must lie in the section, and a fixed integer must be at most $m$. These are the only restrictions besides fixing the corresponding projected entries. Nonempty preimages partition the smaller product. Goodness of a small part at $h\le m$ transfers to the original part since the tested prefixes and integers agree. This proves monotonicity, and projection of any specific counterexample gives the inequality for $a_w$ in the question.

### Partitions and successive queries

On a finite product, ask for one coordinate at a time, retaining the answers. A respondent wants the resulting partial assignment to be good at some common level, against every adaptive choice of queries up to the stated budget. Repetitions can always reuse answers.

* If every partition of width at most $r$ has a good part, a respondent can succeed for $r$ queries. Otherwise finite backward induction gives a procedure forcing failure. Branching at every query over all possible answers gives a partition by its terminal partial assignments, each bad and of width at most $r$.
* If the respondent can succeed for $w^2$ queries, every partition of width $w$ has a good part. Choose any part compatible with the answers so far. Query **all** its unknown entries, including those after a discrepancy. If the part is realized, restrict to it. Otherwise each surviving part has gained a fixed entry. Indeed it disagrees with the chosen part on some common coordinate, which had to be unknown before that pass. After $w$ passes a surviving part must be realized. There is always a survivor, by completing the answers arbitrarily.

This is the ordinary product case of the [Conflicting Trees argument](../../rw/conflicting-trees/README.md). The partitions need not have any coordinate fixed in every part.

Also, $C$ as in the question consists precisely of the plays compatible with a bit strategy. A split can occur only at positions of parity $p$. There are $n$ such positions, so attaining $2^n$ strings forces both choices at every occupied prefix at those positions. Complete the strategy arbitrarily at unreachable prefixes. Thus $p=0$ corresponds to Keeper choosing A and $p=1$ to B.

## From $L_d$ to the prefix problem

Fix $w$ and set $r=w^2$. Use $L_d$ for a much larger round count $K$ specified below. Let $n$ be the horizon supplied. Given a relation $A$ as in $P(d,w,n)$, build the following board.

### Turning a point into paths

If the first three positions of $S$ are $g<a<c$ with $g\le d$, put its tail after those positions at grid $g$, entry
$$
 i=a-1,\qquad j=c-a.
$$
On play $x$ allow a nonempty initial segment of such a tail ending at $t$ if some $(y,S)\in A$ realizes it with $y\sim_t x$. Include empty paths everywhere. This is a legal board, since tail times exceed the indices and agreement through a mark suffices. The three initial positions order the entries exactly, and $j$ has the required parity. With equal initial positions the comparison is the tail comparison.

Use the winning side and strategy to get $C$. Against the winning Keeper simulate some actions. When a particular play $x\in C$ is needed, submit it once, store the live path $P_x$ and take a filler round (any compatible play). With an inspection still available an empty path is impossible.

For a grid reply fix $u_x=(y_x,S_x)\in A$ witnessing its whole path at the last mark. If the simulation eventually ends at cut $H$ with another round available, $P_x$ must have a mark after $H$, since the next inspection needs more than $H$ marks. Thus $y_x\sim_H x$ and $S_{x,H}=S_x\cap[H]$ consists of the three initial positions and precisely the marks of $P_x$ through $H$. The filler inspection already reached the three initial positions.

For a default reply use $u_x=(x,[d+1,n])$, with intervals inclusive. This point must exist. A set accompanying $x$ that misses at most $d$ positions either is exactly $[d+1,n]$ or has minimum at most $d$. In the latter case its tail gives a grid attack on the default missing at most $d+3$ positions. After the attack another $d+4$ disjoint quiet windows are impossible. We have kept at least this much reserve. The default representative has odd gap. Even if Keeper used a shortened default, the stored path has a mark beyond $H$ and hence contains all positions through $H$.

Answer a query for $f(x)$ by $u_x$. We will also store plays privately to answer queries for $b$.

### Deciding late comparisons

To decide whether a time $t$ will be visible at the eventual cutoff, start with $2s$ usable rounds. If **some** continuation of at most $s$ rounds reaches $t$, simulate it now. Otherwise restrict the remaining simulation to $s$ rounds, throughout which the cut stays below $t$. Either way we keep $s$ usable rounds. This works within any previously imposed reserve. Extra records only add constraints already met by the strategy.

For a query $b(v)$ at $v=(z,T)$ choose $y\in C$ with longest agreement with $z$ in pairs. Store play $y$ as above. Write $\ell$ for that length of agreement. If the ultimate $H$ exceeds $\ell$ no member of $C$ uses this value in the second test. We need only arrange the following for continuations with $H\le\ell$.

1. Decide visibility of the first three marks of $T$, or all of them if fewer. If fewer than three will be visible, the visible last mark is now fixed. Return it, or 1 if none since the empty trace cannot beat a selection.
2. When three marks are visible but the third exceeds $\ell$, there is no relevant continuation. Use 1. If the minimum exceeds $d$, the trace cannot beat a stored selection. A grid selection starts earlier and the default contains all positions from $d+1$. Use 1.
3. Otherwise the tail through $\ell$ is a legal path $Q$ on $y$. At different entries compare by entry. At the same entry decide visibility of the first difference between $Q$ and $P_y$ through $\ell$, if any. If $Q$ will not be earlier, use 1. If it will be earlier, it already precedes the live record at the current cut. Submit it as a quiet record. At the new cut $q$ return $\max(T\cap[q])$.

In the last case the three initial positions have been seen, and whenever $q\le H\le\ell$ the quiet rule prevents every further mark of $T$ through $H$. This fixes its exact last mark. In all cases the answer is at most the cut at which it was sent. So far we have checked the comparison only against $u_y$.

### Why one value works for an entire prefix class

After the queries, take the at most $r$ stored plays, including those used solely for $b$. Process each pair $x,y$ with $\ell$ common pairs of bits. We arrange that
$$
 H\le\ell\quad\Longrightarrow\quad S_{x,H}=S_{y,H}.
$$
Two defaults already agree. For unequal entries take the earlier live path and cut it off at $\ell$. It is legal on the other play by the prefix rule. Attack the later entry with it. For equal grid entries decide visibility of the first difference of the two live paths through $\ell$, if any. If permanently invisible there is nothing to do. Otherwise truncate the earlier path at $\ell$ and use it against the later one. That comparison is already visible.

Whenever such an attack was made, $H\le\ell$ will be impossible. In the next inspection window the original live path must make progress and its truncation must stay quiet. If $H\le\ell$ the two coincide throughout that window. This proves the displayed implication, provided we leave an inspection after the attacks.

Take $d+2$ final filler rounds. Let $H$ be the resulting cut, still leaving a spare round. By the final inspection each live grid path has more marks through $H$ than every previously sent integer. The default selection has $H-d$ visible marks, again more than every such integer since each filler advanced the cut. Every selected trace has at least four marks. Whenever $z\sim_H x$ in a fixed test, the chosen nearest play $y$ satisfies $y\sim_H z$ as well. Equality of the selected traces transfers the test already proved at $y$ to $x$.

For explicit bookkeeping let $J=10(r+1)^2+2d+20$. There are at most $r$ submissions of stored plays with one filler each, $4r$ visibility decisions and $r$ attacks for the integer queries, at most $\binom r2$ decisions and as many attacks for the final comparisons, and $d+2$ final fillers. Count each decision as a single operation. There are fewer than $J$ operations. Starting with $K=2^J(2d+20)$ rounds suffices, halving the usable reserve at worst on each operation. This covers all spare-round and default tests. The partition lemma proves $P(d,w,n)$.

## From the prefix problem to $L_d$

Fix the number $k$ of rounds in $L_d$. Take
$$
 D=d+6,\qquad w=1+(2D+1+k)k .
$$
By monotonicity we can use $P(d,w,n)$ with $N=\lfloor n/D\rfloor>k$. Given any board at horizon $N$, project a long play $z\in X$ to the pairs at times $D,2D,\ldots,ND$.

### The finite relation

For every $z$ include in its fiber the following sets.

* For every grid path $P$ on the projected play at $(g,i,j)$ include
$$
 \{g,\ d+2+i,\ d+4+i+j\}\ \cup\ \{Dt:t\in P\}.
$$
* Include $[d+1,n]$ for the B default. This gives the fiber size condition.
* Include $\{1,2,t\}$ for every $4\le t\le n$.

All positions lie in $[n]$. The third position in a grid code is strictly below $Dt$ at any mark since $i,j<t$. It is at most $d+2+2N\le DN$ even for an empty path. The gap is $2+j$. The first three positions order all grid entries correctly. A three-element set can never be selected, and $\{1,2,t\}$ precedes all possible selected traces as soon as $t$ is visible. Here $d\ge1$, and the second grid position is at least 3.

Obtain $C,p$ and use the partition lemma to answer up to $w$ successive queries. Restrict the bit strategy represented by $C$ to the projected play by fixing all skipped **opponent** bits to zero and simulating the skipped strategy bits. This induces a single strategy of the same side on the original board. Each play consistent with it has a canonical lift $x\in C$.

### The least available cutoff

For the queried entries let $H$ be the least level at which they are good. Such a level exists after every set of answers, and $H$ never decreases. Query one arbitrary $f(x_*)$ first, so $H\ge4$.

If $f(x)$ is known and $4\le t\le H$, ask for
$$
 b(x,\{1,2,t\}).
$$
At any subsequent good level $h$ this value must be $t$ and the selected trace at $x$ must have **more than $t$** marks. In particular taking $t=H$ forces the new least level strictly above $H$. Such a query cannot have already been asked at the current least level, since a trace through $H$ has at most $H$ marks. The existence of the answering procedure itself guarantees room for these steps.

Use $Dk$ such increases at $x_*$ to reach $H\ge Dk$. Start the board at $p=k$. At the beginning of each round let $H_0$ be the current least level, with $Dp\le H_0$.

* On a new play query $f(x)=(y,S)$ at its lift, reusing the answer if already known. For a default code reply by the whole default. Otherwise use the entry given by the first three positions. Truncate the encoded path to marks $t$ with $Dt$ at most the number of common pairs of $x,y$. The path is legal on the projected play by causality. This is a fixed reply. Whenever $h$ is a later good level, the two strings still agree through $h$, and the reply contains exactly the tail marks of the code through $h$, divided by $D$, up to time $\lfloor h/D\rfloor$.
* On a challenge $Q$ against a live record, query $b(x,T)$ for its grid code on the very same lifted play. No default path can challenge, since our default replies are full and the default is last. In the plus version use the extra code below for a challenge at that entry.

For each strictly older live record use the preceding three-element query at its lift with $t=H_0$. Now make $D$ more increases of the current least level at $x_*$. Denote the resulting least level by $H_1$. Set $q=\lfloor H_1/D\rfloor$. We have $H_1\ge H_0+D$, so $q>p$ even if the only live replies are defaults. This uses at most $1+Dk+k(1+k+D)=w$ entries in all.

### Checking the windows

For a strictly older live grid reply the trace has more than $H_0$ marks, including three initial positions. The original path therefore has more than $H_0-3\ge p$ marks through $q$. A full default has $q$ marks.

For a quiet record let its challenge have been made at old cut $p_a$, with end-of-round least level $H_a$. We need silence in a strictly later window $(p,q]$, where $p=\lfloor H_0/D\rfloor$ and $H_a\le H_0$.

The challenging code beats the selected code already through $H_a$, even when the challenge has no visible tail mark yet. For an earlier grid entry, the first differing position of the challenging triple is smaller than the corresponding position of the selected triple, all of which is visible. Against a default the challenging first position precedes $d+1$. For the same entry the original first difference at time at most $p_a$ is visible since $Dp_a\le H_a$ and the selected code agrees with the fixed reply through the projected time. A first difference persists under extension in all three cases. So at $H_a$ we have
$$
 b(x,T)=\max T_{H_a}<|S_{H_a}|\le H_a.
$$
At $H_1$ the same fixed integer equals $\max T_{H_1}$. In particular no challenge mark can occur at $Dt$ with $H_0<Dt\le H_1$. This is exactly the required silence for $p<t\le q$. There is no inspection of a new record in its own round.

The stored path can agree with the selected trace even if the two complete long plays differ after the last tested prefix. Truncation at their common prefix makes a single reply work at all later levels. This finishes the reversal.

## The plus version

For $L_d^+$ use $d+1$ instead of $d$ missing positions. In addition, for every $(z,T)\in A$ with $\min T=d+1$ and at least three positions require the gap between the second and third to be **even**. All other clauses are unchanged. The restriction survives projection because any first three remaining positions were the original first three.

In the forward integer procedure now treat only minima above $d+1$ as too late for an attack. Put all points with the specified minimum and even gap at the one extra A entry, using the tail **after just the first position**. Use the same prefix projection rule for initial segments, including a one-mark prefix where the gap is not yet known. At an eventual live inspection the representative has a visible even gap. Within this entry order is exactly the order of the tails. A point with fewer than three positions is handled by the first steps of the integer procedure. The default representative becomes $[d+2,n]$. A set missing at most $d+1$ positions either gives that set or yields a path missing at most $d+4$ positions at a grid or the extra entry, assuming $n$ as large as in the simulation. Allow $d+3$ final fillers. The same reserve bound suffices. The pairwise comparison argument cuts at common prefixes just as before.

In reverse add the codes
$$
 \{d+1,d+2,d+4\}\cup\{Dt:t\in P\}
$$
for the extra entry, and move the default to $[d+2,n]$. The extra codes have even gap. Their three initial positions come before any tail mark and all extra paths use the same triple. The clock sets still have minimum 1 and are unrestricted since $d\ge1$. The remaining proof is unchanged.

## What can be weakened

Both implications work if the exact test $\max T_h=b(z,T)<|S_h|$ is replaced throughout by
$$
 \max T_h\le b(z,T)<|S_h|.
$$
For the clock the lower inequality forces more than $t$ marks. For a quiet record the upper inequality at $H_a$ bounds the fixed value, and the lower one at $H_1$ bounds all subsequent marks. Conversely the forward construction already gives equality. This is equivalence of the quantified statements, without any claim that the same part can always be repaired.

One can also add the rule that any two fixed selections with $x\sim_h x'$ have identical traces $S_h=S'_h$. The pairwise comparison proof gives it for free. We can require this, exact last marks and $|S_h|$ greater than the maximum of all fixed integers simultaneously. The filler rounds supply the last condition. Each variation has the same dimension projection.

All bounds, searches for continuations of bounded length, canonical choices and finite game inductions in these reductions can be carried out with primitive recursive codes in PA. No compactness or external infinite strategy extraction is used.
