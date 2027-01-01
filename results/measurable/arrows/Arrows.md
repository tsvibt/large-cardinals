> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-prefixes, commit 533829f921a5, path jobs/2026-12-30-measurable-prefixes/Arrows.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. For each fixed level d ≥ 1, the equivalence over PA of the version with a fixed level and L_d (section “Equivalence”) is checked by a second reader (Claude, claude-opus-5-6, two reports). It uses passages of Stopping.md, Maxima.md and Proofs.md, which are drafts and were read as parts of this argument. The full question and the other remarks stay draft. Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-arrows-measurable-bounds-summary.md](../../../reviews/2026-12-31-claude-arrows-measurable-bounds-summary.md), for that claim only.

# A family of arrows

30 December 2026 · Paper equivalences over PA · [Two Equal Maxima checkpoint](Maxima.md) · [Full-cube proof](Stopping.md)

The input is a single family of finite diagrams. There is no prescribed relation of allowed points, special set of rows or auxiliary map of integers. One incidence condition remains. At the scale we find, every arrow must land where some arrow in the family starts.

## The question

For every $k\ge4$, does some $n>k$ work?

Use rows $x\in\{0,1\}^{2n}$ and columns
$$
 Y=\{T\subseteq[n]:T\cap[k]\ne\varnothing\}.
$$
Number positions from 1. Write $T_j=T\cap[j]$ and compare sets by lexicographic order of their membership strings, with $1>0$.

A diagram consists of $k$ horizontal arrows $(x,T)\to(x,S)$ with distinct starts. Loops are allowed. Two diagrams **conflict** if they send a common start to different ends.

Take any family of diagrams such that **every $2^n$ rows contain $|Y|^k$ pairwise conflicting members**, each entirely in those rows.

Must some member admit $k\le a<h\le n$ with these properties?

1. Keep only the first $2h$ row bits and $h$ column bits. Every end of this member is now a start somewhere in the family.
2. Each arrow is of one of two kinds.
   * $S=T_h\subseteq[a]$.
   * $S_h\ge T_h$ and $|S_h|>a$.
3. Arrows of the second kind in the same row have the same end. In different rows, the third smallest elements of their destination sets both have the parity of the first bit where the rows differ.

The equality $S=T_h$ uses the **full** destination. The first condition compares projected points from the whole family. The first kind records the entire visible part of the input, which has no mark in $(a,h]$. The second kind merges inputs in a row at a common destination with more than $a$ visible marks. Such a destination must have gained a mark in $(a,h]$.

## What changed

In [Two Equal Maxima](Maxima.md) we started with an arbitrary relation $A$, had to find a homogeneous set of rows $C$, and then faced a family of partial maps chosen on those rows. The new question starts with one family and asks for one of its members and two numbers. The hypothesis on **every** block of rows replaces the separate choice of $C$. It requires the largest possible number of mutually conflicting diagrams in the block. The row-dependent count $m$, the maximum operation and the existential choice of an output set per row have disappeared.

The role of $A$ in the proof is now played by the starts used by the family. This removes a whole input and a quantifier alternation inside the finite problem. It does not make the incidence information irrelevant. Dropping clause 1 gives an elementary proof, below. Both uniform presentations remain $\Pi^0_2$.

## Equivalence

The displayed problem is equivalent, by the following finite arguments over PA, to $\forall d\ge1\, L_d$, hence to the checkpoint. Here $L_d$ denotes the [one-board First Surviving Path principle](Proofs.md#the-starting-principle).

For an exact fixed level $d$ use width $w\ge4$ instead of $k$ in the diagram size, conflict exponent and lower bound on $a$. Require $n\ge d+w+1$. Take
$$
 Y_d=\{T\subseteq[n]: T\ge [d+1,n]\}.
$$
Thus the columns are the sets meeting $[d]$ and one least column $B=[d+1,n]$, with intervals inclusive. The assertion for all widths is equivalent to $L_d$. The extra column can be omitted in the diagonal problem.

### Forward

Use the [forward proof on the full cube](Stopping.md#forward) with $d=k=w$ for the diagonal problem. Here are the details explaining the change of alphabet and projection.

Let $E$ be all starts occurring in the family. The proof makes its board from $E$ together with $(x,B)$ at every row. The latter is a temporary addition. Use the winning strategy to obtain $2^n$ rows. The hypothesis gives $q^w$ pairwise conflicting diagrams there, with $q$ the number of allowed columns. They partition the total assignments of allowed columns to starts. Each fixes a fraction $q^{-w}$, and two completion sets are disjoint exactly when the diagrams conflict. The bound is sharp since one can vary the answers at $w$ fixed starts in all ways.

In at most $w^2$ queries to actual starts of these diagrams one member is realized. In each pass query every unknown entry of a still possible member. If it fails, every survivor gains a known entry because it conflicts with that member somewhere previously unknown. See [the counting argument](Maxima.md#the-extremal-family).

On every queried row the board proof stores one selection $U$. When the input beats it at the ultimate level $h$, the answer is the entire stopped trace $T_h$, fixed by the cut $a$ just after the queries. Otherwise the answer is $U$, with $U_h\ge T_h$ and more than $a$ marks through $h$ after the final inspections. All returned values are allowed columns.

* In the diagonal question every argument meets $[k]$, and so does any stopped trace since $a\ge k$. The temporary default $B$ can never be returned. Every query beats it through $h$.
* In the fixed version the only argument that can receive the temporary default as a value is $B$ itself. Its own start then witnesses clause 1. We take the horizon sufficiently large, as allowed by [persistence](Maxima.md#changing-the-default-side).

Every other selection comes from an actual start in $E$ with agreement of its row through $2h$. Stopped answers project to their own starts. The bit commitment gives exactly the parity rule in clause 3. This proves the result even if clause 1 retains the entire column for the second kind.

### Reverse

To solve $r$ rounds of $L_d$ take
$$
 D=d+8,\quad v=1+r(D+1),\qquad w\ge\max(2v+2,d+4).
$$
Take the supplied dimension at width $w$ (so $k=w$ in the diagonal). Put $N=\lfloor n/D\rfloor>r$. Use as possible starts the [board codes](Maxima.md#encoding-a-board) at projected times $D,2D,\ldots,ND$. Namely, at each long row use $B=[d+1,n]$, the sets $\{1,2,t\}$ for $4\le t\le n$, and
$$
 \{g,d+2+i,d+4+i+j+((d+i)\bmod 2)\}\cup\{Dt:t\in Q\}
$$
for every path $Q$ at grid $g$, entry $(i,j)$ on the projected play. Call this set of points $E_0$. Every one is an allowed start. For the diagonal, even $B$ meets $[w]$ because $w>d$. All possible **answers** use the entire allowed column alphabet.

Call a block of $2^n$ rows homogeneous if its first differences all have one parity $p$. For such a block, call a partial assignment good if clauses 1–3 hold with $a\ge w$, using $E_0$ as the reference set of starts and requiring third parity $p$ for all arrows of the second kind. This test survives restriction at the same levels.

Here is why the hypothesis involving arbitrary blocks recovers the homogeneous block needed for the old commitment. Suppose every homogeneous block had a procedure forcing failure within $v$ queries to its allowed starts in $E_0$. Branch on all $q$ answers. Refine each terminal assignment by including the start at $B$ for every used row and for two distinct designated rows of the block. Pad to $w$ starts by adding $B$ on fresh rows. At every refinement allow all answers. There is room since $2v+2\le w$ and $2^n\ge w$. The parts still partition the total assignments and give $q^w$ mutually conflicting diagrams.

For each remaining block choose three rows exhibiting both first-difference parities. Such a triple exists by comparing one row with the others. If these comparisons are all the same, take a pair with the opposite parity to complete the triple. Include all $q^w$ assignments at $w$ distinct $B$ starts in the block, including that triple.

**Take the union of these families.** Its starts lie in $E_0$. In a successful diagram every arrow from $B$ has to be of the second kind, since $B_h$ contains $h>a$. Therefore the mixed triple is impossible, and on a homogeneous block two advancing rows force the correct parity. Every output of the second kind has a projected witness in $E_0$ by clause 1. Restricting to the initial terminal assignment contradicts failure. This proves by finite backward induction that some homogeneous block admits answers to $v$ successive queries, maintaining a good pair of levels.

The rest is [the recovery of the windows](Stopping.md#recovering-the-windows). To recall the key steps, $2^n$ rows with all first differences of parity $p$ force both choices at every position of parity $p$ and a single choice elsewhere. This is the desired bit commitment. A query at $B$ fixes the advancing destination on that row. Choose a code in $E_0$ with longest simultaneous prefix agreement on row and destination. The three-element codes are excluded by the visible count. The selected code truncated to the agreement length gives a fixed legal path or the default.

Let $H$ be the least good $h$ allowing any $a$. It never decreases. Keep a fixed row with a $B$ answer. The query $\{1,2,H\}$ there beats its destination, which misses position 1 or 2 by the coding. So that query must stop. It forces $a\ge H$ and hence increases the least $h$. In each round make the requested query and then $D$ such increases on the fixed row. One common $a$ now gives the required live count on **all** older rows. A challenge that precedes the stored reply must stop, so its entire visible trace remains fixed in every subsequent interval. The projected cut is $\lfloor H/D\rfloor$. This costs $1+r(D+1)$ queries. The proof applies in either alphabet without changing the queries.

### Why the incidence test matters

Remove clause 1. For any $n>k$ choose the $2^n$ rows varying only at odd positions. On those rows the hypothesis provides a partition of total assignments. Use the constant assignment sending everything to $[n]$. The member containing it works with $a=k$ and $h=n$. Every arrow is of the second kind, and the third position is odd. So one can remove $A$ as a separate input, but simply forgetting which starts occur makes the remaining assertion elementary.

### Other approaches and checks

* [Stopping and advancing](Stopping.md) uses the full column cube, with the occurrence test only on outputs meeting the initial segment. It supplies the detailed game proof referenced here.
* [A designated column](Rooted.md) retains the equality of maxima. Its value on that column supplies the selection automatically. A counterexample there explains why a cover without disjointness is insufficient.
* [Complements](Complement.md) obtains coverage from a set and its complement instead. It includes fixed-order and plus versions.
* [One cube](OneCube.md) gives a separate formulation with partial functions of a single binary string. Its proof uses the two halves of the strings differently.

These are finite paper arguments, with primitive recursive searches and inductions intended in PA. They have not been checked in Lean. They use the earlier finite definitions and do not independently verify the large-cardinal reflection bounds. [Local tests](Checks.md) check individual steps. The most useful proof details to audit are that each projected witness works for a path fixed once, and that adding diagrams in the union argument cannot create new starts outside the reference set.

