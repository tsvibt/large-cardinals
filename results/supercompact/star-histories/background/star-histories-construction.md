> **Provenance.** Imported 2026-12-31. Source: branch cardinals/star-histories, commit 5d222c142e0f, path jobs/2026-12-26-star-histories/background/star-histories-construction.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped, one working word changed. Not peer reviewed.

# Constructing star histories

> **Earlier draft.** The new argument answers the free-set question of §5 for all finite label systems. See the [current proof](../free-patterns-general.md) and [summary](../README.md).

Research draft · 26 December 2026 · [Project criteria](../../../../method/criteria.md)

**The uniform construction works for every two-letter rule.** It also works for two classes of unbounded word length. I do not have a ZFC proof for arbitrary rules. The main advance is a pair of reductions that work at every length. They let us fill many overlapping sets of vacancies simultaneously, regardless of whether the sets are nested.

Write $W_2(n)$ for the maximum over two-letter rules of the minimum number of words needed for $n$ marks, and $A_2(n)$ for the analogous alphabet size. The construction and a matching example give

$$
W_2(n)=2\binom n3+O(n^2),\qquad A_2(n)=2\binom{n-1}2+O(n).
$$

In a remaining case I obtain an equivalence with a problem about free sets. It isolates an important difference from Friedman's finite incompleteness statements. Only tuples on the original marks have to be reduced. No similar demand is made on tuples formed using the answers.

## 1. The problem

Fix $k,n\ge1$ and a set $R$ of joint order types of pairs of length-$k$ words, with repetitions allowed. Choose a finite ordered alphabet, a board of words on it and $n$ marked letters $E$ with every word in $E^k$ on the board.

A word's date is its largest letter. Visit words by date, putting the constant first at each date and the rest in lexicographic order. Each word joins the first acceptable center of strictly earlier date that has received nobody of this date. Acceptability is given by $R$. If the word cannot join it becomes a center. A leaf never hosts.

For nonempty $S\subseteq E$, start with $S^k$ and add each word's center, counting a center as its own. For each center now present add its leaf, if any, at every date now present. This finishes $H(S)$. Require histories of equally large subsets to agree under increasing renaming of their used letters, preserving marks, words and matches. Below the first difference $\min(S\triangle T)$ the letters must be identical and fixed individually. Call this last condition pinning.

For example, with one-letter words accepting all earlier words, put a single extra letter below all marks. It becomes the common center. The question called Star asks whether such boards exist for every $k,n,R$.

Three facts used throughout are worth making explicit.

* **Trimming.** Restricting to $H(E)$ preserves the play there and all smaller histories. Each retained leaf keeps its center. Every earlier retained center at which a vacancy had already been filled when a retained applicant acted keeps the responsible leaf. Induct on the order of play.
* **Reading a date from the other side.** With the earlier centers fixed we can visit them in order, giving each the first remaining acceptable applicant of the current date. This gives the same pairs. The first center with a willing applicant must get its earliest one. Delete the pair and repeat. Equivalently, to check proposed matches it suffices to check that every applicant's preferable eligible places have earlier winners.
* **Spare marks.** If necessary start with $2n+1$ marks and retain every second mark, then trim. No $H(S)$ on the retained marks uses a retained mark outside $S$. Otherwise compare the histories on $S$ plus that mark and on $S$ plus its spare neighbor. The comparison must preserve $H(S)$ setwise, hence fixes every letter used in it. It also moves the extra mark, a contradiction. In the binary construction below the board has this property directly, without thinning.

## 2. Two general reductions

A **row** $x$ is a word with all occurrences of its maximum replaced by a blank. Write $x[h]$ for filling those blanks with $h$. Write $p(x)$ for the largest remaining letter, or $-\infty$ if none remain. A row type records the positions of the blanks and the order type of the remaining letters. Priorities among rows at a common later date are independent of that date.

Consider an edge
$$
x[h]\longrightarrow y=u[q],\qquad p=p(x),\quad t=p(u),\quad q<h.
$$

The following reductions are sufficient in the direction needed for construction. From a solution of the final rule, lift through the second step and then the first. Both transformed rules are computable from the original order types.

### 2.1 Filling earlier vacancies when $p>q$

For each target $y$ with any acceptable applicant having $p>q$, form a prospective extra applicant $g_y[h]$. It will apply at all later dates $h$ where we need it. Here and below a new letter placed just above an old letter goes before the next old letter.

For each acceptable joint type with $p>q$, keep required equalities to letters of $y$. In each gap between its letters place the distinct required free values as low as possible, in increasing order. Use the same initial list of $k$ fresh points just above the lower endpoint for every such use, and a common list before all old letters for the bottom gap. For the gap above $q$ use instead a private list of $k$ points immediately above $q$ for each $y$ of that date. Order these lists by the center order at $q$, **before** the common list above $q$. Take the earliest applicant among these realizations. The high gap is nonempty in every candidate, so different targets have different guards.

Define $R_1$ by retaining only pairs with $p\le q$ whose applicant precedes $g_y[h]$ if this guard exists. This comparison uses just the joint order type. The inserted points are symbolic when defining the rule. The actual points are inserted only after a board for $R_1$ is in hand.

**The key comparison.** Every ordinary acceptable applicant discarded at $y$ comes after $g_y[h]$. This follows by minimizing the free entries in each gap for applicants with $p>q$, and by definition otherwise. Moreover, if $g_y[h]$ also accepts an earlier center $z$, then
$$
                   g_z[h]<g_y[h]
$$
in applicant priority. Indeed $g_y$ has a value above the date of $z$. Realize its joint type with $z$ by the same coordinate minimization. In a low gap of $z$ the common initial points are no later than the corresponding entries of $g_y$. Private points used by $g_y$ are above the date of $y$. In the high gap of $z$, if its date is smaller, its private list precedes even the common points immediately above that date. If the dates agree, the private list for $z$ precedes that for $y$. The comparison is strict somewhere in the high gap. Minimizing over all types at $z$ can only improve it.

Now take a trimmed solution of $R_1$. At each old date $h$ insert $g_y[h]$ for every earlier guarded center $y$ with its vacancy still empty at $h$. Keep all old outcomes and assign each inserted applicant to its own target. At every guarded vacancy the proposed winner is the guard or an earlier ordinary winner. Hence no discarded ordinary option can upset play. A guard preferring an earlier center finds it already occupied by the comparison just proved. All new words are leaves, so induction verifies these assignments at all dates. This works for arbitrary intersections of the sets of acceptable centers.

No new date or center is activated. A subhistory just adds the corresponding guards at its previously empty guarded vacancies. Common low points are indexed by their lower endpoint and rank. A private point above $q$ lying below a cut belongs to a center entirely below that cut. This proves pinning and agreement.

### 2.2 Providing extra centers when $p<t$

Work with $R_1$. Flag a row type if it has any acceptable pattern with
$$
                       p<t<q<h.
$$
Fix one such pattern per flagged type. Define $R_2$ from $R_1$ as follows.

* Delete all edges **to** targets whose own row type is flagged.
* For a flagged applicant keep only edges to date $q=p$.

Every remaining edge satisfies
$$
                          t\le p\le q<h.                 \tag{1}
$$

Take a trimmed solution of $R_2$ with the spare-mark property of §1. Any unmatched flagged word in it must be a marked seed. It cannot host and so has no other way to enter the history. For a fixed flagged row $x$ made of marks and admitting a marked date, whether $x[h]$ is unmatched is independent of the marked $h>p$. Compare the histories on its lower marks plus either date.

For each such unmatched row $x$ add one center $y_x$ realizing its fixed pattern. Insert its date $q_x$ in the gap immediately after $p$, or at the bottom for $p=-\infty$. Within the gap give rows private successive blocks in applicant priority order. All letters of $y_x$ above $p$ go in this block, ending at $q_x$. There is at least one letter strictly between $p$ and $q_x$ in the block. For lower free entries use common ordered points just after the relevant lower endpoint, or at the bottom, placing the common lists before private blocks. No old dates lie inside these blocks.

Each new center is alone at its date. Its own largest non-date entry is above every earlier center's date. The first reduction therefore makes it a center in the $R_1$ play. At old dates give each formerly unmatched flagged seed $x[h]$ its own $y_x$. Keep the other matches.

Here are the checks against unplanned options.

* The old flagged centers have all become leaves. An ordinary applicant that likes a new target has $p'\le q_x$ by the first reduction, hence $p'\le p$ since $p'$ is old. The private letter above $p$ shows this applicant too is flagged.
* A flagged applicant already matched by $R_2$ uses date $p'$ and cannot prefer a later place. For a formerly unmatched one, old eligible centers of date $p'$ were already occupied at its turn. Later old dates come after its new place.
* Among new places for a formerly unmatched $x$, gaps below $p$ are ineligible. Within its own gap all earlier private centers are taken by earlier applicants. Those applicants occur at the current marked date because their lower entries are marked and have the same maximum $p$.

These checks also cover old inverse leaves at unmarked dates. Such leaves were already matched. All new choices are therefore greedy.

For each $S$, the new history is the old one with the extra centers of its formerly unmatched flagged seeds and the changed edges. The newly activated dates have no leaves. A new center's leaves at old active dates use the same row at a later marked date, which belongs to $S$ by the spare-mark property. At a cut, all lower common points are fixed whenever used below the cut. A private block below the cut has all the defining row's lower marks below it. This proves the lift.

**Consequence.** The general ZFC question is equivalent to its restriction to rules satisfying (1), since those rules are themselves instances. The reductions are elementary finite constructions. They do not impose any additional rule on the original witness.

## 3. A finite construction with arbitrary competition among row types

First take two-letter words. The rows are the double and the two mixed types
$$
                 A(p)[h]=(p,h),\qquad B(p)[h]=(h,p).
$$
After §2 a target of date $q$ can serve a mixed row only when the row index $p$ lies between the target's lower letter and $q$, inclusive. A double can only apply to a double.

Here is the slightly more general version proved by the same construction. In one component fix a list of base letters $b_1<\cdots<b_d$, possibly empty. A row has these as its distinct lower entries, with optionally **one** further distinct lower entry $p>b_d$. For the empty base interpret the lower bound as $-\infty$. There may be any finite number of types in either group. Call them fixed types and variable types, respectively. Restrict this discussion to dates above the base. Require (1), with the same base shared by both sides of each edge. There is no other restriction on the order patterns or on the overlap of lists. In particular two types can share some targets and each have private alternatives.

### 3.1 The construction

Use a succession of principal letters and put private dates in between them as needed. Only principal letters serve as indices $p$ of variable rows. At a principal letter $h$ include the words at $h$ for every fixed row and for every variable row born at an earlier principal letter. The actual marks will be late principal letters. We determine the choices of these words for all later principal dates together, by scanning the available centers in date order.

Maintain two lists. A row that has won has a permanent assignment for its appearances at later principal dates. A survivor will be a center at all of them. No survivor can take another survivor as a target at any date beyond their indices. This last assertion concerns a later copy of the target, so the upper inequality $p\le q$ is then strict.

**Initialization.** Begin with the fixed rows. While one of them can host a remaining applicant, put a copy of such a host at a new private date. Give it the earliest eligible remaining row for its later vacancy, deleting that row from the remaining list. It is permissible to delete the host row itself. At the private date include the host and copies of all previously assigned rows as leaves at their assigned places. Stop when the remaining fixed rows are survivors. For two-letter words this just puts one extra double at the beginning if doubles accept doubles.

**At a principal letter $p$.** The targets born at date $p$ are precisely the copies of previous survivors. Introduce one row of each variable type with index $p$ to compete at future principal dates.

1. Scan the targets of date $p$ in order. Each gets the earliest acceptable as yet unassigned new row if there is one. This is the equality case in (1).
2. Look at the old survivors and the still unassigned new rows as potential hosts at dates strictly after $p$. If any of them can host a remaining new row, choose the first such host in word order at a common later date. Put it at a new private date before the next principal letter. At this date include just this host and copies of every already assigned row as leaves in their assigned places, **before** assigning the next winner. Give the new place the earliest willing remaining new row for later principal dates. Remove that winner from the remaining pool. Repeat.
3. Keep all remaining new rows as permanent survivors.

In step 2 a private host may itself obtain a place later. Only the copy at its own private date is required to be a center. The previously assigned leaves at that date are exactly what protect it from taking an earlier place.

**Why it works.** At a future principal date, scan targets rather than applicants. No row born later than the current principal letter $p$ can compete anywhere in this stage, by $p(x)\le q$. An older survivor cannot take a later copy of an old survivor by induction. Nor can it take a new row's private copy since then $t=p$ exceeds its own index. This leaves exactly the competitors in steps 1 and 2. When the stage ends, no remaining new row can take a later copy of any survivor, by the stopping rule. The invariant follows.

At a private date the proposed host has no earlier assignment. In the scan so far, every earlier place it would take has already gone to an earlier applicant. Keeping all the earlier winners and the proposed host preserves those choices by the same scan. This verifies the actual play by induction on dates. In particular the argument checks eligibility at birth as well as competition for later vacancies.

### 3.2 Why a finite initial segment suffices

Let $m$ be the number of variable types. Keep the first $m$ permanent survivors of each variable type, or all of them if fewer, as the information used to make future decisions. The other survivors still occur on the board.

For step 1, new rows see every old survivor of a given type in exactly the same way, since its index is strictly below $p$. Within that type earlier indices come first. At most $m$ rows are assigned. Hence no target beyond the first $m$ of its type can make a new assignment. For step 2 the first old survivor of a type suffices. The order of the retained representatives matters across types, and is retained.

At any stage either one of these lists grows or the future choices have stabilized. Indeed new representatives come after all previously retained indices, and if none is added, the next stage has exactly the same comparisons with the same representatives. There are at most $m^2$ growth stages. Use the next $n$ principal letters beginning with the first unchanged stage as marks. The case $m=0$ needs only initialization.

In the repeating part, each assigned row at index $p$ uses either a target at $p$ from a fixed earlier representative, or a private target in the block of $p$ made from a fixed representative or a row of index $p$. A fixed row may also supply the target. If a new variable row would later have to supply a target of its own type, the first $m$ old survivors of that type are already available. Otherwise adding that row would have grown the list. Thus no future principal-date match calls on a surviving variable row from an earlier repeating stage. Thus the owner of a place used in a block is specified by the initial segment and that one block.

To check histories, keep the initial segment and any selection of the repeating blocks, omitting words whose variable index or date was discarded. Prior assignments of retained words remain. An inverse lookup at a retained center and a retained date, when present, uses the winner from that center's own block or the initial segment. It too is retained, even when the date is private. This gives closure for all the required lookups. Between two selections the blockwise increasing map preserves these data and fixes the whole common initial part. Restrict it to the histories of the selected marks. This proves agreement, pinning and the spare-mark property.

For $k=2$ there are just two variable types. The initial segment has at most four growth stages. Lift by §§2.2 and 2.1. All these operations, including stabilization of the finite lists, work in PA.

### 3.3 An unbounded-arity corollary

In the reduced rule join two row types whenever either can apply to the other. Suppose that in each connected component there is a number $d$ such that each type uses $d$ or $d+1$ distinct non-date letters, and that every allowed pair identifies the first $d$ distinct lower letters in increasing order. This is a finite test. Different components can use different $d$.

Apply the construction separately for each component and each marked base of length $d$, using the marked letters above the base as its repeating principal letters. Omit a base with no such letters. Put the initialization and growth stages immediately after the last base letter, or at the bottom. Put private dates of the repeating stages just after their principal letters. If many insertions share a gap, put repeating private blocks before the initial segments for new bases, ordering within each group by component and base in a fixed lexicographic order. No two pieces can interact since the base and component are read off the words.

For a subhistory, only bases from its selected marks can be reached from the cube. A word in such a piece has its center in the same piece. A private date of another piece supplies no leaves here, and the only active principal dates are selected marks. The comparisons in §3.2 therefore combine. All letters indexing an inserted block are at or below the mark after which it is inserted, so the combined comparisons have the required pins. This proves the corollary also for arbitrary original rules passing this test **after** the two reductions.

## 4. Sharp leading terms for two letters

For the upper bound in §3, write $r$ for the number of mixed types surviving at each repeating stage after subtracting those turned into leaves in §2.2. Thus $0\le r\le2$. The initial segment is bounded by an absolute constant. The construction through §2.2 uses $O(n^2)$ words and $O(n)$ dates. At mark $p_i$ with $i$ prior marks, the number of centers at that date is $ri+O(1)$. There are at most $2-r$ private dates in the block after $p_i$, with one center apiece. Each such date comes from a different assigned mixed type. Trimming can only lower these counts.

At any date in that block, including $p_i$, the number of earlier centers is at most $r\binom i2+O(n)$. The last lift adds at most one leaf per earlier center per date. Summing gives at most
$$
             r(3-r)\binom n3+O(n^2)\le 2\binom n3+O(n^2)
$$
words. In two letters a high guard needs only one extra point per target, reused at all later dates. This gives at most $2\binom{n-1}2+O(n)$ letters.

**A rule attaining both leading terms.** Only $(x,h)$ with $x<h$ applies. It accepts either mixed word of earlier date $b$ precisely when $b<x$. For $n\ge4$ its exact minima are
$$
                 n^2+2\binom n3,\qquad n+2\binom{n-1}2.
$$

All marked increasing words must be centers. Otherwise all such words join, by two-mark agreement. Varying $x$ at a common $h$ would fix the whole chosen target below the smaller $x$, giving it two leaves at $h$. Decreasing words are automatically centers. For marks $a<b<x<h$, both $(a,b)$ and $(b,a)$ must therefore have been taken before $(x,h)$ acts. By agreement on triples $a,b,h$ this holds at every marked triple $a<b<h$, even without a spare $x$. The inverse leaves are extra words since no marked word joins. The final date alone needs two distinct extra lower letters per earlier pair.

Conversely, after each mark $b$ except the last insert one point per marked mixed target of date $b$, in target order. At every marked $h>b$ add the increasing word with that point and $h$. In order, these take exactly their intended targets. Every marked increasing applicant finds all acceptable targets taken. The selected histories keep exactly the added leaves belonging to their triples and satisfy the pins.

For four marks one concrete alphabet has marks $0,1,4,9$. After 1 the points 2 and 3 correspond to $(0,1)$ and $(1,0)$. After 4 the points 5 through 8 correspond to $(0,4),(1,4),(4,0),(4,1)$. At 4 add $(2,4),(3,4)$. At 9 add the six increasing words indexed by $2,3,5,6,7,8$. This gives 24 words on 10 letters.

## 5. What survives when both inequalities are strict

Take the case
$$
                   p(u)<p(x)<q<h
$$
for every acceptable pair $x[h]\to u[q]$. Acceptance then depends only on the two rows. Write $x\to u$ for this relation. Even this case allows arbitrary relations of joint order type with strictly decreasing maxima.

### A finite equivalent of the strict case

There are finitely many labels, each with a fixed arity. A vertex is a label and a strictly increasing tuple of its arity. Allow one empty label with maximum $-\infty$. Specify any relation by label pairs and joint order types, with arrows only to strictly smaller maxima.

Choose an ordered alphabet with $n$ marks. To each vertex $x$ on the marks assign a vertex $f(x)$ on the alphabet so that

1. $f(x)=x$ or $x\to f(x)$.
2. No arrow joins any two members of the image.
3. For equally large subsets of marks, the assignments on the vertices over those subsets agree under increasing renaming of the marks and all used letters, with the same pins below the first difference as in Star.

Call this the **free-set question** here. Its universal assertion is equivalent over PA to the universal strict case. The reverse construction uses a particular ordering of the letters inside a word, so the equivalence concerns the schemes. One can also take the free-set question with just positive arities. If an empty label is present it fixes itself. Send all marked types pointing to it there, then omit those types and the empty label when solving the rest.

**From a free image to stars.** Use a label per row type, recording the distinct lower letters of the row in increasing order. For every marked row $x$ with $f(x)\ne x$ and a later marked date, insert a fresh date $q_x$ just above $p(x)$, ordering these dates within a gap by applicant priority. Add $f(x)[q_x]$ as the only word of that date. The rest of the board is the marked cube.

These added words and all marked copies of fixed rows are centers by freeness. Each other marked applicant $x[h]$ takes its own place at $q_x$. It cannot use a date at or below $p(x)$. Before its own place in the gap, all the inserted places belong to earlier applicants at $h$. This verifies play by induction. In a subhistory the only additions to the cube are the private centers for the selected nonfixed rows. Their inverse leaves at selected later dates are copies of those same rows. Condition 3 controls the lower letters, and the position of each new date is determined by marks no larger than its defining maximum. This gives the pins.

**From stars to a free image.** Give each nonempty label a distinct word pattern representing $x[h]$. Put $p(x)$ in the **first coordinate**, put all the tuple letters in increasing order next, and fill remaining positions with $p(x)$ and $h$ in a label-specific pattern, ending in $h$. Increase the word length to provide enough patterns. Use the constant word for the empty label. Accept only the prescribed strict pairs. All unused patterns are isolated. In particular, at one date an earlier applicant capable of taking a place has lower maximum at most that of any later nonconstant encoded applicant.

Take $n$ marks $E$ followed by four spare marks $a<b<c<H$. Look at each row $x$ on $E$ at date $H$. If it is a center put $f(x)=x$. Otherwise use the row of its chosen center, deleting that center's date. The strict inequalities give condition 1. Compare subhistories with $H$ appended to see condition 3.

The substantial point is freeness, including between **two auxiliary outputs**. Every image row $v$ has a center copy near each $s\in\{a,b,c\}$ as follows.

* For a fixed row, use $v[s]$, which is a center by comparison with $v[H]$.
* If $v=f(x)\ne x$, replace every occurrence of $p(x)$ in the lower letters of $x$ by $s$, keeping date $H$. The chosen center still has row $v$, since all its lower entries are strictly below the original $p(x)$ and are pinned. Use just the supports of the two input rows together with the final date for this comparison. Its new date is strictly above $s$. It is below the next spare mark. Indeed vary $H$ down to that next spare, keeping the changed row. The entire center at the smaller final date lies below it and is pinned.

Here the next spare after $c$ is $H$ itself. If an image has several sources, use the same chosen source throughout.

Suppose $u\to v$ among image rows. Use the copy of $u$ near $c$ and compare the two copies of $v$ near $a$ and near $b$. In both cases the $u$ copy could have taken the $v$ copy. For $u$ to be a center each place must have an earlier winner at the date of that same $u$ copy. Compare the histories on $E\cup\{a,c,H\}$ and $E\cup\{b,c,H\}$. The $u$ copy is unchanged and the $v$ copies correspond. The inverse winners correspond as well. Their lower entries are all at most $p(u)$ by the first-coordinate priority. This maximum is below $a$ because $u$ is fixed on $E$ or was obtained strictly below an input maximum on $E$. All lower letters of the two winners are therefore identical. Their date is identical too. One word cannot join two different places. This contradiction proves freeness.

This proof explains why depth one can still impose real restrictions. The earlier loss is used to force compatibility of the outputs with one another. The strict inequality below the input maximum makes those outputs recur at many dates.

### A second unbounded-arity construction

Suppose in addition that the finite directed graph on labels, with an edge for every possible arrow type, is acyclic. The free-set question then has a uniform ZFC proof even when the relation makes arbitrary comparisons between the two lower tuples.

On the ordinal $L=\omega^\omega\cdot\omega$ color a vertex in if none of its outgoing neighbors is in. Compute in an order of labels with targets first. This is a finite recursion defining a first-order predicate in the pure linear order, one formula per label. An in-vertex maps to itself. An out-vertex maps to the first in-neighbor, in a fixed order of labels and then lexicographically. These choices exist on a well-order and are first-order definable. Their image is free.

Take marks $\omega^\omega\cdot i$ for $1\le i\le n$. Every two equal-length selections have the same first-order type. This continues to hold with any single additional parameter below the first differing mark. For completeness, any two nonzero ordinal multiples of $\omega^d$ agree through quantifier rank $d$. At the induction step write a chosen position as a multiple of $\omega^d$ plus a remainder below $\omega^d$. Copy the remainder in the other order, using a zero initial multiple if the first had zero and one block otherwise. The left intervals agree by induction and concatenation, and the right intervals are nonzero multiples of $\omega^d$. This gives the finite back-and-forth proof starting with rank zero. Between the marked points the open intervals are nonzero multiples of $\omega^\omega$, as is the final tail. With one extra earlier parameter the intervals through it agree literally on the common part, and the interval from it to the next differing mark is again such a multiple.

Apply this to the formulas comparing output coordinates, including comparisons with the extra parameter. Every output below the first difference is fixed by taking that output as the parameter. Keep just the finitely many used letters and renumber. Section 5 now constructs the required board. This proves a uniform special case of Star via §2 whenever the reduced relation is strict and acyclic on row types.

### Where the attempted uniform proof stops

For general strict rules the label recursion can cycle, even with one label. Decreasing tuple maxima still let us compute the greedy free set on a particular well-order. The argument above loses the first-order formulas of bounded finite depth. That loss matters because the pins refer to actual earlier letters. I do not know how to get a free image with the required symmetries for all such rules.

A cycle by itself is weak evidence. For instance take one label of arity $d\ge2$ with $x\to y$ precisely if $x_1<y_1<\cdots<y_d<x_d$. After each mark $a$ place a private copy $B_a$ of a $d$-tuple before the next mark. Set $f(x)=B_{x_1}$. Distinct outputs live in disjoint intervals, so the image is free, and the positions of the blocks give the pins. For a concrete next test, allow an arbitrary union of joint order types for just one label of arity three, including ties. This tests whether outputs for different pairs of lower arguments can all be placed compatibly.

The closest comparison I found is [Friedman, *Order Invariant Graphs and Finite Incompleteness*, Propositions 3.2 and 3.4](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf#page=3). There, reduction applies on successive domains including letters from earlier choices and there is an upper shift. Here only the original marked tuples require answers. On the other hand the answers themselves must agree under every partial increasing correspondence of the marks, with pins. Also the arrows here strictly decrease the maximum. I do not infer Friedman's lower bound from this comparison. The project's kernel-shifts draft likewise uses a closure rule absent here. The matching side is related to [the literature on master preference lists](https://doi.org/10.1016/j.dam.2008.01.002). I found no earlier proof of the reductions above. Priority remains open.

## 6. Computation and decision

The companion C++ program checks all binary rules. With the later date fixed, a double has three possible target types. Each of the two mixed applicant types has three positions for its lower letter relative to a double and five positions relative to each mixed target. This gives $3+2(3+5+5)=29$ independent bits.

The program groups tables by the earliest high guard type per target, the chosen pattern in §2.2 per applicant, and the reduced rule. Inside each group it builds one board. It reruns the original greedy process with all free bits off and all free bits on. If the two assignments agree, induction at the first possible difference proves that all intermediate tables give this very assignment. It then checks the histories. This is exhaustive coverage by intervals of rules, without replaying half a billion tables separately.

Run with assertions enabled.

~~~sh
g++ -std=c++17 -O3 -DFULL_CHECK check-star-reduction.cpp -o check-star
./check-star 5
~~~

| Marks | Groups | Original rules covered | Check | Largest board used |
|---:|---:|---:|---|---:|
| 4 | 1,459,976 | 536,870,912 | Adjacent omissions | 55 |
| 5 | 1,459,976 | 536,870,912 | All 110 comparisons per group | 91 |

The four-mark run used the build without FULL_CHECK. Comparing omissions of adjacent marks suffices because the isomorphisms restrict to smaller histories and any equal-size selection can be moved to any other by sliding across adjacent gaps above the first difference. The computations test the construction. The arbitrary-$n$ proof is in §3. I have not machine-formalized the proofs. No computational check of the unbounded-arity theorems is claimed.

**Decision.** Set aside binary rules and the two solved families as independence targets. Keep the original uniform question open. The first diagnostic for a general construction is now the free-set question of §5 with cycles among labels. It already occurs with the maximum lower entry first and no equality at either boundary in (1). A solution there would still leave the general equality cases. A reversal would need to work without requiring answers on tuples of auxiliary letters. Adding such a closure requirement would change the question and move directly toward existing Friedman problems.
