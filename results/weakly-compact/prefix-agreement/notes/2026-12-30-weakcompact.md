> **Provenance.** Imported 2026-12-31. Source: local working notes of the Codex sessions, file notes/2026-12-30-weakcompact.md. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped, 1 link to a local page replaced, local script path rewritten, mention of a local page restated. Not peer reviewed.

# How long can binary words evade a common branch?

30 December 2026 · Paper proof · No Lean verification

## The finite question

Write a word of length one, then one of length two, and so on, in a binary alphabet. How many words force $k$ of them with the following property?

> **After each selected word, all the later selected words agree through its length.**

For example, $0,10,110,1111$ works for $k=4$. The first word imposes agreement on the next three in position one. The second demands agreement on the next two through position two. Their own bits need not match the later ones. In particular $0,10,110$ has no pair with one a prefix of the other.

Write $N(k)$ for the least number forcing this, starting with length one. Equivalently, choose indices such that for each selected triple $i<j<l$, the words $w_j,w_l$ have a common prefix of length at least $i$.

**Result.** The infinite version at an uncountable cardinal is equivalent to the weak compactness pair-coloring property. Yet Peano arithmetic (PA) proves the finite assertion. Its thresholds have Ackermann growth, with
$$
N(1)=1,\quad N(2)=2,\quad N(3)=4,\quad N(4)=22.
$$
Even selecting a cut that dictates every future comparison leaves room for a terminating search based on the number of choices still needed. Even pair-dependent tests with overlapping groups succumb to a weighted-block argument. For them [four selected indices require exactly 127](#why-four-words-now-need-127).

## Exact finite reduction

Build a tree from a list. The first word, of length $t$, becomes its root. Sort the remaining words into lists according to their first $t$ bits, preserving order inside each list. Apply the same procedure to each nonempty list.

**The height in vertices equals the largest legal selection.** Every path works. Conversely, in a nonempty selection replace its first index by the root index if needed. This only shortens the first required comparison. All other selected words therefore belong to one child list if there are any. Repeat inside it.

This gives an exact numerical game. Each open list is described by a pair $(p,r)$, meaning that $p$ initial bits are prescribed and $r$ more vertices are allowed along this path. Start with $(0,k-1)$, time $t=1$, for $k\ge2$.

* Choose any open list $(p,r)$ and erase it. If $r>1$, add $2^{t-p}$ copies of $(t,r-1)$. If $r=1$, add nothing.
* Increase $t$ by one. Stop when no list remains.

The largest possible stopping time is $N(k)$. Indeed, avoiding a selection of size $k$ uses exactly these slots. Conversely, keep the actual bit prefixes on the lists. They describe disjoint cylinders, sets of words extending a fixed prefix. On playing a list one may use any length-$t$ extension of its prefix. Its new lists are all the extensions through $t$ bits, independently of the word just used. No list with zero remaining capacity may be used. This realizes every play and explains the one-step shift between the longest avoiding list and its stopping time.

For $k=4$ the root leaves two slots of capacity two. Use one at time two. It produces two terminal slots. The second slot of capacity two must be used by time five, when it produces at most $2^{5-1}=16$ terminal slots. Using it exactly then maximizes the total and ends at time 22. An avoiding list has arbitrary first word, then three words starting in zero, then a word starting in one followed by all sixteen five-bit prefixes starting in one. Use different two-bit prefixes on words three and four. Pad each prefix with zeros to the required length.

## Ackermann bounds

Put $F_1(x)=x+1$ and $F_{r+1}(x)=F_r^x(x)$ for $x\ge1$, where exponents on functions count iterations. For $k\ge3$,
$$
F_{k-2}(2)\le N(k)\le F_{2k-1}(2).
$$
These bounds place $N$ between linear changes of index in the Ackermann hierarchy. For instance $F_{n+2}(2)\ge F_n(n)$, since $F_{n+1}(2)\ge n$ by induction and the next application iterates $F_n$ at least once.

**Lower bound.** Always finish one child and its descendants before starting its next sibling. Let $L_r(x)$ be the number of moves this uses for a slot of capacity $r$ opened for play at time $p+x$ with $p$ bits fixed. Only the difference $x$ matters. Set $G_r(x)=x+L_r(x)$. Then
$$
L_1(x)=1,\qquad L_{r+1}(x)=G_r^{2^x}(1).
$$
The first move creates $2^x$ children. The time relative to their common prefix length starts at one and after each child advances by that child's cost, giving the displayed iteration. Since $2^x\ge2x$, the first $x$ iterations reach at least $x$ and at least $x$ iterations remain. Hence $G_r(x)\ge F_r(x)$ by induction. The stopping time $G_{k-1}(1)$ dominates $F_{k-2}(2)$ because $G_{k-2}(1)\ge2$.

**Upper bound.** At any time $t$ the open prefixes are disjoint and all shorter than $t$, so there are at most $2^t$ slots. From time $t\ge2$ consider any run of consecutive moves using capacities at most $r$. The following increasing functions bound the time immediately after that run.
$$
W_1(t)=t+2^t,\qquad W_{r+1}(t)=(u\mapsto W_r(u)+1)^{2^t+1}(t).
$$
Capacity-one moves add no slots. In a run bounded by $r+1$, no new slot of capacity $r+1$ is created. At most $2^t$ such moves separate at most $2^t+1$ lower-capacity runs, including empty runs. This proves the recursion.

For $t\ge2$, $W_r(t)\le F_{2r+1}(t)$. First $F_3(t)=t2^t$. For the induction put $j=2r+1$. Each application of $W_r+1$ costs at most two iterations of $F_j$. In $F_{j+2}(t)$ the first application of $F_{j+1}$ reaches at least $2(2^t+1)$, since $j+1\ge4$ and $F_4(t)\ge F_3(F_3(t))$. A second application provides enough iterations of $F_j$. The upper bound follows by starting at time two after the root. All the arguments use finite lists and induction on integers. PA proves totality here by inducting on $r$ in the assertion that each input has a finite computation record, with an inner induction on the iteration count.

## When later words choose the test

Give every pair $i<j$ a partial binary word on the positions of the board, with at most $i$ specified bits. At a selected cut $i$, the partial words it receives from all later selected $j$ must agree on overlaps. Both the positions and their values may depend on the entire pair $(i,j)$. Denote the forcing threshold by $M(k)$. One restricted case allows each $j$ to choose up to $i$ positions in a single fixed word $w_j$ of length $j$. A cut can now say nothing at all about two of the words, yet require comparisons on different coordinates with a third.

More generally, for each $i$ give a probability distribution on groups of later indices. Require that every later index belongs to the random group with probability at least $2^{-i}$. Find $k$ indices so that after each selected $i$, all later selected indices belong together to some group of positive probability there. Call the threshold $P(k)$. All distributions can be taken rational for a finite formulation. The proofs also allow real probabilities.

The second principle covers the first. At $i$, choose a uniformly random binary string of the full board length. Take as a group all later words matching it on their designated positions. Pairwise compatibility of a collection of partial words is exactly simultaneous compatibility, and each has probability at least $2^{-i}$ of matching. Thus
$$
N(k)\le M(k)\le P(k).
$$

**The general principle is still provable in PA.** For any starting index $a$, target $k$ and positive rational $\varepsilon$, build a finite interval starting at $a$ and probability weights on it such that every subset containing no legal $k$-selection has weight at most $\varepsilon$, uniformly over all the group distributions. For $k=1$ any weights work.

For the step from $k$ to $k+1$, take $m$ consecutive blocks, with $1/m\le\varepsilon/2$, and give each total weight $1/m$. Use a singleton first block. If the preceding block ends at $b$, construct the next by induction for target $k$ and tolerance $2^{-b}\varepsilon/2$, scaling its weights down by $m$.

Let $x$ be the first member of a nonempty bad subset. Its block accounts for at most $1/m$. Intersect the bad subset in each later block with a random group at $x$. The intersection has no legal $k$-selection or we could prepend $x$. Its expected weight in that block is therefore at most $2^{-b}\varepsilon/(2m)$, yet it retains at least $2^{-x}$ times the bad weight in that block. Since $b\ge x$, that bad weight is at most $\varepsilon/(2m)$. Summing proves the induction. Use $a=1,\varepsilon=1/2$ to force success. This proof is finite arithmetic with the same nested induction as for the tree bound. It also works with any prescribed positive lower bounds in place of $2^{-i}$ by taking their minimum through $b$ at each step, provided the bounds are available in the base theory.

## Why four words now need 127

**Exact result.** $M(4)=P(4)=127$, compared with $N(4)=22$. The lower example uses a separate label on each pair. The threshold for choosing positions within a single fixed word per index remains between these two bounds.

First consider sorting the later indices into at most $2^i$ classes at each $i$, with a successful selection requiring the later indices to have one common label at that cut. Represent each label by its $i$ bits on the first $i$ positions. Equal probabilities on the $2^i$ groups including empty groups satisfy the probability condition.

**An avoiding example on 126 indices.** At cut one use the classes $\{2,3,4,5,6\}$ and $B=\{7,\ldots,126\}$. Split $B$ consecutively into four sets $B_j$ of sizes $2^j$ for $3\le j\le6$, using $8+16+32+64=120$.

* At cut two the classes are $\{j\}\cup B_j$ for those four $j$.
* At cut $j$ from three to six, give the elements of $B_j$ all $2^j$ different labels. Give the remaining indices through six distinct labels from that same palette. Put every element of $B\setminus B_j$ on a label unused by those remaining small indices.
* At every cut in $B$ give distinct labels to all later indices.

Suppose $i<j<l<s$ worked. If $i=1$ then $j,l,s$ lie in one class, and cut $j$ separates $l,s$. If $i=2$ then either $j$ lies in $B$ or $l,s$ both lie in $B_j$, again impossible. If $3\le i\le6$ and $j\le6$, the label of $j$ at $i$ is shared by only one other index. All cases with $j\in B$ are already excluded.

**Upper bound for arbitrary groups.** Suppose there is no legal selection of four among 127 indices. Every positive-probability group at cut $i$ has no legal triple inside it. If its first element is $j$, a random group at $j$ can retain at most one of its remaining members. By expectation the original group therefore has size at most $1+2^j$.

At cut one balance the two blocks. Give weight 121 to each of $2,3,4,5,6$ and 5 to each of the 121 remaining indices. Either block weighs 605. A group starting at two has room for at most five indices and thus weighs at most 605, with equality only for the first block. Starting at three, four, five or six gives respective upper bounds
$$
4\cdot121+5\cdot5,\quad 3\cdot121+14\cdot5,\quad
2\cdot121+31\cdot5,\quad 121+64\cdot5.
$$
Each is strictly below 605. Starting later, equality is possible only for the whole second block. Since coverage gives expected weight at least $1210/2=605$, every group of positive probability is one of the two blocks, and both must occur.

Consequently a group at cut two can contain at most one of $3,4,5,6$. Each occurs with probability at least $1/4$, so exactly one occurs, each with probability $1/4$. It is the first element of the group. Hence its expected size is at most
$$
1+(8+16+32+64)/4=31.
$$
Coverage requires at least $125/4>31$. This contradiction proves the upper bound.

## The uncountable comparison

For an uncountable cardinal $\kappa$ take a word $w_\alpha$ of ordinal length $\alpha+1$ for each $\alpha<\kappa$. Ask for $\kappa$ selected indices with the same rule. This is equivalent in ZFC to every binary coloring of pairs of ordinals below $\kappa$ having a homogeneous set of size $\kappa$.

**Words imply pairs.** Write the color of $(\alpha,\beta)$ in position $\alpha$ of $w_\beta$ when $\alpha<\beta$, indexing from zero. Fill the last bit arbitrarily. On a successful selection the color from each index to all later ones is constant. Thin to one of those two colors.

**Pairs imply words.** First, $\kappa$ is regular. Otherwise partition it into fewer than $\kappa$ blocks each smaller than $\kappa$ and color by whether a pair lies in one block. Also $2^\lambda<\kappa$ for every cardinal $\lambda<\kappa$. Otherwise take the least counterexample $\lambda$ and list $\kappa$ distinct binary words of length $\lambda$. Coloring pairs by their lexicographic direction gives a strictly monotone sequence of length $\kappa$. Its consecutive pairs have distinct common prefixes up to their first difference, since a monotone sequence crosses each binary split at most once. There are fewer than $\kappa$ such prefixes by minimality and regularity.

Now color $\alpha<\beta$ according as $w_\alpha$ is lexicographically at most the corresponding prefix of $w_\beta$ or is greater. Along a homogeneous set, at each fixed length $\gamma<\kappa$ the prefixes eventually form a monotone sequence. It stabilizes since there are fewer than $\kappa$ possible prefixes and $\kappa$ is regular. Recursively choose each new index in that set beyond all previously chosen indices and all their stabilization thresholds. Regularity permits $\kappa$ steps. This proves the rule without assuming a branch theorem.

## Checks and next question

Exhaustive checks of all lists through length five, including 32,768 lists of length five, compared the tree height with direct triple tests. A separate search over the numerical game gave $2,4,22$ for the targets $2,3,4$. The same script checks every possible first pair in the 126-index construction for a compatible pair of later indices and checks the weight bounds. The script is [check.py](../weakcompact/check.py). The growth estimates and the uncountable comparison are paper proofs.

The [project question](../../../program/questions-by-cardinal/README.md#weakly-compact) asks how to avoid the automatic branch through the last level of a finite tree. Here the words can be mutually incompatible. The new shortcut is replacing the first selected index by the earliest available one. In the project's [conflicting trees](../../../rw/conflicting-trees/README.md) the branching choices are subject to an additional extremal condition. Here the lists are free to fill independently after a split. Allowing the later words to dictate comparisons defeats the tree decomposition. The weighted argument shows why a proof of larger strength would still have to overcome the uniform positive coverage at each cut. No priority or independence claim is intended.
