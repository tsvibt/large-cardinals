> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/finite-face-countdown.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# A finite countdown from two deletion maps

*Research note, 23 December 2026*

The starting point was a diagram with two distinguished faces of each set, obtained by deleting its first or last member. This note keeps those faces, changes the success condition, and obtains a finite computation whose uniform termination implies the ordinary Goodstein theorem. Its termination has a separate proof from finite adjacent Ramsey. This locates the result at the scale of Peano arithmetic. I have no reduction here of the earlier uncountable coloring principles to arithmetic.

Sections 1–2 give the construction and its first values. Sections 3–4 derive it from the face maps and give a finite version of the full diagram. Sections 5–7 give the lower bound. These are research arguments. I have checked small cases computationally but have no independent formal verification or claim to priority.

## 1. The countdown

Start with pairs of nonnegative integers, ordered coordinatewise. At each successive level take the finite antichains of the previous level, including the empty antichain. An antichain is a set of pairwise incomparable elements. Use the following partial order at the new level.

$$
 A\preceq B
 \quad\Longleftrightarrow\quad
 \forall b\in B\ \exists a\in A\quad a\preceq b.
 \tag{1}
$$

Equivalently, the upward closure of $A$ contains that of $B$. An antichain is the unique minimal generating set of its upward closure. Write $P_h$ for level $h$, with $P_0=\mathbb N^2$. The **bound** of an object is the largest integer occurring anywhere in it, or zero if none occurs. Write $P_h(n)$ for the finite set of objects of bound at most $n$.

Use a second order, a total order, to decide which move to make.

- Compare pairs lexicographically, first coordinate first.
- Write antichains in increasing order for the preceding total order. Compare the lists lexicographically, **with the end marker larger than every entry**. In particular, extending a list makes it smaller. The empty list is largest.

This total order extends (1). Indeed if $A\preceq B$ and $A\ne B$, the least element where they differ must be in $A$. Otherwise that element of $B$ has a strictly smaller witness in $A$, which must already belong to $B$, contrary to incomparability.

Fix the height $h$. At time 1 take the largest member of $P_h(1)$. This is $(1,1)$ at height zero and $\varnothing$ at higher levels. Then repeat one instruction.

> At time $n+1$, take the greatest member of $P_h(n+1)$ strictly below the current object in the total order. If none exists, stop.

Let $L(h)$ be the number of terms, counting the starting term. Everything needed to compute a specified finite prefix is primitive recursive. In particular, one may generate the levels by bounded powerset iteration.

**Main result.** Every $L(h)$ is finite. If $g(m)$ is the number of ordinary Goodstein steps from $m$ to zero, then

$$
 g(m)\ \le\ L(4m+24).
 \tag{2}
$$

The lower bound is a finite simulation, formalizable in PA. The proof uses the fact that every finite prefix before Goodstein termination would give at least that many countdown terms. In particular, assuming PA is consistent, PA does not prove that the countdown terminates at every height.

The greedy rule is useful because it dominates every strictly decreasing sequence in the total order subject to the same bounds. If the greedy term at time $n$ is at least the rival term, then the rival's next term is an available choice for the greedy move. This proves domination at the next time as well.

There is also a formulation as an unbounded statistic of finite tables. For each $N$, compute the first $N+1$ stages at heights $0,\ldots,N$, stopping runs when they end. Let $s(N)$ be the least height whose run has more than $N$ terms, or $N+1$ if absent. Then

$$
s(N)\longrightarrow\infty
\quad\Longleftrightarrow\quad
\forall h\ L(h)<\infty.
$$

Indeed only finitely many lower heights have to finish to clear any given threshold. Conversely a nonterminating height bounds $s(N)$ eventually. The calculation of $s(N)$ requires no unbounded search.

## 2. Six steps, then a very long run

Height zero gives exactly

$$
(1,1),\ (1,0),\ (0,3),\ (0,2),\ (0,1),\ (0,0).
$$

At height one, increasing first coordinates force decreasing second coordinates. The first few terms are

| Time | Antichain |
|---|---|
| 1 | $\varnothing$ |
| 2 | $\{(2,2)\}$ |
| 3 | $\{(2,2),(3,1)\}$ |
| 4 | $\{(2,2),(3,1),(4,0)\}$ |
| 5 | $\{(2,2),(3,0)\}$ |
| 6 | $\{(2,1)\}$ |
| 7 | $\{(2,1),(7,0)\}$ |
| 8 through 11 | The last first coordinate counts down from 6 through 3. |
| 12 | $\{(2,0)\}$ |
| 13 | $\{(1,13)\}$ |

There is a useful exact recurrence here. Suppose a term ends in $(x,y)$ at time $t$, with $d=t-x$. Let $F_y(d)$ be the final time minus $x$ when that last pair first becomes $(x,0)$ with the same preceding list and nothing after it. Then

$$
 F_0(d)=d,\qquad
 F_y(d)=F_{y-1}\big((z\mapsto F_{y-1}(z)+2)^{\,d+1}(0)\big)
 \quad(y>0).
$$

The exponent denotes iteration. First append $(t+1,y-1)$. After its second coordinate reaches zero, move its first coordinate one step left and reset its second coordinate to $y-1$. Each such change increases the time by one and decreases the first coordinate by one, giving the $+2$. The appended first coordinate visits $t+1,t,\ldots,x+1$. After this the parent changes to $(x,y-1)$, and the last application of $F_{y-1}$ finishes the calculation.

Thus $F_1(d)=2d+2$ and $F_2(d)=2^{d+4}-6$. The recurrence is increasing in $d$ and nondecreasing in $y$, by induction. Already $F_3(12)$ exceeds a tower of thirteen twos, since the iterated map is $z\mapsto 2^{z+4}-4$, starting at zero. This gives the claimed lower bound on $L(1)$ from time 13. I did not run height one to completion.

## 3. The finite face problem

Let $[N]=\{1,\ldots,N\}$. For each $k\ge1$, take the directed graph whose vertices are $k$-subsets of $[N]$. Every $(k+1)$-set $T$ contributes the arc

$$
 T^- = T\setminus\{\max T\}
 \quad\longrightarrow\quad
 T^+ = T\setminus\{\min T\}.
$$

A path slides a window of width $k$ along an increasing sequence. The two end deletions are the same ones used in the earlier infinite diagram.

**Finite assertion.** For every $k$ there exists $N$ such that every red-blue coloring of the arcs has a monochromatic directed path whose number of arcs exceeds the largest member of its starting vertex.

This replaces exact repeated colors on a complete infinite diagram with a path whose required length is set by its starting position. Growth of the target matters. With a fixed target length the ordinary finite Ramsey theorem suffices. With one color, $N=2k+1$ suffices even for the growing target.

Here is an exact correspondence for each $k,N$. Call a labeling $f$ of the $k$-sets by pairs of nonnegative integers **bad** if both coordinates of $f(S)$ are at most $\max S$ and

$$
 f(T^-)\npreceq f(T^+) \quad\text{for every }T.
 \tag{3}
$$

- Given a coloring avoiding the desired path, label each vertex by the lengths of the longest red and blue paths starting there. Each arc strictly decreases the coordinate of its color.
- Given a bad labeling, color each arc by a coordinate that strictly decreases. Every monochromatic path has length at most its initial value in that coordinate.

Thus a bad labeling is exactly an obstruction to the path assertion. Existence of $N$ follows from Friedman's finite adjacent Ramsey theorem [1,2]. It also follows from infinite Ramsey and compactness by a finitely branching tree, since an infinite monochromatic sequence would give paths of unbounded length from one fixed starting vertex.

### Why two coordinates suffice for the full finite adjacent Ramsey theorem

The usual finite adjacent Ramsey assertion allows an arbitrary number $r$ of coordinates in (3). Its convention on $0,\ldots,R$ with bound $\max S+1$ translates to ours by adding one to the inputs. Only increasing tuples are used.

Suppose $f$ is a bad $r$-coordinate labeling in dimension $d$. On $(d+r)$-sets $X$ form $g(X)$ by taking the last $d$ entries of $X$, subtracting $r$ from them, and applying $f$. It is still bad, and bounded by $\max X-r$. On each $(d+r+1)$-set $U$ let $i(U)$ be the first dropping coordinate from $g(U^-)$ to $g(U^+)$, numbered from $0$ to $r-1$. Put $v(U)=g(U^-)_{i(U)}$.

On each $(d+r+2)$-set $T$, put $U=T^-$ and $V=T^+$. Assign the pair

$$
 \begin{cases}
 (i(U),r-i(U))&\text{if }i(U)\ne i(V),\\
 (r+v(U),0)&\text{if }i(U)=i(V).
 \end{cases}
$$

The pair is bounded by $\max T$. Along consecutive windows $U,V,W$, two successive pairs of the first kind have different, incomparable tags. Pairs of opposite kinds are incomparable. Two pairs of the second kind use the same dropping coordinate, so $v(U)>v(V)$ by $U^+=V^-$. This is a bad two-coordinate labeling on the same $[N]$.

Consequently the two-color path assertion implies the arbitrary-coordinate theorem by a finite change of dimension. The converse is immediate. This reduction and its converse use only elementary finite operations. The PA unprovability of the arbitrary-coordinate theorem is recorded in [1, Theorems 1–2].

### Restoring all the faces

Here is an entirely finite version closer to the original diagram. For every $k\ge1$ there exists $N$ with the following property. On the nonempty subsets of $[N]$ of size at most $k+1$, color the arrows $T^-\to T$ and $T^+\to T$ red or blue whenever $|T|\ge2$. There is a set $H=\{x_1<\cdots<x_s\}$ with

$$
 s-k>x_k
$$

such that on all those subsets of $H$, the two arrow colors depend only on the size of $T$ and which end was deleted. Here $s\ge k+1$ is understood. One may even color all arrows from immediate faces and ask for dependence only on size and the position deleted.

For the upper bound, a counterexample at every $N$ would give an infinite counterexample by the finitely branching tree of restrictions. Apply ordinary infinite Ramsey successively to the finitely many sizes, coloring each set by its vector of incoming colors. The resulting infinite homogeneous set has a long enough initial segment.

For the lower bound, put the color of each shift arc on the first of its two top-level arrows and fill all other arrows arbitrarily. A solution gives a monochromatic path on successive $k$-windows of $H$. It has $s-k$ arcs and the first window ends at $x_k$. Thus this finite diagram assertion already implies the path assertion. The lower bound uses just one arrow at the top level. It does not show that coherence across all levels is necessary for PA independence.

The two changes from the earlier infinite problem are explicit. The subset vertices are supplied as the ambient Boolean lattice, and the selected index set must be long relative to its own beginning. The depth $k+1$ is specified in advance. If one instead required homogeneity at all sizes through $s$, an adversary could choose the color at $T$ by comparing its size with its least member, so the distinction matters. For instance, on $T$ of size at least two use the bit $|T|>\min T$. In any putative solution take size $x_1+1$ and compare the initial window to the next window of that size. The first has bit one and the second zero because $s\ge x_1+2$.

## 4. Where the nested sets come from

There is an exact way of eliminating one face dimension. Start with a bad labeling $f$ of the $k$-sets by objects in $P_j$ of bound at most the largest input, where $k>1$. For each $(k-1)$-set $S$ take the minimal elements of

$$
 \{f(\{a\}\cup S):1\le a<\min S\}.
$$

This antichain $A(S)\in P_{j+1}$ has bound at most $\max S$. For a $k$-set $X$, the value $f(X)$ occurs in the list for $X^+$. No element of the list for $X^-$ is below $f(X)$, by badness. Choose a minimal element below $f(X)$ in the list for $X^+$. It witnesses $A(X^-)\npreceq A(X^+)$.

Conversely, given such a bad antichain labeling, for each $X$ choose

$$
 f(X)\in A(X^+) \quad\text{with no }a\in A(X^-)\text{ below or equal to }f(X).
$$

This is possible by (1). Consecutive $X,Y$ have $X^+=Y^-$, so $f(X)\npreceq f(Y)$. The bound is preserved.

After $k-1$ eliminations, the obstruction is exactly a list $a_1,\ldots,a_N$ with

$$
 a_i\in P_{k-1}(i), \qquad a_i\npreceq a_j\quad(i<j).
 \tag{4}
$$

This explains both the nesting and the direction of comparison. Related fixed-target path counting by iterated lower sets occurs in Moshkovitz and Shapira [3].

Every run of the countdown at height $h$ gives a list (4) for $k=h+1$, since the total order extends the partial order. This proves termination. The deterministic choice is a restriction on the possible lists. Already at height zero there is a length-eight list (4),

$$
(1,1),(2,0),(1,0),(0,4),(0,3),(0,2),(0,1),(0,0),
$$

while the greedy countdown lasts six steps. Thus unprovability for arbitrary bad lists alone would leave a gap. The remaining sections prove the lower bound for the specific greedy calculation.

## 5. Putting decreasing lists into the countdown

Define word orders $W_0=\mathbb N$ and $W_{j+1}$ equal to all finite nonincreasing lists from $W_j$, in ordinary lexicographic order **with shorter prefixes smaller**. The zero of a list level is the empty list. The successor $S_j$ adds one at level zero and appends a zero of the preceding level at every positive level. Write $C_j(n)$ for the $n$th finite value starting at zero, so $C_j(n)$ is a list of $n$ zeroes when $j>0$. The width of a word is the largest list length or leaf integer anywhere in it, with empty width zero.

**Encoding lemma.** There is a strict order embedding of $W_j$ into the countdown's total order on $P_{j+2}$ with bound at most
$$
 \operatorname{width}(w)+j+2.
 \tag{5}
$$

Here and below a strict order embedding is with respect to the total orders. The partial orders are used to keep the antichains valid.

**Step A. Encode vectors by antichains of antichains.** For a vector $z\in\mathbb N^r$ use

$$
 B(z)=\big\{\{(i,r-i),(r+z_i,0)\}:0\le i<r\big\}.
$$

Each inner pair of points is incomparable. Distinct inner sets are incomparable by their tags $(i,r-i)$. For matching tags the partial comparison is exactly comparison of the coordinates $z_i$. Hence $B$ preserves and reflects product order, and it also preserves lexicographic order because the inner sets are listed by tag. The bound is at most $r+\max_i z_i$.

**Step B. Use breakpoints of a nonincreasing list.** Fix $r=j+1$. For $a\in W_k$ and a vector $u$ of length $j-k$, define $E_k(u,a)$ recursively. At the leaves use

$$
 E_0(u,a)=B(u^\frown a)
$$

where the superscript denotes appending a coordinate. For $a=[a_0,\ldots,a_{\ell-1}]$ put $b_i=S_{k-1}(a_i)$ for $i<\ell$ and $b_\ell=0_{k-1}$. Retain position zero and every position where the value changes. Put

$$
 E_k(u,a)=
 \{E_{k-1}(u^\frown i,b_i): i\text{ retained}\}.
$$

Thus repeated equal values use just the first position of their run. The terminal zero distinguishes the end of a list from another entry.

Check simultaneously by induction the following two facts.

1. Partial comparison $E_k(u,a)\preceq E_k(v,b)$ implies $u\le v$ coordinatewise and $a\le b$ in word order.
2. Total comparison of these codes agrees with lexicographic comparison of the pair $(u,a)$, comparing the prefix vector first.

For the first fact, the retained positions increase and their values strictly decrease. By the induction hypothesis the children are therefore incomparable. Each breakpoint of the right list has a witnessing left breakpoint at an earlier or equal position with smaller or equal value. This gives the prefix comparison. Extending the two lists of successor values by zeroes forever, it also gives pointwise comparison at every position, since values cannot increase between right breakpoints. In particular it gives lexicographic comparison of the original words.

For the second fact, the children are sorted by increasing position. If prefix vectors agree, compare successive breakpoints. At the first differing breakpoint, either the values differ at a common position, or one list drops earlier than the other. In the latter case the earlier drop gives both the smaller word and the smaller position. The terminal zero ensures that no completed breakpoint list is a proper prefix of another. Hence the reversed end-marker convention for antichains causes no discrepancy.

Finally, along a descent through the recursive code, a successor only appends a zero or increments a leaf. Already existing children remain unchanged. Thus the positions and leaf entries are bounded by the original width plus one, including along any newly appended zeroes. Step A adds at most $j+1$. This proves (5) with $E_j(\langle\rangle,w)$.

## 6. Slowing down a Goodstein sequence to fit the moving bound

Use the ordinary Goodstein sequence from $m$ with starting base two. Each step rewrites the entire hereditary notation from base $b$ to base $b+1$, then subtracts one. Let $g(m)$ count the steps until zero. All the arguments here can be read for an arbitrary finite prefix up to or before zero, without assuming termination.

Put $h=m+2$ and define

$$
 T_0(b)=1,\qquad T_{a+1}(b)=b^{T_a(b)}.
$$

A number $x<T_h(b)$ has a representation in $W_h$. At level zero use zero. At each higher level list the recursively represented exponents of its base-$b$ expansion in descending order, repeating each according to the corresponding digit. This is strictly order preserving at fixed base and level, by the usual first-differing-digit comparison. Its width is at most $x$, since the digit sum is at most $x$ and exponents of a positive integer are smaller than it.

We have $m<T_h(2)$. Hereditary base change preserves this word verbatim, now valid below $T_h(b+1)$, since old digits are still legal. Subtracting one strictly decreases the word. Write $G_t\in W_h$ for the word at Goodstein time $t$, of base $t+2$.

The width might exceed the current time by a great deal. We interpolate extra decreasing words between successive Goodstein steps. Define

$$
 B_0=2,\quad B_{s+1}=2^{B_s},\quad R=2h+2.
$$

Then $T_h(t+2)\le B_{R+t}$. Indeed $t+2\le B_{t+2}$, and if $b,x\le B_s$ then $b^x\le 2^{2^{B_s}}=B_{s+2}$ for these tower values. For $B_s=2,4$ check $B_s\log_2 B_s\le 2^{B_s}$ directly, and the inequality continues for larger values.

Define $U_0=1$ and $U_{i+1}=[U_i]$. The word $U_h$ is greater than every $G_t$, since all their bottom leaves are zero, and also greater than each $C_h(n)$. For $a\in W_h$ write $J(a)=[S_h(a)]\in W_{h+1}$. This is greater than every $C_{h+1}(i)$.

In phase $s$ use the following leading entries of a word of level $h+2$.

- For $s<R$ use $[J(U_h),J(C_h(R-s))]$.
- For $s=R+t$ use $[J(G_t)]$.

After those entries append $C_{h+1}(i)$ for the positions $i$ of the one bits of an integer $z$, in decreasing order of $i$, starting the bit positions at zero. During this phase let $z$ count down from $2^{B_s}-1$ to zero. Every word is nonincreasing internally. The words strictly decrease lexicographically inside a phase by the first differing bit. They strictly decrease between phases by the leading entries. The first $R$ phases provide enough time for the width bound to grow before the Goodstein simulation starts.

A phase has $B_{s+1}$ terms. Its words have width at most $B_s+R+2$, accounting for the initial counter, the Goodstein word, successors, and the bits. Applying (5) gives a decreasing list in $P_{h+4}$ of bound at most $B_s+R+h+6$ in phase $s$.

## 7. Matching the first few time steps

Adding a singleton layer preserves strict total comparison. At a new height the empty set also strictly precedes every singleton **in the direction of descent**. Thus we can add $D$ initial terms for the price of $D$ levels. Start with the empty set, then the singleton of the empty set, and so on up to $D-1$ nested singletons, using the empty set at the appropriate lower height each time. Then wrap every object in the simulated list in $D$ singletons.

Take $D=3h+12$. In phase zero the first available time is $D+1\ge B_0+R+h+6$. In any phase $s>0$ the preceding phase alone contributed $B_s$ terms, so every bound also fits. The resulting decreasing list starts at time one with the required bound at each time, and its height is

$$
 h+4+D=4h+16=4m+24.
$$

By greedy domination in §1, the actual run lasts at least as long as any such finite simulation. If the run stops after $L$ terms, the Goodstein sequence must have reached zero by step $L$, or we could simulate a longer prefix than the run. This proves (2). All the simulation uses finite lists, primitive recursion and induction on natural numbers. Kirby and Paris's unprovability result for ordinary Goodstein termination [4] therefore supplies the lower bound.

## 8. Scope and references

The two-color path assertion is a version of adjacent Ramsey. It deliberately keeps only the two-end overlap from the earlier simplex construction. The use of the largest starting index as the required length is an additional design choice. The deterministic countdown is derived by eliminating those overlaps and then choosing a particular total order. The lower bound survives that choice. No step of the termination proof needs a large cardinal, and there is no claim of equivalence to the original infinite diagram or to the Wholeness Axiom.

1. Florian Pelupessy, [*Phase transition results for three Ramsey-like theorems*](https://arxiv.org/abs/1603.06695), §1.1, especially Theorems 1 and 2 for Friedman's finite adjacent Ramsey theorem and PA unprovability.
2. Florian Pelupessy, [*Reverse mathematics of the finite downwards closed subsets of N^k ordered by inclusion and adjacent Ramsey for fixed dimension*](https://arxiv.org/abs/1610.00878), §3, especially Theorem 15 and Lemma 21, for adjacent paths, coordinate drops and related principles.
3. Guy Moshkovitz and Asaf Shapira, [*Ramsey Theory, Integer Partitions and a New Proof of the Erdős–Szekeres Theorem*](https://arxiv.org/abs/1206.4001), on monochromatic monotone paths and iterated finite orders for fixed targets.
4. Michael Rathjen, [*Goodstein's theorem revisited*](https://arxiv.org/abs/1405.4484), and [*Proof Theory*, Appendix E](https://plato.stanford.edu/entries/proof-theory/appendix-e.html), for ordinary Goodstein sequences and the Kirby–Paris result.

The fixed two-coordinate reduction, the particular greedy rule and the explicit simulation are deductions in this note. The citations give their mathematical context.

### Running the example

The companion Python script uses only the standard library. It generates short prefixes without allocating a whole iterated powerset. For example, run `python face_countdown.py 1 16` or `python face_countdown.py 2 8`. The option `--test` compares the predecessor routine with exhaustive enumeration in small finite orders. Search limits in the script are computational safeguards, separate from the mathematical stopping condition.
