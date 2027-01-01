> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/dd-versus-laver-tables.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Can delayed deletion be separated from the Laver period principle?

Research note · December 24, 2026

**Status.** Neither direction needed to decide strictness has been established. I found a finite obstruction to labeling the original board by Laver rows. A revised test allowing enlargement of the board succeeds exhaustively through width nine. A PA proof of its generalization would give DD implying LT with the same minimum widths. I also found a construction in ordinary mathematics that handles arbitrarily many rounds of DD. The construction has no uniform bound on the width. Sections 1–3 are independent of the earlier proposed large-cardinal lower bound. Sections 4–5 give the finite-round construction and a quantitative condition for turning such a construction into a proof of DD.

## 1. Notation and the proposed reversal

A width-$s$ mask is represented by the increasing enumeration $a$ of its kept positions, numbered from zero. Missing values are $s$ and $a(s)=s$. Write $d(a)$ for its first moved position, or $s$ for the identity. A response $c$ to $(a,b)$ must satisfy

$$
ca=ab,\qquad d(c)=a(d(b)).
$$

Products are function composition with the right factor acting first. A board is complete if every ordered pair of its members has a response in it. DD says that for each $k$ some finite complete board has a starter $h$ with $d(h)=0$ and $h^k(0)<s$.

Use the classical Laver table of level $m$ with $N=2^m$ rows numbered $1,\ldots,N$, where $N$ represents zero. Write $i*j$ for its operation and $v$ for the truncated two-adic valuation, so $v(N)=m$. The corresponding mask is

$$
J_i(t)=v(i*2^t).
$$

Here and below a mask at level $m$ has end marker $m$. The facts we use are

$$
v(i*j)=J_i(v(j)),\qquad d(J_i)=v(i),\qquad
J_{i*j}J_i=J_iJ_j.
$$

These and compatibility under projection are standard Laver-table identities. See [Hu, §3.1](https://hexagonmath.org/pdf/2612.03816v1#page=7). In particular $J_i$ strictly raises every input from its critical point to just before the end marker. The analogous fact holds for every deletion mask by monotonicity and the first omission.

The classical family yields LT $\Rightarrow$ DD. Conversely, if $J_1^k(0)<m$ at some level for every $k$, then LT holds. Indeed at least $k$ inputs of $J_1$ have visible outputs, so its row period is at least $2^k$. Projection gives the converse by successively making the next output visible. These arguments are finitary and formalizable in PA.

### A seemingly permissive way to label a board

Try to attach Laver row numbers to masks. Allow arbitrarily many masks per number and arbitrarily many numbers per mask. Only use a subboard if desired. Require a relation $R$ of pairs $(i,a)$ satisfying

1. $(1,h)\in R$.
2. For every $(i,a),(j,b)\in R$, **some** DD response $c$ to $(a,b)$ has $(i*j,c)\in R$.
3. The only mask allowed at tag $N$ is the identity.

We ask for no agreement of different choices, no comparison to the actual classical masks, and no left-distributive operation on the visible masks. The last condition just prevents a mask from still doing something once the row number reaches zero.

## 2. Rigidity of the labels

**Lemma.** Write $B'$ for the masks occurring in $R$. Compress their action to the ordered set of their first moved positions, including the end marker. Then the resulting family is precisely the family of all classical Laver masks at some level $r\le m$. The starter becomes classical row 1 and its survival time is unchanged.

**Proof.** All tags occur, since multiplying on the right by 1 gives the next row cyclically. Consider any two tagged masks $(i,a),(j,b)$ with $v(i)\le v(j)$. I claim $d(a)\le d(b)$. Otherwise $a$ fixes $d(b)<s$. Starting with $(j,b)$, repeatedly answer with $(i,a)$ on the left. The first moved position on the board remains $d(b)$, while the valuation in the table evolves by $J_i$ and therefore reaches $m$ within $m$ steps. This contradicts condition 3.

Consequently there is a nondecreasing function $\phi$ with

$$
d(a)=\phi(v(i))\quad ((i,a)\in R),\qquad
\phi(0)=0,\quad \phi(m)=s.
$$

For an arbitrary $q$ take a tag $j$ of valuation $q$. The first moved position of an answer to $(i,a),(j,b)$ gives the exact equation

$$
a(\phi(q))=\phi(J_i(q)).
$$

If $q<q'$ and $\phi(q)=\phi(q')<s$, take a tag of valuation $q'$. Its action fixes $\phi(q)$ by the equation and moves $\phi(q')$ by definition. This is impossible. Hence for the first $r$ with $\phi(r)=s$ we have

$$
0=\phi(0)<\cdots<\phi(r)=s.
$$

The equation on this chain is exactly the level-$r$ projection of the Laver action. Every row occurs, and iteration of the starter agrees up to and including saturation. This proves the lemma.

In particular the existence of arbitrarily long surviving boards admitting these labels is equivalent to LT over PA. The lemma explains why allowing many representatives does so little here. The critical points recover the order of the classical levels automatically.

## 3. A nine-bit obstruction at every possible table level

Use mask integers with bit zero at the **left** of the displayed string. The complete list of 116 integers is in the accompanying checker. It is a subfamily of the 141 distinct classical actions at level nine. The starter is $278$, or 011010001, keeping $(1,2,4,8)$.

Here are finite facts verified by the checker without a SAT solver.

- The 116 masks are closed under ordinary composition and every ordered pair has a DD answer among them.
- Starting with the starter and adding only answers which are unique **within these 116 masks**, the successive family sizes are $1,2,4,10,28,63,116$. Thus every complete subboard containing the starter is the whole board.
- Every position from 0 to 9 occurs as a first moved position, counting the identity.
- The only response to the starter paired with itself is mask 21, keeping $(0,2,4)$. Classical row 2 at level nine is mask 85, keeping $(0,2,4,6)$.

**Conclusion.** No labeling as in §1 exists at **any** level. The labeled subboard would have to be the entire 116-mask board. By §2 it would compress to level nine, since all ten positions occur. There is no compression left to do. Its tag 2 would have to keep position 6 as well, a contradiction. Equivalently the required family has 141 distinct actions and this one has only 116.

This obstruction even survives closing the board under composition. It does not survive adjoining all the missing classical actions.

### Exhaustive small cases

The optional SAT survey introduces a variable for each mask. For each ordered pair it imposes the clause saying that at least one answer is present if both inputs are. An inclusion-minimal board is found by repeatedly blocking the current board and all its supersets, while restricting the next search to its subsets. After reaching a minimal board the search resumes without the subset restriction. The blocks retain every other minimal board.

| Width | Possible starters with first bit 0 | Minimal boards counted with starter distinguished |
|---|---:|---:|
| 1 | 1 | 1 |
| 2 | 2 | 2 |
| 3 | 4 | 4 |
| 4 | 7 | 7 |
| 5 | 14 | 16 |
| 6 | 26 | 34 |
| 7 | 49 | 83 |
| 8 | 91 | 233 |
| 9 | 174 | Not enumerated |

For every one of the 380 minimal cases through width eight, compression to first moved positions gives exactly the classical mask family with its usual starter. This is a check of the projected actions. The proof of §2 uses only the necessary direction. At width nine the 116-mask example breaks this pattern.

For width nine and starter 278 I also asked separately for each of the 512 masks whether it can occur on **any** complete board with that starter. The union is exactly the 141 classical actions. Since those form a complete board, they give a unique largest completion for this starter. This computation is a solver result, distinct from the direct finite verification of the obstruction.

### What happens after allowing enlargement?

Here is a more promising finite conjecture.

> Every inclusion-maximal complete board containing a starter admits a labeling as in §1 on some subboard containing that starter. This should hold separately for each possible starter.

Equivalently, given any complete board and starter, we may add compatible masks at the same width and then select a labeled subboard containing the original starter. Every board is contained in a maximal one by finiteness. For the converse, apply the enlargement statement to a maximal board.

I checked the conjecture for **every width through nine**. The following are counts from the optional enlargement survey. Maximal boards without any starter are immaterial.

| Width | Maximal boards with a starter | Board and starter pairs checked |
|---|---:|---:|
| 1 | 1 | 1 |
| 2 | 1 | 2 |
| 3 | 1 | 4 |
| 4 | 2 | 13 |
| 5 | 3 | 37 |
| 6 | 10 | 194 |
| 7 | 34 | 1,120 |
| 8 | 179 | 9,671 |
| 9 | 1,259 | 109,884 |

The maximal-board search blocks each board together with its subsets and looks for a strict superset before accepting maximality. For a starter in a maximal board, the code tries candidate chains of first moved positions. It restricts each tag to masks inducing its prescribed action on the candidate chain, then searches for a relation satisfying §1. Whenever a pair lacks an answer it adds the clause requiring one and retries. It checks every ordered pair of a proposed positive certificate. A certificate can be reused for the same starter whenever its masks are all present. The computation uses python-sat with Glucose, without separately certified proofs of exhaustive enumeration.

There is a concrete consequence that would make the general conjecture stronger than the desired abstract implication. Define $w(k)$ to be the least DD width for $k$ passes and $l(k)$ the least classical level at which the row-1 **mask** survives $k$ passes. If the conjecture holds, a successful board of width $s$ yields a level $r\le s$ with the same survival by §2. Conversely the classical actions at level $r$ are themselves a board. Thus the conjecture predicts

$$
w(k)=l(k)
$$

whenever either side exists. A single board beating the classical width would disprove this stronger prediction. Even that would leave open whether DD implies LT over PA. The data through nine are limited evidence about growth. They cover no starter surviving four passes.

The implication for the research program is quite specific. A proof that tries to label any given successful board, even after passing to a smaller board or taking its composition closure, cannot work. A proof that enlarges the board, changes the starter, or bounds survival time by some other argument remains possible.


## 4. The upper-bound direction. An exact finite-round construction

Let $D(k,t)$ require a starter surviving $k$ passes and nested finite families

$$
F_0=\{h\}\subseteq F_1\subseteq\cdots\subseteq F_t
$$

at one width, such that every pair in $F_i$ has an answer in $F_{i+1}$ for $i<t$. All equations hold on the entire finite list. Elements from different earlier rounds may be used together. Only the final round is excused from answering its own new challenges.

**Proposition.** Ordinary ZFC proves $D(k,t)$ for every $k,t$.

Here is a direct construction. Its point is to distinguish the difficulty of transporting any finite number of times from the difficulty of getting a finite family closed under all transports.

### Increasing maps on a dense order

Work on $Q=\mathbb Q_{\ge0}$. Use strictly increasing maps $A:Q\to Q$ with a rational critical point $\alpha$. They fix $x<\alpha$ and satisfy $A(x)>x$ for $x\ge\alpha$. Impose three extra properties.

1. For each $y$, there is a least $x$ such that $y\le A(x)$. Call it $\pi_A(y)$. Thus $\pi_A$ is a nondecreasing surjection with convex fibers $I_x$ of maximum $A(x)$.
2. For $x>\alpha$ the fiber $I_x$ has no least point.
3. On the moved part of each bounded interval, $A(x)-x$ has a positive uniform lower bound. Bounds can depend on the map and the interval.

The first two conditions provide space for each new transport. The third ensures that finitely many such maps generate only finitely many points below any fixed threshold when starting at 0.

For a starter, partition each rational interval $(n,n+1]$ into ordered convex blocks indexed by the rationals $x\in(n-1,n]$ for $n\ge1$, each block having no least point and having a greatest point. This is possible by the isomorphism theorem for countable dense orders with specified endpoints. The lexicographic sum of copies of $(0,1]\cap Q$ over the index interval is countable, dense, has no first point and has a last point. Use $[0,1]\cap Q$ as the single block for 0. Send each index to the maximum of its block.

This has critical point 0 and sends each nonnegative integer $n$ to $n+1$. For $n-1<x\le n-\tfrac12$ the displacement exceeds $\tfrac12$, and on the other half it exceeds or equals $A(n-\tfrac12)-n>0$. This proves the required bounds.

### Transport without a coherent choice

Suppose $A,B$ have the three properties, and put $\beta=d(B)$ and $u=A(\beta)$. We construct $D$ with $DA=AB$ and $d(D)=u$. Set

$$
D(y)=y\quad(y<u),\qquad D(u)=A(B(\beta)).
$$

For every $x>\beta$ consider two convex blocks

$$
I_x=\pi_A^{-1}(\{x\}),\qquad
J_x=(\pi_B\circ\pi_A)^{-1}(\{x\}).
$$

The $I_x$ partition $(u,\infty)\cap Q$, and the $J_x$ partition $(A(B(\beta)),\infty)\cap Q$. Their maxima are respectively $A(x)$ and $A(B(x))$. Each $J_x$ has no least point since the corresponding fiber of $\pi_B$ has none and $\pi_A$ is surjective.

Partition $J_x$ into ordered convex subblocks indexed by $y\in I_x$, each with no least and a greatest point. Again this follows by taking the lexicographic sum of copies of $(0,1]\cap Q$ indexed by $I_x$. This works even when $I_x$ has a least point or is a singleton. Put $D(y)$ equal to the maximum of its subblock. The map is strictly increasing. Its value at $A(x)$ is $A(B(x))$, as desired. For $x<\beta$ the identity portion gives the equation, and the boundary case holds by definition.

The new subblocks are exactly the fibers of $\pi_D$ above $u$. The fiber at $u$ is $[u,D(u)]\cap Q$, with singletons below. This verifies the first two properties for $D$ once its positive displacement is checked.

To check displacement, fix a rational bound $R$ and consider $u<y\le R$, with $x=\pi_A(y)>\beta$. We have $x\le y$. Let $\delta>0$ be a rational lower bound on the displacement of $B$ on $[\beta,R]\cap Q$. Pick $\max(\beta,x-\delta/2)<w<x$. Since $D(y)\in J_x$ and $w<x$,

$$
D(y)> A(B(w)) > A(x+\delta/2),\qquad y\le A(x).
$$

The positive differences $A(x+\delta/2)-A(x)$ are uniformly bounded below for $0\le x\le R$. Indeed each interval $[x,x+\delta/2]$ contains a full grid interval of mesh $\delta/4$ and there are only finitely many grid intervals to consider. Take the minimum of the corresponding positive increments of $A$. The displacement at $u$ is positive as well. This proves the third property and the asserted critical point.

### Returning to finite masks

Iterate the construction for $t$ rounds, picking one answer for each pair in the preceding family. This gives a finite family of rational maps. Fix a rational cutoff $R>h^k(0)$. Starting at 0, close under all the maps while discarding results at least $R$. This produces a **finite** set $X$. There is a common positive lower bound on all nontrivial moves below $R$ by finiteness and property 3. Delete idle steps from any path. Its length below $R$ is now bounded, and there are only finitely many words of bounded length.

All critical points below $R$ of maps introduced in these rounds belong to $X$. The starter begins at 0, and each new critical point is an earlier map applied to an earlier critical point. Rank $X$ in increasing order and use a common end marker for values at least $R$. The maps restrict to masks, their compositions survive truncation because no map decreases a value, and the first moved positions obey the required equation. The starter survives $k$ times. This proves $D(k,t)$.

The different finite rounds can even come from one sequence of nested families of rational maps. What can depend on $t$ is the size of $X$. A construction with no control on that dependence does not establish DD.


## 5. How much uniformity would suffice?

There is a useful finite threshold which only counts **first moved positions**. It can be much smaller than the number of positions on which the maps operate.

Consider a $t$-round system on masks or a $t$-round rational system as above. Truncate above the last required starter value, at any cutoff strictly greater than it. Write $C_i$ for the first moved positions below the cutoff of the maps in $F_i$, and $q=|C_t|$. Discard all larger values to the end marker. Then

$$
t\ \ge\ 2^{q+1}-2\quad\Longrightarrow\quad
\text{there is a complete DD board at width at most }q
\text{ surviving }k\text{ passes}.
$$

To see this, every map in $F_i$ sends $C_i$ into $C_{i+1}$ or the end marker, by the first-move equation. Consider a run of $p$ consecutive stages with the same first-move set $C$, of size $b$. At the first $p-1$ stages the maps restrict to actual masks on $C$, by the preceding observation. The families of such masks are nested and nonempty. If two consecutive restricted families are equal, the earlier one is complete. The equations persist under restriction, including the critical-point equation. Moreover $0\in C$, and the restricted starter has the required orbit, since all its visible steps stay in $C$.

Without a complete board this gives $p-1\le 2^b$. A slightly sharper count uses the fact that **the first stage at which a new point appears cannot have all its masks equal on $C$** whenever $b>1$. There must be at least $b$ different restricted masks from the $b$ distinct first moves. Thus if $p\ge2$,

$$
p\le 2^b-b+2.
$$

There is at most one run per size $b$, because the sets are nested. For $q\ge3$, summing the last estimate gives at most $2^{q+1}-2$ stages, since $\sum_{b=1}^q(2-b)\le0$. There are $t+1$ stages, so the threshold suffices.

For $q=1,2$ one can use a direct argument. From stage zero onward the starter forces its first $i+1$ orbit points, as long as visible, into $C_i$. For $t\ge q$ we therefore have $k<q$. At $q=1$ the two masks of width one form a complete board for $k=0$. At $q=2$ all four masks of width two form a complete board for $k\le1$ (use the starter keeping just position 1). This finishes the count.

Consequently DD is equivalent to obtaining for every $k$ **one** sufficiently deep tower with sufficiently few distinct first moves, in the numerical sense above. In the converse direction just repeat a complete board for as long as needed after the initial stage. For rational systems the displayed threshold is a sufficient condition. This count has no large-cardinal content by itself. The missing upper-bound argument would have to force the numerical inequality, or some other way to stabilize.

### Why a single ultrapower argument has not supplied it

For an elementary embedding $j:V\to M$, applying $j$ to a set function $b$ gives $j(b)(j(x))=j(b(x))$. At a finite set of marked arguments this is exactly the desired copying rule. The issue is that after adding the answer one needs its values on every marked position in order to use it as the next challenger. Newly introduced values also become arguments of older masks. The calculation on $j$'s range supplies no upper bound on how often that enlargement must repeat. Section 4 shows how much of the local problem can be solved with no ultrafilter at all.

## 6. What would decide strictness?

Let the base be PA, with implications interpreted there. We already have LT implying DD. To establish strictness it would suffice to find an effectively axiomatized theory $S$ interpreting PA and proving DD, with LT implying $\mathrm{Con}(S)$ in PA, and with $S$ consistent. In that case a PA proof of DD implying LT would yield an $S$-proof of its own consistency. The upper-bound target is a genuinely weaker such $S$, for example a suitably calibrated large-cardinal theory. In this argument the arithmetic interpretation and proof translations must be compatible with the formalized consistency statements.

In the other direction, it would suffice to prove that for each $k$ any board witnessing $k$ passes can be replaced by a board admitting the labels of §1 and still witnessing $k$ passes. The width-nine example forces some freedom in how that replacement works. It leaves open even the narrower question of whether one can always enlarge the original board at the same width and label a suitable subboard containing the starter.

No claim that the two principles differ in strength follows from the finite counterexample. No claim that DD follows from measurability follows from finite-round solvability.


## Reproducing the calculations

Use Python 3.10 or newer. The core check has no dependencies. For the two exhaustive options I used python-sat 1.9.dev27.

```bash
python3 check-dd-completion.py
python3 -m pip install python-sat
python3 check-dd-completion.py --survey
python3 check-dd-completion.py --expand 9
```

The counterexample check, preliminary surveys and the two general proofs are separate. The program does not verify the infinite or formal-arithmetic arguments.
