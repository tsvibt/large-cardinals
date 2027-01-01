> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/folds-zfc.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# The fold game has exactly the strength of total superexponentiation

26 December 2026 · Large cardinals project · Proof draft

**Decision — redirect.** The full game from §2 of *Two copies inside the gaps of a monotone map* (woodin-folds.md) has a direct finite strategy. Even the weak game forces towers of exponentials. With explicit finite tree witnesses the two statements have the same strength over elementary arithmetic.

Write $E_0(x)=x$ and $E_{j+1}(x)=2^{E_j(x)}$. Let $\mathrm{SE}$ assert that for each $n$ there is a coded list of the successive values through $E_n(1)$. The claim is

$$
\mathsf{EA}\ \vdash\quad
(\mathcal D\leftrightarrow\mathcal D_0)\ \land\
(\mathcal D_0\leftrightarrow\mathrm{SE}).
$$

In particular PA proves both games and EA proves neither. These are assertions about the games themselves. No consistency or soundness interpretation is involved. The proof below is mathematical, with the bounded arithmetic details in §7. It has not been machine formalized.

The lower bound comes from activating new letters as future challenges. The upper bound rests on two freedoms. We can make every red map idempotent, and we can put an extra point just before any troublesome fixed point. These choices work simultaneously through arbitrarily many rounds.

## 1. The precise game

A fold on a finite chain with bottom $0$ is a nondecreasing map $F$ with $F(x)\le x$. A board $X$ on such a chain has marks $0<r<b$ and a set of active letters. Each active $z>r$ has a red fold $R_z$, and each active $z>b$ has a blue fold $B_z$. A row with index $z$ and corresponding mark $c$ must equal $\min(x,c)$ for $x\le z$. A short red row, meaning $r<z<b$, fixes $b$. We call all remaining red rows long. An extension preserves old letters, marks, order, activations and all existing row values at old inputs.

For $n\ge1$ the keeper chooses a board with
$$
r<u<b=t_0<t_1<\cdots<t_n,\qquad R_{t_i}(t_{i+1})>r\quad(i<n),
$$
where $u,t_0,\ldots,t_n$ are active. Initially the strict upper bound $a$ lies above the board. A challenge is either a red row at $r<t<a$ or a blue row at $b<t<a$ with an active $b\le v<t$ satisfying $R_v(t)>r$. Only active rows may be chosen. Let $p$ be the chosen fold and $c$ its mark.

The keeper extends $X$ to $U$ and gives a board $Y$ containing $U$ in order with the same bottom. An increasing injection $e:U\to Y$ fixes letters below $c$, sends top to top and satisfies $t<h=e(c)\in U$. The new marks and bound are $e(r),e(b),e(t)$. Activate $X\cup e[X]$, both $z,e(z)$ for each row in $U$, and all named points $h,s,d_x,l_x,e(d_x)$ when applicable. Additional activations are allowed. Auxiliary inputs must be active after the next move.

Define $q(y)=\min\{x:y\le e(x)\}$. Require $q|_U=p$. With $\bar F$ the corresponding row at the transported index, require for every row in $U$
$$
\bar F e=eF,\qquad q\bar F=Fq.
$$
For each nonempty family of rows from $X$ and each $x\in X$, the first common fixed point strictly above $x$ must exist in $U$, and its image must be the first such point above $e(x)$ for the transported family in $Y$.

Blue moves have two further requirements.

1. Activate $s$ in $U$ with $t<s<h$. Every red row of $U$ indexed below $s$ fixes $s$ and is retained in $Y$ at its original index on inputs in $U$ through $s$. Require $R_s(h)=r$ in $U$. The row at $s$ in $Y$ fixes $h$.
2. For $I=X_{<b}$ give increasing lists $d_x,l_x$ in $U$ with
   $$
   v<d_x<t,\qquad e(v)<l_x<e(d_x)\in U,\qquad p(l_x)=d_x .
   $$
   For every word $W$ in the short red rows of $X$, including the identity, and $x,z\in I$, require
   $$
   W(z)\le x\iff W(d_z)\le d_x\iff\bar W(l_z)\le l_x .
   $$

Continue on $Y$. A win is a finite tree answering every possible challenge and ending only where none remains. The assertion for all $n$ is $\mathcal D$. The version $\mathcal D_0$ drops the second commutation equation and the common fixed-point test. In particular it keeps $q|_U=p$.

## 2. The forced tower

In either game write $m=|X_{<b}|$ at a position. Every blue move gives $m'\ge2m$. Indeed, all the old letters below $b$ and the $m$ chosen $d_x$ lie below $h$, the next blue mark. Here and below a $d_x$ may coincide with an old letter above $b$. It cannot coincide with an old letter below $b$.

Every blue move also gives $2m$ distinct active targets between $e(v)$ and $e(t)$, namely the $l_x$ and $e(d_x)$. For $x<z$, the quotient gives $e(d_x)<l_z$ because $q(l_z)=d_z>d_x$.

**Play a whole batch before lowering the trigger.** Always use the same notation for transported original letters. Start with $C_n=\{t_n\}$. At stage $k$, where $k$ runs from $n$ down to $1$, we have a batch $C_k$ of $L_k$ eligible blue targets with trigger $t_{k-1}$. Spend the whole batch in decreasing order, transporting that trigger and the remaining targets after each move. They stay active, the endpoint equation preserves the strict red inequality, and the descending order keeps the remaining letters below the new bound.

Keep just the $2m$ targets from the **last** reply, where $m$ is measured immediately before it. These form $C_{k-1}$. For $k>1$ each lies above the new $t_{k-1}$. Monotonicity and $R_{t_{k-2}}(t_{k-1})>r$ therefore give the next common trigger $t_{k-2}$. This proves the induction, including the case where the new targets are far below the previous bound.

If stage $k$ starts with $m_*$ letters below the blue mark, then
$$
L_{k-1}\ \ge\ 2m_*2^{L_k-1}=m_*2^{L_k}\ \ge\ 3\cdot 2^{L_k}.
$$
Thus a single board has at least $E_n(1)$ letters. The argument uses no word tests, no common fixed points and no commutation on skipped points. Even just the $e(d_x)$ suffice for the weaker recurrence $L_{k-1}\ge 3\cdot2^{L_k-1}$.

A slightly sharper estimate uses the first challenge $v=t_{n-1},t=t_n$. All $t_0,\ldots,t_n$ and $s$ lie below $h$, disjoint from the old lower letters and the $d_x$ because the latter lie strictly between the last two original targets. Hence $m'\ge n+8$ and $L_{n-1}\ge6$. For $n\ge2$ this gives
$$
L_0\ \ge\ E_{n-2}\big(64(n+8)\big).
$$
Every decreasing subsequence of the final batch ending in its least member can be played as red challenges, transporting the remaining letters each time. The $2^{L_0-1}$ histories are pairwise incompatible, so an explicit winning tree has at least that many leaves.

## 3. A finite lifting lemma

Let $p$ be any fold on $U$. List its fibres $p^{-1}(x)$ in increasing order of $x$. Keep every member of each fibre in its original order, inserting one new point for each empty fibre. The result is $Y$ containing $U$ in order. Let $e(x)$ be the last point of block $x$, and $q$ its block map. Then $q|_U=p$, and $e$ sends top to top.

For every fold $F$ of $U$ put
$$
L(F)(y)=\min\{y,e(F(q(y)))\}.
$$
On a block indexed by a fixed point of $F$ this is the identity. On any other block it is constant at the endpoint of an earlier block. This proves both commutation equations, and $L(F)$ is a fold. In fact
$$
 L(F)L(G)=L(FG)
$$
by taking the minimum of $y,e(G(q(y))),e(FG(q(y)))$ and using $FG\le G$. Evaluation on endpoints gives faithfulness. In particular red idempotence survives the lift. For a row with mark $c_F$ and index $z$, the formula equals $\min(y,e(c_F))$ through $e(z)$.

**Simultaneous fixed-point criterion.** Suppose the old family has a common fixed point above the top of $X\subseteq U$, and $0\in X$. For every split block $x$ let $\mathcal A_x$ consist of all rows from $X$ fixing $x$ in $U$. For any lifts obeying the two equations, the first-common-fixed-point tests hold exactly when, for every split $x$ with $\mathcal A_x\ne\varnothing$ and some original letter below $x$, there is a common fixed point of $\mathcal A_x$ in
$$
(\max(X_{<x}),x).
$$

For necessity, every transported row from $\mathcal A_x$ preserves the block, hence fixes its least point by regressiveness. If no earlier common fixed point intervenes, the least point beats the required endpoint. For sufficiency, a first common fixed point above an original input must lie at a singleton block, since an intervening point for the maximal family also works for every subfamily. A putative earlier fixed point in $Y$ would project to one in $U$ by the quotient equation. The endpoint equation supplies the promised fixed point.

The construction will put a fresh predecessor immediately before each relevant $x$, fixed by every row fixing $x$. The predecessor can be inserted because the tests start only at letters in $X$.

## 4. Strategy invariant

Take the initial board to consist of $0,r,u,b,t_1,\ldots,t_n$, fully active. Let every red row clamp to its mark through its own index and be the identity thereafter. Every blue row is $\min(x,b)$. Start with an empty terminal segment, called the tail. At each step append one new top to the tail, fixed by every existing row. This guarantees simultaneous fixed points above the old board. All other insertions into $U$ take place before the tail.

Always activate every point of $Y$. Record $K_i=t_i$ for $1\le i\le n$ and transport these letters by $e$. Partition the points from $b$ up to the tail into $n+1$ consecutive zones starting at $b,K_1,\ldots,K_n$. Call $(r,b)$ zone $-1$. The bound $a$ is at or below the beginning of the tail. For the empty tail this simply means the initial bound is above $X$.

Keep the following invariant.

* All red rows are idempotent. Rows indexed before the tail fix the tail.
* A blue row indexed below $a$ is constant $b$ from $b$ up to the tail.
* Every short red row fixes every $K_i<a$. Consequently it maps points of $[b,a)$ into their own zones.
* On $[b,a)$ each red row indexed at $b\le z<a$ is either constant $r$, or takes value $r$ on its own and earlier zones and acts identically on every later zone.

All four clauses hold at the start. Constraints restricted to the playable prefix do no work beyond the current bound. In both moves the chosen $p$ fixes the tail and has no values there from earlier inputs. Its tail blocks are singletons, so the new tail is exactly the old one with the appended top.

### Red reply

Take $p=R_t$. If its last input with value $r$ is already above $t$, let that input be $h$. Otherwise insert $h$ immediately after $t$, before the tail, with $p(h)=r$. For each other red row $F$ put $F(h)=\min(h,F(y))$ for the next previously present point $y$. This is monotone and idempotent. It either fixes $h$ or sends it to an old fixed point. For every blue row set $B_z(h)=\min(h,b)$. This works because an index below $a$ obeys the constant rule, and any other index lies above $t$ and hence above the inserted point. If $t<b$, the condition $p(b)=b$ ensures $h<b$.

For each nonsingleton fibre of $p$ over $x$, insert a fresh immediate predecessor $g_x$ of $x$ and extend all rows by
$$
F(g_x)=\min(g_x,F(x)).
$$
This respects the board rules and preserves red idempotence. Indeed the new value is either $g_x$ or the old fixed value $F(x)$ for an idempotent $F$. Since $p$ is idempotent, every output $x$ of $p$ is fixed by $p$. Thus $p(g_x)=g_x$, a singleton fibre. The predecessor satisfies §3 for the original split. Such $x$ is either $r$ or above $t$, since $p$ fixes everything below $r$ with no other preimages there and takes value $r$ on $[r,t]$.

Use the lift of §3. It fixes inputs below $r$ under $e$, with $e(r)=h$. The key equality is
$$
Y\cap(e(r),e(t)] = e[X\cap(r,t]] .
$$
There are no inserted inputs in $(r,t]$, and idempotence prevents $p$ from having any output there. Every corresponding block is a fresh singleton. The playable interval is therefore an exact endpoint copy through the new bound. This transfers the red zone rules. A transported blue row below the bound still has value $e(b)$ from $e(b)$ up to the tail, by the lift formula. If $t<b$ all future challenges are short red.

### Blue reply

Here $p=B_t$. The trigger inequality forces the zone of $v$ to lie strictly before the zone of $t$. Let $K$ be the first zone start above $v$, so $K\le t$. Insert pairs
$$
w_x<d_x\qquad (x\in I=X_{<b})
$$
in increasing order of $x$, immediately before $K$ and above every old point of the zone of $v$. Also insert a predecessor of $b$ by the rule for $g_x$ above, taking $x=b$. This predecessor is fixed by all blue and short red rows.

On the pairs prescribe, for each short red row $F$,
$$
F(w_x)=F(d_x)=w_{F(x)}.
$$
This is regressive, monotone within the block and idempotent. The old inputs below the new block have values below it, and $F(K)=K$ gives monotonicity at the other end. Long reds indexed below $a$ continue their zone rule on the pairs. Remaining long reds have indices above the pairs and take value $r$ there. Every blue row takes value $b$ there, by the constant rule or by its index.

Above all old points before the tail and still before the tail, insert
$$
s<h<l_{x_0}<k_{x_0}<l_{x_1}<k_{x_1}<\cdots
$$
with $x_i$ enumerating $I$ in order. Old red rows indexed before the tail fix all these letters. This extension works because they fix the tail. Tail-indexed red rows take value $r$ here. Every unchosen blue row repeats its value at the last old point before the tail. For the chosen row take
$$
p(s)=p(h)=b,\qquad p(l_x)=p(k_x)=d_x.
$$
Activate $s$ in $U$ with both its rows clamped to their respective marks through the whole part before the tail, and identity on the tail. In particular $R_s(h)=r$. No further activations in $U$ are needed.

The only split blocks are over $b$ and the $d_x$. The new predecessor protects $b$. A short red sends $d_x$ strictly below itself and every blue sends it to $b$. A long red fixing $d_x$ also fixes $w_x$ by its zone rule. Thus $w_x$ protects $d_x$ for every family from $X$. Section 3 applies.

Build $Y$ by the fibre construction. It has $e(b)=h$, $e(d_x)=k_x$ and $e(v)<l_x<k_x$. Through $h$ no new points were required, since $p$ fixes everything below $b$ and clamps $[b,h]$ to $b$. Use the canonical lift with one modification.

* For each transported short red $F$, which still has its original index, use $F$ itself through $s$ and the canonical lift thereafter. On $[b,s]$ it preserves the block of $b$ because $F(b)=b$ and $F(s)=s$. The endpoint $h$ is fixed. On this interval the quotient equation reads $b=b$. All other blocks retain the two equations. The row remains monotone and idempotent.
* For an original red index $b\le z<s$ present in $U$, assign the row at $z$ in $Y$ its old action through $s$ and the identity thereafter. These are now short red indices. None can be the transported index of another row since $e$ fixes everything below $b$ and $e(b)=h>s$. This handles all the remaining retention requirements. The new row at the original index $s$ clamps through $s$ and fixes everything later, including $h$.

For every nonempty word $W$ in the old short red rows we have
$$
W(d_z)=w_{W(z)},\qquad \bar W(l_z)=e(w_{W(z)}).
$$
The first formula is immediate by induction. For the second, the innermost factor $F$ sends $l_z$ by the canonical formula to $e(w_{F(z)})$ since $w_{F(z)}<d_z=q(l_z)$. Subsequent factors act on endpoints. As $w_i\le d_x$ and $e(w_i)\le l_x$ each hold exactly when $i\le x$, both word comparisons follow. The identity word uses just increasing order.

For the next position, retain the zone starts by transporting them. From $e(b)$ up to the new bound, every point is an endpoint except the $l_x$. These extra points lie in the transported zone of $v$, as do $e(w_x)$ and $e(d_x)$. On this interval a transported long red with index below the bound has the old zone rule. On a split pair it either acts as the identity on both points or sends both to $r$, by the lift formula. Transported short reds fix all transported zone starts below the bound. Newly short rows just assigned also fix them because they are above $h$. The chosen blue row is now indexed at the bound, and every transported blue row below it is still constant from $h$ up to the tail.

### Completing either reply

Activate all points of $Y$. For unassigned rows use the following defaults, using the new marks.

* Short red rows clamp through their own index, then act identically.
* Long red and blue rows indexed before the tail clamp to their mark throughout the part before the tail, then act identically.
* Tail-indexed rows clamp through their index and fix later points.

These rows satisfy the invariant and all board rules. If a transported row is short, its value at the new blue mark also follows from the endpoint equation. The construction answers every legal challenge and reactivates even the auxiliary points immediately.

## 5. Termination and the upper tower

The **zone of a challenge** is the zone of $t$, including $-1$ for $t<b$. The playable points are $r<x<a$. After a move in zone $j$ there are no playable points in higher zones and there are strictly fewer in zone $j$. For red this is the exact endpoint copy proved above, with $e(t)$ excluded. For blue all extra playable points are below $e(b)$ or in the earlier zone of $v$. More precisely, the only playable points above $e(b)$ outside $e[X]$ are $e(w_x),e(d_x),l_x$. Copies of $s,h,l_x,k_x$ under $e$ are beyond the bound.

So each play has at most $n+2$ consecutive phases of constant challenge zone. A phase starting with board size $M$ has length at most $M$. This gives a direct numerical bound, stronger than the bare assertion of lexicographic descent.

One red move uses $|U|\le2(M+2)$ and one blue move uses $|U|=M+4|I|+4$. The next board has at most $2|U|$ points. Thus a move increases size by a factor at most 16. If a phase begins at size $M$ and ends at size $M'$, then
$$
8M'\le 8M16^M\le 2^{8M}.
$$
An upper bound for every board on every play of this strategy is consequently
$$
E_{n+2}\big(8(n+4)\big).
$$
Finite branching and this uniform depth bound give an explicit finite winning tree. This already proves the full principle in PA.

## 6. One example and the computation

Start with $X=(0,1,2,3,4)$, marks $1,3$, and choose blue with $v=3,t=4$. Number each successive chain separately from zero. In $U$ the original points have positions $(0,1,2,4,11)$. There are 21 points. The guard is at 3 and
$$
(w_x)=(5,7,9),\quad (d_x)=(6,8,10),\quad
s=12,\quad h=13,\quad (l_x)=(14,16,18),\quad (k_x)=(15,17,19).
$$
The new top is 20. For example, $R_2$ takes the three $d$ points to $(5,7,7)$, and its lift takes the three $l$ points to the corresponding endpoints. In $Y$ there are 33 points. The blue mark is 13 and the bound is 23. The $l$ points now have positions $(15,18,21)$, and the $e(d)$ points have positions $(16,19,22)$. Every remaining challenge is red.

Run **python3 check-folds-zfc.py** with assertions enabled. The program constructs each extension with explicit inclusions, recomputes the quotient from the endpoint list, checks both commutation equations and all board rules, and verifies the zone decrease. It checks simultaneous fixed points by considering the maximal family that fixes each possible early point. This covers all subfamilies by the argument of §3. To verify all words it closes the reachable triples of images of each starting letter and compares their threshold positions.

The run checked 522 red and 87 blue replies. It covered every sequence of challenges against this strategy through depth 3 at $n=1$ and depth 2 at $n=2,3$, a full descending red replay of the first batch, repeated use of a common blue trigger, and seeded sample plays. The repeated blue sequence from $n=2$ gave board sizes $6,35,158,703$. These checks test the construction. The unbounded assertion follows from the proof.

## 7. What is formalizable in elementary arithmetic

Use $\mathsf{EA}=I\Delta_0(\exp)$ with base-two exponentiation $x\mapsto2^x$ and ordinary explicit finite arrays. For each instance the witness lists the initial board, the tree with one child per legal challenge, and all extension and lift data on its edges. Relabel chains by integers and include order-preserving inclusions. Compressed instructions for generating a tree would define a different witness convention.

All verification is bounded with exponentiation. For example, the three simultaneous evaluations of a word at one start give at most $N^3$ states if $N$ bounds the three chain sizes. Each reachable state has a simple path from the start, so searching words of length at most $N^3$ suffices. Enumeration of the fixed families has an elementary bound as well.

**Lower direction.** Given a winning tree, follow §2 using bounded search among the listed children. There are at most as many moves as nodes. At each step the ordered batch and images of original letters are arrays bounded in length and entries by the explicit witness size. Histories of such arrays have an elementary bound in that size. Bounded induction verifies the descending batches and their recurrence. To avoid presupposing tower totality, compute $n$ iterates starting at 1, capping each result at $N+1$ for $N$ the largest board size. Bounded induction compares the $i$th iterate with $L_{n-i}\le N$, so the cap is never reached. A list of the uncapped values has now been produced. This proves $\mathcal D_0\Rightarrow\mathrm{SE}$ in EA.

**Upper direction.** Given SE, take one coded tower from 1 of height $8(n+4)+n+2$. At height $8(n+4)$ its value already dominates $8(n+4)$. Each successive entry bounds eight times the size after one more phase by §5, including any partial phase. Using this list as a parameter makes the phase induction bounded. If $B$ is its last entry, depth is at most $(n+2)B$ and branching at most $B^2+B$. A complete tree of that depth and branching, with unused slots marked empty, has at most
$$
(B^2+B+1)^{(n+2)B+1}
$$
slots. Each slot needs only an elementary number of bits in $B$ to store the arrays, including all temporary points and the transported zone starts. With these bounds fixed, fill the slots level by level by bounded recursion, recording the phase number, entry size and steps spent in that phase. Equivalently, run with overflow flags and use bounded induction on depth to show from §5 that no flag can occur. Thus the entire witness is obtained with bounded induction and the one tower parameter. This proves $\mathrm{SE}\Rightarrow\mathcal D$ in EA. Forgetting two tests proves $\mathcal D\Rightarrow\mathcal D_0$.

**Strictness.** For completeness, let $a$ be nonstandard in a nonstandard model of PA. The external cut of elements below $E_j(a)$ for some standard $j$ contains $a$, is closed under addition, multiplication and exponentiation and satisfies EA by bounded absoluteness and least counterexamples. For every standard $j$ we have $E_{a-j}(1)\ge a$ in the model, hence $E_a(1)\ge E_j(a)$. No coded tower to height $a$ can exist in the cut, by absoluteness of verification and uniqueness in the ambient model. This separates EA from SE. PA itself proves tower totality by induction.

For background on this arithmetic distinction see [*On the Hierarchy of Natural Theories*, §5](https://www.cambridge.org/core/journals/bulletin-of-symbolic-logic/article/on-the-hierarchy-of-natural-theories/FEF058E948E6E8B8A4F5F174E02AFCC9) and [Beklemishev on EA and EA⁺](https://www.phil.uu.nl/ozsl/articles/beklemishev03.pdf#page=8). The finite game analysis here is separate from those references.

## 8. Implication for the large-cardinal search

The original Woodin argument motivated combining a change of the earlier action, two copies inside fibres, and continuity at common fixed points. The failed strategy using a translation moved certain fixed points. The keeper here selects the fibres locally and places a new fixed predecessor exactly where a split could violate the test. The finite action on new pairs factors through the earlier member of each pair, so imposing the comparison for every product still permits idempotent generators.

The nearest project comparison remains the multiple-reach game discussed in woodin-folds.md. The reusable result here concerns simultaneous lifts of monotone regressive maps. The familiar ambient objects are [Catalan monoids](https://docs.gap-system.org/pkg/semigroups/doc/chap7.html). There is no priority claim.

**Retire both versions as large-cardinal candidates.** Their precise arithmetic strength survives erasing the two proposed sources of extra strength, and the lower-bound proof even ignores the product comparisons. A different Woodin project would need an intrinsic reason that earlier actions cannot all be arranged in a fixed decreasing sequence of zones. The larger question of a simple finite principle plausibly beyond ZFC remains open.
