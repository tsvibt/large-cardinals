> **Provenance.** Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/splitting-rows.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Splitting rows

Strong cardinals · 26 December 2026 · Research draft for review

**Question.** Can one keep copying a table if the next row must always come before the copy of the row just used?

I get a finite termination principle $P=\mathrm{Split}_2$ from one strong cardinal. The table has one operation $[a,b](x)$. The row address $(a,b)$ is also the move. There is no score, auxiliary relation to be tested, search procedure, or separate decreasing marker. A copy splits a block of row addresses in two. The part with smaller first coordinates stays available, and the entire block reappears at the image of its starting point.

My bounds are
$$
\mathsf{ZFC}+\text{a strong cardinal}\ \vdash P,
\qquad
\mathsf{PA}\ \vdash P\ \longrightarrow\ \text{special Goodstein termination}.
$$
The second arrow is a proposed reduction by elementary arithmetic. It does not give a large-cardinal lower bound. The proof of the first arrow uses one bounded family of restrictions of a single strongness embedding, so full strongness may be excessive. Both arguments below are mathematical proofs, without machine formalization. I make no priority claim.

## 1. The game

The board is a finite ordered alphabet with some disjoint active intervals $[p,r)$, called blocks. Endpoints are letters, except that the last right endpoint may be $\infty$. There must be a strict gap between consecutive blocks, meaning $r<p'$ for the next start $p'$. Letters outside the blocks are still available as arguments and as second coordinates.

Rows have addresses $u=(a,b)$ with $a$ active and $b\le a$, in lexicographic order. The block of $u$ is the block of $a$. Each registered row is a partially defined map with values $u(x)$, themselves letters. At registration the entry $h_u=u(p)$ at its block start is required. Call this the head.

**Table laws.** Check the following whenever the displayed entries exist.

1. Every row is strictly increasing on its filled inputs, never moves a letter down, and fixes inputs below its block start. Its head exceeds $a$.
2. Heads increase strictly with the addresses. An earlier row fixes every later head, $u(h_v)=h_v$ for $u<v$.
3. In one block, $u<v$ implies $u(x)\le v(x)$. A row in an earlier block fixes the start of a later block. Rows in different blocks commute, $u(v(x))=v(u(x))$ whenever both sides are defined.

A **fill** registers all addresses on the current alphabet and fills all entries on that alphabet, keeping all previous entries. The keeper may insert new letters anywhere as values. Only letters used as values may be added. The new letters become inputs on the next fill. Blocks keep their endpoints and thus can acquire new letters.

**Play at size $n\ge1$.** Start with one letter $p$, one block $[p,\infty)$, and no rows. Repeat the following.

1. The keeper performs $n$ fills. The player chooses a registered row $u=(a,b)$. On the first turn any such row is legal. Later the address must be strictly less than the address left by the last move. If none is legal, the keeper wins.
2. Complete $u$ on the current alphabet $A$, inserting only the required outputs and checking the laws. Write $e(x)=u(x)$ for $x\in A$. The new alphabet is $A\cup e[A]$.
3. Copy the board as it stood just before step 2 along $e$. Copy all block endpoints, registered addresses, inputs and outputs. Thus each old $v(x)=y$ gives
$$
[e(v_1),e(v_2)](e(x))=e(y).
$$
Use $e(\infty)=\infty$. Also keep the old block fragment $[p,a)$ if nonempty, where $p$ is the start of the chosen block. Keep all old registered rows and entries with first coordinate strictly below $a$, including those in earlier blocks. All other old entries are discarded. Coincident prescriptions must agree, and the resulting table must obey the laws.

The address left for the next move is **$(e(a),e(b))$**. All old letters stay available. The temporary completion in step 2 only specifies the transport map. There is no demand to evaluate $e$ on its newly added outputs.

**$P$ says that for every $n$ the keeper has a finite winning tree.** The keeper selects one legal response at each of its turns and the tree covers every legal player move. A failure to supply a required table loses. An infinite play does not count as a win.

The new fragment ends at $a<e(p)$, so it is disjoint from the moved block. All earlier blocks have both endpoints fixed. There is no overlap convention to decide. Number letters consecutively, recording the increasing inclusions of old alphabets when labels are renumbered. One fill on $m$ letters adds at most $m^3$ letters, and a completion adds at most $m$. Every clause, including coverage of the player's choices, is primitive recursively checkable on a finite tree. Thus $P$ is a single $\Pi^0_2$ statement.

### The first two moves

At $n=1$ name the starting letter $0$. The first fill gives $[0,0](0)=1$. Play that row. The block now starts at $1$, and the address to beat is $(1,1)$. The next fill must supply
$$
1<[1,0](1)<[1,1](1).
$$
For example the two rows on inputs $0,1$ may be $(0,2)$ and $(0,3)$ respectively. The only legal move is $(1,0)$. Its copy starts at $2$ and the address to beat is $(2,0)$. There is now no smaller legal row. The final fill is still required. An explicit filling is in the companion check. This is exactly two moves, compared with one if the address has just the first coordinate.

## 2. Why a strong cardinal suffices

The central feature is that after applying an extender, shorter restrictions are still usable on the **old arguments** inside the new target. The target also has a copy of the entire original list. Its copy acts on the **moved arguments**. They can be used together on the next turn.

### One supply of rows

Let $\kappa$ be strong. Choose a strong limit cardinal $B$ of cofinality greater than $\kappa$ with $B$ many beth fixed points of cofinality $\kappa^+$ unbounded in it. For instance, starting above $\kappa^+$, at step $\alpha$ of a recursion with current value $\gamma$, go past the first $\gamma+1$ eligible points and past $\gamma$ itself. Take suprema at limits and stop after $\kappa^+$ steps. The resulting supremum has the required closure. Since the points are cardinals cofinal in it, it is itself a cardinal. For $a<B$, the initial segment of the lexicographic order of pairs $(a,b)$ with $b\le a$ has size less than $B$. So the whole index order, for $\kappa\le a<B$, has type $B$.

Choose increasing eligible $\theta_u<B$ in this order, with $\theta_u>a$ and $\theta_v^+<\theta_u$ for $v<u$. Use the spacing specified in the next subsection.

Take one set-coded strongness embedding $J:V\to N$ with $V_{B+\omega}\subset N$ and $J(\kappa)>B$. For each $u$, collapse the hull of the $J(f)(s)$ for finite tuples $s$ of seeds from $V_{\theta_u}$, with functions on the corresponding powers of $V_\kappa$. Denote the resulting embedding by $j_u:V\to M_u$ and its derived extender by $E_u$. Use the usual directed finite-support code, including the ground base and support. The diagram contains the following facts.

* $V_{\theta_u}\subset M_u$, $h_u=j_u(\kappa)\ge\theta_u$, and $M_u$ is closed under $\kappa$-sequences from $V$. The seeds are fixed by the collapse since they form a transitive set. A $\kappa$-sequence of seeds can itself be coded in $V_{\theta_u}$, and the sequence of functions is recovered by restricting its image to $\kappa$. This is the natural-embedding closure argument of [Hamkins, *Gap forcing*, Lemma 9](https://arxiv.org/pdf/math/9808011).
* $h_u<\theta_u^+$. Count representatives of ordinals below $j_u(\kappa)$ using $|V_{\theta_u}|=\theta_u$ and $\theta_u^\kappa=\theta_u$. Likewise $j_u(x)<B$ for $x<B$ by strong limit and the bound on supports. Every function on a finite power of $V_\kappa$ into $B$ is bounded, so $j_u(B)=B$.
* For $v<u$, inclusion of hulls gives an increasing factor map $k_{vu}$ on ordinals with $k_{vu}j_v=j_u$. In particular $j_v(x)\le j_u(x)$ for every ordinal $x$.
* Also $j_v(h_u)=h_u$ for $v<u$. Indeed the code $E_v$ is in $V_{\theta_u}$, of hereditary size less than $h_u$ in $M_u$. There $h_u$ is inaccessible, so the ultrapower by this small code fixes $h_u$. Constants are cofinal and each bounded segment has size less than $h_u$. The ordinal computation agrees externally by $\kappa$-sequence closure. This is where an assertion just about the relative sizes of the two heads would have been insufficient.

These give a realization of the original letters as ordinals below $B$, with $p=\kappa$ and the right endpoint $\infty$ interpreted by $B$. Use $j_u$ on ordinals for the table rows.

### What must survive a split

Here is a precise invariant for applying the argument repeatedly. It can be expressed in ZFC entirely with sets. A block starting at $p$ has, for every ordinal address in its interval with second coordinate at most the first, a set-coded extender with critical point $p$, on finite powers of $V_p$. For each row its finite-support ordinal ultrapowers are well-founded, the induced embedding fixes $B$, and the target is closed under $p$-sequences. Use extenders with full seed support $V_\theta$ for $\theta$ of cofinality greater than $p$, with $p<\theta\le j_u(p)<B$ and the target containing $V_\theta$. Require the indexed seeds to be recovered by the seed representatives, as in the initial construction. Within each block the **whole sequence of codes before a row** belongs to $V_\theta$ for that row. Earlier blocks, with their codes, are of rank below the current start. Require the table laws on the full ordinal actions below $B$. The letter set on the actual board is always finite.

For the rank condition at a limit index, choose the support heights with slack so that even the sequence of earlier codes fits below the next height. For example, in the eligible enumeration indexed from zero use index $\omega\cdot(\xi+1)$ at position $\xi$ in the full pair order. This is less than $B$ and has an entire interval of slack after the preceding indices. A finite-support code at height $\theta$ has rank at most $\theta$ plus a fixed finite overhead, or less than $\theta+\omega$ for the usual coding. The first letters and the number of predecessors are also below the chosen height. The one-block construction therefore satisfies the invariant.

For clarity on definability, an extender here can be presented by the coherent ultrafilters on the finite powers attached to the seed tuples, with the projection and seed identities of a derived extender. Well-foundedness on ordinal representatives is first order by bounding the function values by a set ordinal and testing all such bounds. The seed identities say that the identity representatives collapse to their indexed seeds. They and cofinality of the support give the rank inclusion and closure just used. Equivalently use the usual ultrapower definition with its definable class map. There is no quantification over arbitrary elementary class embeddings in the invariant.

Apply the row $u=(a,b)$ in a block at $p$ and write $j:V\to M$ for its embedding. Finite labels and finite tables go to their pointwise images. In $M$ the copied system satisfies the same invariant by elementarity. The system on $[p,a)$ also exists there. It is a segment of the earlier codes, with their whole support data present by rank. The fact that every discarded first coordinate starts at $a$ avoids any ambiguity at the split address.

Here are the absoluteness and interaction checks.

1. For an old retained code with base of size at most $p$, functions into **any ordinal** used in its ordinal ultrapower agree between $V$ and $M$ by $p$-sequence closure. Comparisons agree, so their order types and the ordinal actions agree. In particular old values on the full finite input set, even above $j(p)$, survive. Coherence and seed identities are unchanged, since the small support data and functions needed for bounded seed computations are present by rank. The natural closure proof applies inside $M$ again. Earlier blocks below $p$ have their codes fixed by $j$.
2. All retained code data are of rank below $j(p)$ in $M$. The retained block ends at $a<j(p)$. All copied blocks at or above $j(p)$ have inaccessible starts in $M$. A retained row fixes each such start and each later head. For the latter, compute the small ultrapower inside the target of the higher row. Its code is fixed there by the higher embedding, and the higher head is inaccessible there. Closure gives the same ordinal answer externally, now working in $M$.
3. If $i$ is a lower and $k$ a higher row, the code of $i$ is fixed by $k$. Applying $k$ to the definition of $i(x)$ gives $k(i(x))=i(k(x))$ because the target of $k$ computes the small ordinal ultrapower correctly by closure. This also checks compatibility of the two prescriptions for any unchanged earlier block. All heads of an earlier block lie below any later start, by the small-code bound at that inaccessible start.

Thus the invariant holds in $M$ for the split board, including the rows that will become available when more letters are named. The keeper can always fill a finite request from a realization. It only has to retain the outputs and their order.

### Why the play has a finite winning tree

Use the position just after a split, before the next fills. Its bound is the last transported pair $(s,t)$ of ordinals. Suppose some realized position had no finite winning tree for its fixed $n$. Fix $n$ and take the lexicographically least such pair among **all** realizations with this defect, allowing the rest of the board and ambient parameters to vary. The relation on pairs of ordinals is well-founded and the property is first order by the invariant above. Existence of a finite winning tree depends only on the finite ordered board.

Perform $n$ fills from the realization. For each legal choice $u=(a,b)<(s,t)$ complete the row and split as above. Its target model satisfies by elementarity that the least bad pair is $(j(s),j(t))$. The new position is realized there, and its bound $(j(a),j(b))$ is strictly smaller. Hence it has a finite winning tree in that model. A finite tree on finite codes is absolute and works in the original universe. There are only finitely many choices of $u$, so joining these trees contradicts the alleged defect.

This handles every bounded position. At the initial unrestricted turn use the one-block realization and the same argument for each of its finitely many first choices. This proves $P$. It also shows why no general iterability assumption for arbitrary trees of extenders is needed.

## 3. Arithmetic lower bound

A strikingly small part of the table already supports the complete Goodstein argument. This section also applies if addresses have just one coordinate and all rules use that coordinate alone.

Use the highest block, with start $p$ and no finite right endpoint. Write $D_a(x)=[a,a](x)$. Read finite Cantor expressions, with coefficients expanded as repetitions, by the equations
$$
T(0)=p,\qquad
T(\omega^\beta+\gamma)=D_{T(\beta)}(T(\gamma)).
$$
Here the displayed power is the first summand in Cantor normal form. The exponent of each remaining summand is at most $\beta$. Define binary depth by $d(0)=0$ and $d(\omega^\beta+\gamma)=1+\max(d(\beta),d(\gamma))$.

**Order lemma.** Values of expressions of depth at most $d$ exist in the highest block after $d$ fills. With one extra fill they have exactly the order of the expressions, comparing exponent lists lexicographically with a shorter prefix first. These assertions hold as well across successive copies of the highest block, counting earlier fills toward the total.

Indeed an evaluated term stays at or above $p$, by increase. For equal leading exponents cancel the common increasing row. For unequal ones with values $a<b$, start at $p<h_{[b,b]}$ and apply the rows for the smaller expression from the inside out, all with indices at most $a$. They fix $h_{[b,b]}$, so the entire expression remains below it. The larger expression reaches at least that head. The comparisons of exponents used here follow by induction on depth. The extra fill supplies all required evaluations at the comparison heads. The copying rule transports the whole calculation, including $p$, into the new highest block even when the played row belongs to another block. Newly named letters cannot change the entries.

### Slowing down base change

For precision, here is an arithmetic reduction explaining why a fixed number of fills per turn suffices. Start a special Goodstein sequence at $m>0$ in base two. Suppose it never reaches zero. Let $\beta_i$ be the hereditary base $i+2$ expression for the $i$th value with the base replaced by $\omega$. These are syntactically strictly decreasing Cantor expressions. Base change preserves their shape and subtracting one decreases them. This is a finite calculation in PA. No well-foundedness of the expression order is being assumed.

Let $L_0(b)=b$ and $L_{r+1}(b)=2^{L_r(b)}$. To avoid any dependence on tower estimates for powers of variable base, use the following bound. Define $U_0(b)=1$ and $U_{d+1}(b)=b^{U_d(b)}$. A hereditary numeral of nesting height at most $d$ (zero has height zero) is less than $U_d(b)$. The height of the starting numeral is at most $m$, and the height cannot increase under hereditary base change followed by subtraction. In fact height is nondecreasing with the integer at each fixed base. Thus every Goodstein value at step $i$ is below $U_m(i+2)$. Its expanded binary expression has depth at most the integer itself, by induction using the first exponent and the remainder.

For $b\ge2$,
$$
U_m(b)\le L_{2m}(b+2).
$$
For the induction, if $v\ge b+2$ and $u\le v$, then $b^u\le 2^{bu}\le 2^{v^2}\le 2^{2^v}$.

Pad each $\beta_i$ by running through terms
$$
\alpha_s=\omega^3\cdot\beta_i+\omega^2 r+\omega k+l.
$$
Here $s$ counts single turns, beginning at zero. Start each phase at $r=2m+2,\ k=l=0$. The transition at time $s$ decreases $l$ if positive. Otherwise, if $k>0$, decrease $k$ and set $l=s+4$. Otherwise, if $r>0$, decrease $r$ and set $k=s+4$. When all three are zero, go to the next $\beta$ and reset the counters. In each case advance $s$ by one. These are strictly decreasing terms since the suffix stays below $\omega^3$. All operations are on finite expressions.

Each decrease of $r$, including the subsequent run down to $k=l=0$, takes the quantity $s+4$ from a value $v$ to at least $2^v$. There are $v$ decreases of $k$, each followed by enough decreases of $l$ to at least double the current $s+4$. So by the beginning of phase $i+1$ the current $s+4$ is at least $L_{2m+2}(i+4)$, which dominates $L_{2m}(i+5)$. Consequently $d(\beta_i)\le s+4$ except possibly in the initial phase, where $d(\beta_0)\le m$.

Multiplying on the left by $\omega^3$ adds at most three to the depth, replacing each exponent $\eta$ by $3+\eta$. Appending the suffix adds at most $r+k+l+3$ more. With $k,l\le s+4$ this gives $d(\alpha_s)\le 3s+3m+20$. These loose estimates are deliberate.

Take $n=3m+24$. At turn $s$ there have been $(s+1)n$ fills, sufficient for the term and for registration of its diagonal row. Play
$$
\big(T(\alpha_s),T(\alpha_s)\big).
$$
The preceding address was transported to the value of the preceding term in the current highest block. The order lemma makes this move legal. This contradicts any finite winning tree. Equivalently, work up to the height of the given tree and obtain a bound by which the Goodstein sequence must have stopped. This argument uses induction on finite codes and explicit primitive recursive operations only. The countdown is a device in the lower proof and is absent from the game.

By [Kirby and Paris, *Accessible independence results for Peano arithmetic*](https://www.cs.tau.ac.il/~nachumd/term/Kirbyparis.pdf), termination of all special Goodstein sequences is unprovable in PA, assuming consistency. See also [Rathjen, *Goodstein revisited*](https://arxiv.org/abs/1405.4484) on slowing down descents. The reduction here is a proof draft in ordinary mathematical prose. I have not checked a formalization in PA.

## 4. What the second coordinate changes

### A complete control with one coordinate

Call the version deleting the second coordinate everywhere $\mathrm{Split}_1$. In PA one can project a winning tree for $\mathrm{Split}_2$ to one for $\mathrm{Split}_1$ at the same $n$. Play only diagonal rows in the two-coordinate tree. On the one-coordinate board during each fill keep just the values required by the one-coordinate rules on its own current letters. These are available from the diagonal rows of the corresponding fill. Do the same during completion. All endpoints needed by the smaller board are present, since every split endpoint is either a played index or an image of a retained endpoint. A diagonal copy is diagonal and the prefix test is the same on both boards. The smaller table is always a restriction of the larger one, and every smaller legal move is available in the tree. Prune at terminal positions of the smaller game. This avoids treating unused letters from the two-coordinate board as free additions.

There is a ZFC construction of $\mathrm{Split}_1$ using only ordinal addition. It is useful to see exactly where it breaks.

Use components of width $\omega^\lambda$ with local positions $0\le x<\omega^\lambda$ and active interval $[0,\lambda)$. Start with $\lambda=\varepsilon_0$, so every position is active. Let row $a<\lambda$ act by $x\mapsto\omega^a+x$ within its component and by identity elsewhere. Include an inactive singleton when $\lambda=0$. Positions are ordered by concatenating components. When $\lambda<\varepsilon_0$, the letter at local position $\lambda$ is the exclusive endpoint. The hidden component boundaries can be remembered by the keeper without adding letters to the player's board.

The table laws follow from ordinal addition. A jump at $a$ replaces its component by one of width $\omega^a$ followed by a copy of the old component. In the old coordinates the second one is precisely the tail starting at $\omega^a$, since $\omega^a+\omega^\lambda=\omega^\lambda$. The translated rows on this copy are the same formulas in local coordinates. Old rows indexed below $a$ fix the entire tail and agree below it with the prefix component. If $a=0$, the new prefix is just an inactive singleton. The resulting active intervals are precisely the specified blocks. In the finite game these are restricted to the actual named letters. In particular the new exclusive endpoint $a$ and the start $\omega^a$ have both been named by the move.

There is no infinite legal play. From one component of parameter $\lambda$, as long as play stays in the successive right copies, the chosen local indices strictly decrease. Once play passes into an earlier component, all later moves are there or still farther left, since the next address is below the moved index. At that first passage only finitely many earlier components exist, each of parameter $<\lambda$. Induction on $\lambda$ handles them in turn, starting with the rightmost one used. Components to the right still receive fills, which cost no moves and never interfere. Finite branching yields the required finite tree.

### A forced gap in the two-coordinate game

Return to pairs. Let a jump from the highest block $p$ send $p$ to $q$. It carries the first head $h=h_{[p,p]}$ to $e(h)$. At the next fill all the letters $b<q$, including the ones skipped by $e$, force
$$
q<h'_{[q,b]}<h'_{[q,q]}=e(h).
$$
These heads are distinct and increase with $b$. In particular the number of old and new letters below $q$ is a lower bound for the number of letters the keeper must fit **strictly between** $q$ and $e(h)$. The player can immediately use these extra rows after jumping from $[p,p]$.

On a full ordinal interval starting at zero this forces $e(h)\ge q+q$. A translation $e(x)=q+x$ would require $h\ge q$. Choosing a later row with $q>h$ contradicts this. This excludes the specific one-coordinate construction and indeed any realization of this full-interval kind by translations. The finite statement by itself permits insertion of fresh letters into gaps. This observation does not exclude all ordinal constructions.

### Playing in a retained block changes a different block

Suppose an earlier block starts at $p$ and a later one at $q$. The row $[q,p]$ has head $z$. Jump in the earlier block by a row with leading letter $a>p$ and write $e(p)=u$. The earlier row fixes $q$ and $z$, whereas $p<u<q$. The copied head at $[q,u]$ is still $z$. At the next fill,
$$
q<h'_{[q,p]}<h'_{[q,u]}=z.
$$
Thus the entry at the **same address** $[q,p]$ strictly decreases. Both $p$ and $q$ remain block starts. This repeats for any run that keeps splitting off nonempty prefixes at $p$. Even when the upper row cannot be chosen on the next turn, it must be filled. The passive requirement on a different block is a significant distinction from an independent sum of the one-coordinate games.

## 5. Assessment

The positive result is a direct algebraic use of the strength hypothesis. Restriction of a common extender supplies ordered rows and pointwise comparison. The rank retained at a split makes the original shorter rows available alongside their copies. The descending address controls termination via elementarity. Finiteness was not enforced by truncating a multiplication table at a prescribed word length.

The demonstrated arithmetic strength already occurs with one index. The two-index obstruction isolates a question for the larger program. Can a well-order construction in ZFC reserve all the required gaps in advance, while respecting the commuting equations and the strictly decreasing entries at unchanged addresses? An especially useful test would be an upper proof by a familiar ordinal notation system for the full two-coordinate game. I do not know whether the two-index game exceeds ZFC or even exceeds the one-index game over PA.

The companion program checks the complete size-one winning tree with 75 rows in its final fill, a size-two split retaining a nonempty prefix through one refill, 2,510 base changes with resets and 1,600 within-phase counter comparisons. It does not check the set-theoretic construction or formalize the independence argument.
