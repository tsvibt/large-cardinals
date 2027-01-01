> **Provenance.** Imported 2026-12-31. Source: branch cardinals/strong-monochromatic-matchings, commit 20305c4e81d9, path jobs/2026-12-26-strong-monochromatic-matchings/monochromatic-matchings.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: refuted. Changes at import: 2 links remapped. Not peer reviewed.

# Copying monochromatic matchings of the binary cube

Strong cardinals · Research draft · 26 December 2026 · [Project criteria](../../../method/criteria.md)

**Question.** Can we shorten a collection of two-colorings and perfect matchings of a cube, preserving the way each matching pairs vertices of equal color? Each compatible pair gets its own choice of coordinates and representatives. Only the shortened coloring and shortened matching have to agree across appearances.

**Answer.** With the coordinates in order, the full finite assertion fails as soon as a matching may use two directions, even if the short cube has only three coordinates. For each fixed target dimension, one direction works for all sufficiently large source dimensions. Allowing each pair to reverse the selected coordinates works in the same asymptotic sense. For any fixed short dimension, an obstruction needs exponentially many objects on *each* side.

There is an infinite version at an inaccessible $\kappa$ with ultrafilters in place of individual shortened objects and a normality condition on their observations. The draft proof below calibrates it at $(\kappa+2)$-strongness. Its restriction to matchings using fewer than $\kappa$ directions is equivalent to measurability. The finite failure therefore already occurs on the weak side of the infinite distinction.

All arguments use ZFC as background. No arithmetic independence or priority claim is made.

## 1. The operation

Let $Q_n=\{0,1\}^{[n]}$, with $[n]=\{1,\ldots,n\}$. A matching $H$ is an involution of $Q_n$ that flips exactly one bit at each input. Write $d_H(x)$ for the bit it flips and $C_i$ for the constant flip in direction $i$. A binary coloring $F:Q_n\to\{0,1\}$ is compatible with $H$ when $FH=F$. Products denote composition from right to left.

For $n>m$, select $s_1<\cdots<s_m$ in $[n]$ and write $q(x)=(x_{s_1},\ldots,x_{s_m})$. A compatible pair $(F,H)$ **copies** to a coloring and matching $(f,h)$ on $Q_m$ when some such $q$ and some $r:Q_m\to Q_n$ satisfy

$$
qr=1,\qquad Fr=f,\qquad Hr=rh.
$$

Equivalently, for each short edge of $h$ pick an edge of $H$ of the prescribed color projecting onto it. These choices are independent because different short edges have disjoint preimages. This also proves $fh=f$.

An **assignment** gives each listed $F$ one $\bar F$ and each listed $H$ one $\bar H$. Every compatible pair must copy to $(\bar F,\bar H)$. Both $q$ and $r$ may change at every pair. Incompatible pairs impose no condition.

For instance, on $(a,b,c,d)$ let $H$ flip $a$ when $b=1$ and $d$ otherwise. The coloring $F=b$ is compatible. Retain $a,b,d$ and put $c=0$. The short edge direction tells us the color, even if a different representative is used at each edge.

The finite assertion asks whether for every $k$ there are $n>m\ge k$ with an assignment for **all** colorings and matchings. A variant limits the number of distinct directions per matching. These are $\Pi^0_2$ statements with finite, primitive recursive instance tests. No optimization or search convention enters the definition.

### Why this particular product?

A coloring can itself act on two spare bits. Flip the first spare bit for color 1 and the second for color 0. Extend $H$ to leave the spare bits alone. The two involutions commute exactly when $FH=F$, and in that case each orbit is an actual four-vertex square. A copy as above preserves this action, keeping the spare factor fixed. The infinite proof in §5 also works with only matchings and squares.

Requiring an assignment directly for *all* pairs of commuting flips with square orbits would have an immediate finite obstruction. All $n$ parallel matchings $C_i$ would have to go to pairwise distinct parallel matchings on $m$ bits. Separating the two roles as above removes this pigeonhole argument.

## 2. A finite rigidity theorem

**Theorem.** For every $n>m\ge3$, no assignment exists even if each matching uses at most two directions.

The proof recovers a single injection on the interior words from a system of pairwise choices. It then shows that the image cannot have a boundary in the long cube.

### The two endpoint directions record membership

Write $X=2^{\{2,\ldots,n-1\}}$ and $Y=2^{\{2,\ldots,m-1\}}$. A block consists of the four words with the same interior. For $A\subseteq X$ let $F_A$ indicate the blocks in $A$. Let $H_A$ flip bit 1 on these blocks and bit $n$ elsewhere.

A copy of $C_i$ must retain $i$ and be a parallel flip at its rank in the cut. In particular $\bar C_1=C_1$ and $\bar C_n=C_m$. By the separate pairs of $F_A$ with those two flips, $\bar F_A$ is constant on each short block. Denote its value on the block $y$ by $\phi_y(A)$.

The pair $(F_A,H_A)$ forces $\bar H_A$ to flip the first bit precisely on blocks where $\phi_y(A)=1$, and the last bit elsewhere. Indeed a retained endpoint can have only its endpoint rank. For *any* $A,B$ the pair $(F_B,H_A)$ now shows that

$$
(\phi_y(A),\phi_y(B))=(1_A(x),1_B(x))\quad\text{for some }x\in X.
$$

The witness may depend on the pair. In particular $\phi_y$ has the correct constants, is monotone and respects complements. Those properties alone would still allow majority voting.

### A binary coloring forces evaluation at a point

Fix $y$, write $\phi=\phi_y$, and call a set winning if its value is 1. Suppose no singleton wins. Along a chain from $\varnothing$ to $X$ adding one point at a time, take a step from a losing $A$ to a winning $A\cup E$, with $E$ a singleton. Then $B=X\setminus(A\cup E)$ is losing and $A\cup B$ is winning.

Define one further ordinary coloring $P$. It is 0 on the blocks in $A$, 1 on those in $B$, and equal to the first bit on the one block in $E$. It is compatible with $H_A,H_B,H_{A\cup B}$, since each flips the last bit on $E$.

On block $y$ the first two short matchings flip the last bit and the third flips the first. Hence $\bar P$ is constant there.

* If this constant is 0, use the pair with $H_A$. The last flip forces the four representatives outside $A$. Color 0 then forces them into $E$ with first bit 0. There are only two such words.
* If it is 1, use the pair with $H_B$. The same count applies with first bit 1.

Both violate injectivity of a section. Thus a singleton wins. Pairwise agreement with that singleton gives, for one $\rho(y)\in X$,

$$
\phi_y(A)=1_A(\rho(y))\qquad(A\subseteq X).
$$

Two short blocks cannot select the same singleton, since its coloring would require eight distinct representatives among four words. Consequently $\rho$ is injective. Put $Z=\rho[Y]$. Its size is $2^{m-2}$, strictly between 1 and $|X|$.

### One missing neighbor forces a missing direction

For an interior direction $i$ write $z^i$ for the neighbor of $z$ and $\bar C_i=C_{p_i}$. Assume that $z\in Z$ and $z^i\notin Z$. The coloring for $\{z,z^i\}$ is compatible with $C_i$ and is positive on exactly one short block. The short flip must stay inside that block, so $p_i\in\{1,m\}$.

If some pair $w,w^i$ were both in $Z$, the coloring for that pair would have eight positive words on both cubes. In a copy with $C_i$ all eight long words must project distinctly. Thus the cut must contain $1,i,n$, making $p_i$ interior, a contradiction.

It follows that for each interior direction either $Z$ is closed under that flip or it has no internal edge at all in that direction. Call the second case missing.

### The directions next to the endpoints cannot be missing

Suppose 2 is missing. Choose $z\in Z$ and put $A=\{z,z^2\}$. Make $H$ flip bit 1 on $A$ and bit 2 off $A$. This is a matching because the condition is invariant under both flips.

For every $w\in Z$, the coloring of $\{w,w^2\}$ is compatible with $H$ and positive on precisely one short block. These blocks exhaust the short cube. Therefore $\bar H$ moves within blocks everywhere, using only directions 1 and $m$.

But in the copy with $F_A$ both colors occur, since $|Z|>1$. Both long directions 1 and 2 must be retained. They have ranks 1 and 2. Rank 2 is interior, a contradiction. Reflecting the argument proves closure under $n-1$ as well.

### Every remaining direction is forced

Suppose $i$ is missing. If $p_i=1$, let $j=2<i$. If $p_i=m$, let $j=n-1>i$. Choose $z\in Z$ and form the square

$$
D=\{z,z^i,z^j,z^{ij}\}.
$$

Exactly $z,z^j$ belong to $Z$. The coloring $F_D$ is compatible with $C_i$ and has eight positive short words. If $p_i=1$, the cut omits both $1$ and $j$. Among positive long words only $i$ and $n$ can vary visibly, giving at most four short words. For $p_i=m$ the cut omits $j,n$, with the same bound. This proves the contradiction.

Thus $Z$ is nonempty and closed in every direction. The interior cube is connected, so $Z=X$, impossible. This proves the theorem.

**How many tests were used?** An exponential family suffices, even though the question quantifies over all colorings. Use one fixed chain in the singleton argument. Keep its sets, the singletons, the pairs and squares above, and all their complements, with the corresponding $F_A,H_A$. Keep the auxiliary $P$ at each chain step, the parallel flips and the two endpoint constructions for each possible $z$. This uses $O(n2^n)$ objects on each side. Pairwise agreement is needed only among the sets kept.

## 3. What makes the finite problem easy?

Here are three positive results with the same construction. Fix $m\ge 2$, split the long positions into consecutive halves and put

$$
L=\lfloor n/2\rfloor,\qquad
B=\sum_{j=0}^{m-2}\binom Lj,\qquad
\delta=nB\,2^{-L}.
$$

For a uniform long vertex $x$, let $b_H(x)$ say which half contains $d_H(x)$. Try assigning to each $F$ a constant short color $c_F$ and to each $H$ the first or last short flip, according as a chosen half $a_H$ is left or right.

**Sufficient condition.** It suffices that for every compatible pair,

$$
\Pr[F(x)=c_F,\ b_H(x)=a_H]>\delta .
$$

Indeed some one direction $i$ in that half accounts for more than $B2^{n-L}$ such vertices. Project those vertices onto $L$ fixed positions in the opposite half. More than $B$ different patterns occur. By the [Sauer–Shelah bound](https://mathweb.ucsd.edu/~asuk/shortGaTech.pdf#page=18), some $m-1$ positions realize every binary pattern. Retain these and $i$. For each pattern choose a vertex among those counted and take it together with its mate. Both have the desired color since $FH=F$, and they differ only at $i$. This gives the required section with $i$ at the correct end.

1. **One direction per matching.** Choose a majority color for each $F$ and the actual half for each constant flip. The probability is at least $1/2$. Thus the assertion holds for all sufficiently large $n$ at each fixed $m$.
2. **Allow reversal at each pair.** Use a majority color for each $F$ and always assign the first short flip. For each pair some half contributes probability at least $1/4$. Read the selected positions backwards if needed to put $i$ first. This works for every matching as soon as $\delta<1/4$.
3. **Small families on either side.** Let there be $t$ colorings and $u$ matchings, with $s=\min(t,u)$. There is an assignment whenever $(8s+2)\delta<1$, even with ordered cuts and no restriction on directions.

For the third claim use a Boolean variable for each color choice and half choice. Forbid each joint choice of probability at most $\delta$ on a compatible pair. Each prohibition is a two-literal clause. Its two implications each fail with probability at most $\delta$ under the random assignment $c_F=F(x),a_H=b_H(x)$.

If these clauses were unsatisfiable, the [implication graph criterion for 2-SAT](https://www.cse.iitb.ac.in/~akg/courses/2021-logic/lec-08-low.pdf#page=15) would give a literal with paths to its negation and back. For completeness, if no such literal exists, order the strongly connected components topologically and take each literal true when its component comes later than its negation's. The reverse implication on negated literals ensures this respects every edge.

Choose simple paths. Each alternates between the two sides, so has at most $4s+1$ edges, counting the $2s$ literals on the smaller side. Every assignment violates an implication on at least one of these paths, according to which of the two opposite literals it makes true. The union bound gives $1\le (8s+2)\delta$, a contradiction.

Thus for fixed $m\ge3$, both family sizes in any obstruction are $\Omega_m(2^{\lfloor n/2\rfloor}/n^{m-1})$. Together with §2 this puts the minimum size on an exponential scale. The precise exponent is open here. This use of Boolean clauses is only a proof of a finite bound.

## 4. A small example checked independently

Write four bits in order as $(l,a,b,r)$. Take three matchings, each flipping $r$ when its indicated condition fails.

| Condition | Bit flipped when true | Compatible colorings from the list |
|---|---|---|
| $a$ | $b$ | $a\lor\neg b$, $a\lor b$ |
| $b\land\neg a$ | $l$ | All three |
| $b$ | $a$ | $b$, $a\lor b$ |

The three colorings are $a\lor\neg b$, $b$, $a\lor b$. These seven incidences already forbid shortening to three bits.

[check-monochromatic-matchings.py](check-monochromatic-matchings.py) computes allowed outputs directly from edges and coordinate projections. It uses no evaluation or boundary lemma. For each matching using at most two directions, its restriction to any face spanned by those two directions is a parallel matching. Enumerating the two choices on each such face therefore gives every possible matching of that kind. A copy cannot add directions. For the seven incidences above the script also computes the full relation a second way. Each of the four ordered projections has $2^8$ sections. The script checks all 1,024 sections per incidence directly against the equations in §1 and compares the two sets of allowed outputs.

With Python 3.10 or later and assertions enabled, the script finds the following results. Each row uses the colorings and matchings indicated, with all compatible pairs among them.

| Long matchings | Long colorings | Incidences | Coordinate reading | Feasible |
|---|---|---|---|---|
| 3 above | 3 above | 7 | Ordered | No |
| All 88 using at most two directions | 48 tested | 1,124 | Ordered | No |
| All 4 parallel | 48 tested | 72 | Ordered | Yes |
| All 88 using at most two directions | 48 tested | 1,124 | Either orientation | No |

The 48 colorings are the 16 interior predicates plus the 32 choices that use the first bit on exactly one block and a constant on each other block. Every negative row is detected by successively discarding unsupported outputs, with no branching. The reversal theorem is asymptotic in $n$ for fixed $m$, so the last row is consistent with it.

## 5. Infinite version with separate ultrafilters

**Draft theorem.** At an inaccessible $\kappa$, the following three properties are equivalent.

1. $\kappa$ is $(\kappa+2)$-strong. We use a set-extender witness for an elementary embedding $j:V\to M$ with transitive target, critical point $\kappa$, $j(\kappa)>\kappa+2$ and $V_{\kappa+2}\subseteq M$.
2. The coloring and matching laws below exist.
3. The square laws below exist, using only matchings.

Here use ordinal coordinates starting at 0, $Q_\eta={}^{\eta}2$ and heights $\omega<\alpha<\kappa$. The projection $q_\alpha:Q_\kappa\to Q_\alpha$ is truncation to $\alpha$. A section is a map $r:Q_\alpha\to Q_\kappa$ with $q_\alpha r=1$. Long and short matchings still change exactly one bit everywhere. A **law** means an ultrafilter on the indicated pairs consisting of a height and a short object. It is cofinal if $\alpha>\xi$ is large for each $\xi<\kappa$. It is normal if every function of the pair with ordinal value below $\alpha$ is constant on a large set. Write “usually” for membership in the appropriate ultrafilter.

**Coloring and matching laws.** Give each coloring $F:Q_\kappa\to 2$ a cofinal normal law $U_F$ on $(\alpha,f)$, and each matching $H$ a cofinal law $V_H$ on $(\alpha,h)$. Whenever $FH=F$, any $A\in U_F$ and $B\in V_H$ must contain outcomes $(\alpha,f)\in A$ and $(\alpha,h)\in B$ at the same height admitting a common section

$$
q_\alpha r=1,\qquad Fr=f,\qquad Hr=rh.
$$

**Square laws.** Give each matching $H$ a cofinal normal law $V_H$. For any commuting pair $H,K$ with all orbits of size four, any two prescribed large sets must contain outcomes at a common height with $Hr=rh$ and $Kr=rk$ for one section. These orbits are squares since the edges change single bits. No law on sections, triples or arbitrary lists is required in either formulation.

### Upper bound from the embedding

Every individual long coloring and matching belongs to $M$. Code graphs with finitely many tracks by subsets of $\mathcal P(\kappa)$, all available in $M$. Use the seeds $(\kappa,F)$ and $(\kappa,H)$, declaring $A$ large when its image under $j$ contains the corresponding seed. This gives cofinal normal laws by seed evaluation.

For a compatible pair it suffices by elementarity to realize the seeds inside $M$ at cut $\kappa$ of the cube of length $j(\kappa)$. Work one matching edge or one square at a time. For a vertex $x$ the point $j(x)$ restricts to $x$, has the required color when relevant and has the right images throughout the orbit. Each moved bit has index below $\kappa$ and is fixed by $j$. The finite list of these lifted vertices belongs to $M$. Thus each orbit individually has a lift in $M$ satisfying the conditions expressed using the long objects, their images and $\kappa$. Choice *inside* $M$ now combines lifts of the disjoint orbits. There is no assumption that the graph of $x\mapsto j(x)$ on the whole cube belongs to $M$.

In fact a family of fewer than $\kappa$ permutations can be lifted simultaneously this way. Its generated group has size below $\kappa$. Each orbit has an enumeration of length below $\kappa$, whose image under $j$ lists precisely the lifted points. This is why orbit preservation was worth testing.

### Obtaining common readings from pairs

For the converse reserve four bits $0,1,2,3$. For the moment consider only colorings $D,E$ ignoring all four bits. We will need two facts.

* Any two large sets for $D$ and $E$ have outcomes at a common height of the form $d=Dr,e=Er$ for one section.
* For such $D$ and a compatible matching $K$ acting entirely on the other bits and independent of the reserved bits, any large set for $D$ contains an outcome with $d=Dr$ and $Kr=rk$ for some short matching $k$.

For property 2 of the theorem, let $H_D$ flip bit 0 or 1 according to $D$. Its law concentrates on matchings using those bits. Reading the direction at each input gives a short binary table with exactly law $U_D$. Indeed the pair $(D,H_D)$ forces equality in every copy. Disagreement of the two ultrafilters would supply conflicting large sets. Apply the requirement to $(E,H_D)$ to get the first fact. The second follows from $(D,K)$ directly.

For property 3 encode $D$ twice, by choosing the flip in bits $0,1$ and separately in bits $2,3$. The two encodings form squares. Each short matching usually uses the corresponding two bits, and the two decoded laws agree by the same conflicting-sets argument. Denote this common cofinal normal law by $U_D$. Cross the first encoding of $D$ with the second of $E$ to obtain the first fact. Cross the first encoding of $D$ with $K$ for the second. Commutation in the latter step uses both $DK=D$ and the independence of $K$ from the reserved bits.

In these arguments a readout of a direction is exact because all four reserved bits are below every cut. Under either hypothesis we have the same two facts and cofinal normal $U_D$ for the colorings we use below.

### Recovery by a matching with unbounded directions

Write words as a head of length $\omega$ and a tail in $Z_\eta={}^{[\omega,\eta)}2$. For $z\in Z_\kappa$ let $P_z$ be the coloring indicating tail $z$. Define $K_z$ as follows.

* On tail $z$, flip bit 4.
* Otherwise, let $\xi$ be the first tail disagreement with $z$ and flip bit $\xi+1$.

This is a matching, since its move leaves the first disagreement unchanged. It preserves $P_z$. In any copy with this matching, every representative over $z\upharpoonright[\omega,\alpha)$ must have full tail $z$. Otherwise the flip would be invisible, impossible for a short matching. All other short tails already rule out $z$. By the second fact the short table for $P_z$ is therefore usually the actual indicator of the truncated tail, simultaneously for all heads.

**Which cuts work for this one matching?** In fact $(P_z,K_z)$ admits a copy at height $\alpha>\omega$ exactly when $\alpha$ is a limit ordinal.

* At a successor $\alpha=\beta+1$, take a short word agreeing with $z$ on the tail before $\beta$ and disagreeing at $\beta$. Every lift flips coordinate $\alpha$, the first omitted bit. Projection fixes the short word, whereas $h$ must move it.
* At a limit $\alpha$, extend each short word by $z$ on $[\alpha,\kappa)$. Every disagreement below $\alpha$ has its successor below $\alpha$. If there is no such disagreement, the lift has tail $z$ and the head move is visible. Hence the image of this section is invariant under $K_z$ and gives a copy.

The successor argument applies verbatim to any proper finite prefix that reaches into the tail, using a finite head with a spare bit. The disagreement is at the last *retained* bit, which has a successor in the long word. Changing only the rule for a disagreement at the end of the long word cannot fix this. This obstruction is distinct from §2, where the projection can skip coordinates.

For any table $F:Z_\kappa\to2$ view $F$ as a coloring ignoring the head. By the first fact with $P_z$, its short table usually has value $F(z)$ at the truncated tail for every head. Indeed a large set of counterexamples could be paired with the large set of correct singleton tables. This conclusion holds separately for every fixed $z$.

### From separate laws to countable joint laws

It matters that two tables read at different heads may use different long tails. We justify the coherence rather than assuming it.

For each $j\ge4$ in the head, a tail coloring $F$ is compatible with $C_j$. By the second fact the short $F$-table is usually invariant under this flip, since $j$ survives every cut. Thus its readings at the zero head and the unit head $e_j$ agree as entire tail tables.

For a finite or countable list of tail tables $F_i$, choose distinct tag positions $j_i\ge4$ in the head. Pack them into one coloring $D$ ignoring the reserved bits. If the head restricted to $[4,\omega)$ is the unit vector at $j_i$, use $F_i$ on the tail. Else use 0. Push $U_D$ forward to the height and the list of short tail tables read at those unit heads. The resulting law is cofinal, normal and $\kappa$-complete. For completeness, a partition into $\lambda<\kappa$ pieces has a regressive index above height $\lambda$, so one piece is large.

Three observations prove coherence.

1. When two packings agree on a list of tags, including which tables they store there, their joint laws on those tags agree. In a common section the head is retained, and at each fixed tag the two readings use the same representative. Conflicting large sets would be impossible.
2. Duplicate occurrences of one table in a single packing usually give identical shorter tables. Pair that packing with the unpacked tail coloring $F$. Under $U_F$ its two unit-head readings usually agree by the constant-flip argument. The common section transfers this equality. Countable completeness handles countably many duplicate pairs.
3. Divide the tag positions into three disjoint infinite pools. Use one pool per ordinary packing. To compare two taggings of a common sublist, choose a fresh tagging in a pool disjoint from both. Merge each of the old taggings separately with that fresh tagging into an auxiliary packing. Observations 1 and 2 equate each old law on the sublist with the fresh one.

This supplies joint laws for every countable support with the exact projections onto smaller supports. In particular the single-coordinate reading recovers $F(z)$ at every fixed $z$ as proved above.

### The extender argument

Take the direct limit of ultrapowers by the finite-support laws, using coordinate projections. Łoś's theorem applies on the union of any finitely many supports. The direct limit is set-like. A predecessor of a given representative can be represented on an enlarged finite support with values in the union of the given function's range together with a dummy value, and there are only set many supports. An infinite descending sequence would use only countably many coordinates. Pulling it back to their one countably complete joint law makes all descents hold at one sample, contrary to foundation.

Collapse to a transitive target $M$ and let $j$ be the diagonal embedding. Completeness fixes every ordinal below $\kappa$. The class of the height exceeds all of them and is below $j(\kappa)$. Every predecessor of this class is constant below $\kappa$ by normality on its finite support. Hence the height class is $\kappa$ and the critical point is $\kappa$.

Every long tail $z$ is in $M$ by truncating $j(z)$ at $\kappa$. On support $\{F\}$ use the function $(\alpha,f)\mapsto f$, where $f$ is the short tail table read from the packing. Its class is a table on $Z_\kappa$ in $M$. Evaluating it at $j(z)\upharpoonright[\omega,\kappa)$ amounts to evaluating $f$ at $z\upharpoonright[\omega,\alpha)$ on samples. By recovery this gives $F(z)$ for each fixed $z$. This does not require an intersection over all $z$. Thus every subset of $Z_\kappa$ belongs to $M$. Coding the tail coordinates in $M$ gives all subsets of $\mathcal P(\kappa)$. Since $V_\kappa$ is common to both universes and has size $\kappa$ in $M$, a bijection there transfers this conclusion to $V_{\kappa+2}\subseteq M$. Inaccessibility of $j(\kappa)$ in $M$ supplies the bound on its height. These laws form a set, and the usual set extender can also be derived from the embedding. This finishes the draft proof.

### Deletion test

If each individual matching must use fewer than $\kappa$ directions, both infinite formulations are equivalent to measurability. A cofinal normal law projects to a normal measure on heights. Conversely take a normal measure and at each height append zeros to every input. For any fixed matching the directions it uses are bounded in $\kappa$. Above that bound its action preserves the zero-padded image, so it induces an exact short matching. Use any default matching at bad heights. Take all short colorings by the same padding. These height-dependent choices have normal laws, and any required pair works on a measure-one set. This is a calibration at the cardinal, with no assertion of a strict consistency separation.

The lower proof for the coloring formulation needs only constant flips, the two-direction encodings and the family $K_z$. Only the last family escapes this deletion test.

## 6. Comparisons and decision

* The earlier cube investigation used one global ultrafilter on representative choices and arbitrary matchings of words. Here the two objects have separate laws and each matching edge changes a single bit. The earlier obstruction to preserving all powers of an eight-cycle does not decide this question. The [project archive](../copying-and-restrictions/README.md) discusses a different operation on extender restrictions.
* [Filmus et al., *Irreducible subcube partitions*](https://arxiv.org/abs/2212.14685) study when a family of parts of a cube can be combined into a subcube. The finite question here asks for consistency of outputs across several different partitions into edges, with independently chosen projections.
* [Hayut and Poveda, *The Gluing Property*](https://arxiv.org/abs/2212.03333) investigate combining specified complete ultrafilters into an extender. [Habič and Honzík, *Capturing sets of ordinals by normal ultrapowers*](https://arxiv.org/abs/1902.10638) study powerset correctness of normal ultrapowers. Here the local constraints involve actual sections of coordinate projections. The main issue is why these give coherent readings on countable lists. The seed and direct-limit methods themselves are standard.

The searches did not identify this exact copying question. Priority is open. The script checks finite instances only. In particular it gives no validation of the ultrapower argument.

**Decision under the project criteria — redirect.** The operation is short and intrinsic, and the finite task has no model witnesses or scoring rules. Its truth value settles the decision. The ordered assertion is false, and allowing reversal or bounding either family independently of dimension gives a ZFC theorem. None supplies a plausible intermediate independence result.

**Open project question.** Can a finite operation retain the recovery effect of $K_z$ while avoiding the last retained coordinate obstruction? The first test is to replace its moves by ones using a bounded number of directions. Look for a direct finite construction in that case. Here even two directions already yield a contradiction, before the distinctive move enters. Optimizing the exponent in §3 is a separate combinatorics question.
