> **Provenance.** Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/moving-extender-observations.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped, 1 private link replaced by a link to the public copy of the note. Naming: the letter F in this note is a local name for its two-board principle, not Full-Domain Triples. Not peer reviewed.

# Moving the first disagreement

Strong cardinals · Research note · 26 December 2026 · Proof draft for review

[Project questions](../../program/questions-by-cardinal/README.md#strong) · [Previous copying problem](extender-completions.md)

**The finite question.** Can two finite binary strings first disagree at a position obtained by repeatedly copying an earlier observation, while every copy, including a return across that disagreement, still preserves all the first replies in a recursive search?

Write $F$ for the statement in §1. The bounds I get in ordinary ZFC are
$$
\begin{gathered}
\text{one strong cardinal}\ \Longrightarrow\ F,\\
\text{two distinct normal measures on one cardinal}\ \Longrightarrow\ F,\\
F\ \Longrightarrow\ \operatorname{Con}\bigl(\mathsf{ZFC}+
\{\exists\text{ a }k\text{-subtle cardinal}:k=1,2,\ldots\}\bigr).
\end{gathered}
$$
The last step uses the published argument of Friedman after Lemma 5.3. The two upper bounds use different constructions. The first uses actual extender copies and the first disagreement of their cardinal predicates. The second imitates the finite data by indiscernibles. So there is a serious lower bound, and also a concrete reason to doubt that $F$ singles out strongness.

## 1. The rule

A **board** is a finite set of positions in a linear order, one bit per position, with a family of allowed subsets called faces. All singletons are faces, and every subset of a face is a face. An $r$-row is an ordered $r$-tuple drawn from one face, repetitions allowed. Write $h(a)=\max a$.

**First replies.** Fix positive integers $r,t$. A pattern records the relative order, including ties, and the bits of a list of positions. Pick any set $P$ of patterns of length $r+t(r+1)$. Compute $f_P$ by increasing row maximum. Each ordered list of $t$ rows $b_1,\ldots,b_t$ strictly lower than $a$ offers its first entry $(b_1)_1$ if the pattern of
$$
(a,b_1,\ldots,b_t,f_P(b_1),\ldots,f_P(b_t))
$$
belongs to $P$. The reply is the least offer, or $h(a)$ if there is none.

A **copy** is a strictly increasing map on a specified initial part of a board, carrying bits and faces to bits and faces and satisfying
$$
u(f_P(a))=f_P(u(a))
$$
for every row in its domain. The reply always lies in that domain. For a given $n$ require this simultaneously for all $1\le r,t\le n$ and every $P$. These are finitely many independent searches on the same two boards. One may discard faces of size greater than $n$.

**Statement $F$.** For every $n\ge2$ find two boards $X,Y$ on a common ordered set of positions, copies $s_0,\ldots,s_{n-1}$ and a return copy $g$, as follows.

1. The boards coincide strictly below $d$, including their positions, faces and bits. At $d$ both have a position, with $X(d)=0$ and $Y(d)=1$. The map $g:Y\to X$ fixes everything before $d$ and $g(d)>\max Y$.
2. There are $p_0<\cdots<p_n<d$, with $\{p_0,\ldots,p_{n-1}\}$ a face. Each $s_i:X_{<p_n}\to Y$ has first moved position $p_i$ and sends it to $p_{i+1}$. Require the copying law
$$
s_i(s_j(z))=s_{j+1}(s_i(z))\qquad (0\le i\le j<n-1)
$$
whenever both sides are defined.
3. For some $p_0<q<p_1$ we have $s_0^n(q)=d$.

The domains in (1) and (2) are the *entire* indicated boards or initial parts, including every auxiliary position added to implement a search. For compositions use the common position labels. The two boards may have different sets of positions after $d$.

This is a single $\Pi^0_2$ sentence. Number the common order consecutively, encode the two boards and the maps by finite lists, and run the indicated bounded checks. A witness supplies no outside choice of scores, predicates on infinite objects, or tests of a model.

### The smallest picture

For $n=2$ the marked positions have the following order, with the $q$'s defined by the first shift.
$$
p_0<q_0<p_1<q_1<p_2<q_2=d<g(d).
$$
The first shift sends $q_0$ to $q_1$, then $q_1$ to the point where the boards disagree. A return fixes $q_0,q_1$ and sends $d$ past the entire second board. The value $1$ at $q_0$ has followed a moving position to a place where the first board would answer $0$.

Even without any extra positions this picture works for the maps alone. For general $n$ use the $n+1$ consecutive pairs $p_i,q_i$, with another point $e$ at the end of $X$. Give every position bit one except $X(q_n)=0$. Take all subsets as faces. Shift pair $j$ to pair $j+1$ for $j\ge i$, fixing earlier pairs, and return $q_n$ to $e$. The first-reply requirement changes the problem substantially, as §§4 and 6 show.

## 2. Why an infinite construction yields a finite table

Allow well-ordered positions temporarily. Suppose we have the diagram in §1 on two such boards, with every finite subset a face and all first replies preserved. Transfinite recursion on the maximum defines the replies.

**The shifts delete slots.** For $i\le j<n$,
$$
s_i(p_j)=p_{j+1},\qquad s_i(p_k)=p_k\quad(k<i).
$$
The diagonal is given. For $i<j$, apply the copying law to $s_i s_{j-1}(p_{j-1})$ and use induction. The right side is $s_j(p_j)$, so both sides are defined. Thus a shift either fixes an input or sends it at least one interval farther along the list of $p$'s.

**Finite closure of positions.** Include the $p$'s, the successive images of $q$, and $d$ on both boards. Start with the required face and all these singletons. There are only finitely many searches. For every row on each starting face, under every search with a nondefault reply, retain one list of lower rows attaining that reply. Add their supports as faces, and repeat. Bundle all rows on one face before descending. Each new face has strictly smaller maximum than its parent, and branching is finite. Hence the forest is finite. Only nonempty faces need processing.

Next close these faces under their subsets, the shifts, the return and identification in both directions strictly below $d$. For a single position, every strict shift starting in $[p_j,p_{j+1})$ carries it to at least $p_{j+1}$. Steps before $p_0$ fix it. A strict return sends it beyond the entire second board and out of the source of all shifts. With finitely many maps, each position thus has only finitely many images. Consequently only finitely many faces arise. Use their vertices as the retained positions.

**Why new faces need no fresh search trees.** Every row on an image face comes from a row on its parent by the same map, with coordinate repetitions allowed. If that map was an identification below $d$, the full searches agree there by induction on the maximum. For a copy, replies are preserved by assumption. In both cases the chosen lower witnesses travel with the row since their entries lie strictly below its maximum and the domain is initial. Order and bits preserve the witnessing pattern. Thus every retained row with a nondefault full reply still has witnesses for that reply. The assertion propagates along every finite chain of images.

Finally induct on the maximum in each finite board. A smaller reply than the full one would also be a legal offer in the full board, because lower replies are correct. The preceding paragraph supplies the reverse inequality. This proves exactness for every search, hence preservation for the restricted maps. In particular we did not assume that deleting rows arbitrarily preserves a greedy computation.

## 3. Direct proof from one strong cardinal

This section derives the two boards, including the bit that disagrees, from actual embeddings. The construction uses the factor calculation in the previous note. We give the relevant details because the first difference and the location of the return are important.

### A single pair of restrictions

Let $\kappa$ be strong. Choose $\theta<\eta$ as the first two beth fixed points of cofinality $\kappa^+$ above $\kappa^+$, taking $\eta>\theta^+$. Use a set-coded strongness embedding $J$ with target containing a rank well above $\eta^+$ and $J(\kappa)>\eta^+$. Derive $j:V\to M$ and $l:V\to N$ by collapsing the hulls of the values $J(f)(a)$ for $f$ on $V_\kappa$ and seeds $a$ from $V_\theta$ and $V_\eta$ respectively. The factor $k:M\to N$ satisfies $kj=l$. Put
$$
B=\{\alpha<\kappa:\alpha\text{ is a cardinal}\},\quad
\delta=(\theta^+)^M,\quad R=\theta^+,\quad C=l(\kappa).
$$

The needed facts are
$$
\kappa<\theta<\delta<j(\kappa)<R<\eta<C,\qquad
\operatorname{crit}(k)=\delta,\quad k(\delta)=R,\quad j(R)=R,\quad j(C)=C.
$$

* Each hull collapse fixes its seeds and the target contains the indicated rank. Both targets are closed under $\kappa$-sequences. A $\kappa$-sequence of seeds is still a permissible seed by cofinality, and one restricts the image of a sequence of functions to its first $\kappa$ entries. See [Hamkins, *Gap forcing*, Lemma 9](https://arxiv.org/pdf/math/9808011).
* In $M$ the first fixed point prescribed by the recursion with parameter $\kappa$ occurs below the inaccessible $j(\kappa)$. The answer cannot be below $\theta$ by rank agreement, and maps to $\theta$ in the original target by elementarity. It is therefore $\theta$. Similarly the larger hull computes both values correctly. The factor fixes $\theta$, sends $\delta$ to $R$, and has no earlier moved cardinal. Its critical point must be a cardinal of its source.
* For $0<\alpha<R$, counting functions into $\alpha$ and supports gives $|j(\alpha)|\le\theta$, since $\theta^\kappa=\theta$. In particular $j(\kappa)<R$. Constants are cofinal in the ordinal ultrapower at regular $R$, so $j(R)=R$.
* For $C$ do the calculation inside $N$. There $C$ is inaccessible, the shorter extender code has rank below $C$, and constants are cofinal at $C$. Below each constant the representative count is less than $C$. Thus the ordinal ultrapower fixes $C$. The $\kappa$-closure of $N$ gives the same representatives and comparisons externally, proving $j(C)=C$.

At every position below $\delta$ the strings $j(B),l(B)$ agree by the factor equation. At $\delta$ the former says one and the latter zero. Indeed $N$ sees the true cardinals through $R$, while $M$ sees its own successor of $\theta$.

### Copying the positions

Write $j^i$ for $i$ successive applications to sets, with $j^0$ the identity. Write $M_i$ for the corresponding finite iterated target. Inside $M_i$ let $s_i$ be the embedding from the copied short extender, so
$$
s_i(j^i(x))=j^i(j(x)).
$$
For class maps this notation refers to the formula defining the map with its extender parameters. In particular $s_i$ acts on all ordinals. It has critical point $p_i=j^i(\kappa)$ and sends $p_j$ to $p_{j+1}$ for $j\ge i$. For $i\le j$ it takes the defining parameters of the $j$-th short copy to those of the next one. On ordinals this yields $s_i s_j=s_{j+1}s_i$. More explicitly, inside $M_i$ the $j$-th action is computed in the indicated further iterated target. Elementarity carries that target and its definition to the corresponding target one step later, giving the equality even for inputs outside the range of $j^i$.

Take full boards on the following ordinal intervals, indicated by their sets of one-bits.
$$
X=j^n(l(B))\quad\text{on }C,\qquad
Y=j^{n+1}(B)\quad\text{on }p_{n+1}.
$$
Put $q=\delta$ and $d=j^n(\delta)$. Then $p_n<d<p_{n+1}<R$. By applying $j^n$ to the first difference, the boards agree below $d$ and disagree there in the required direction. Also $X\restriction p_n=j^n(B)$ since $l(B)\restriction\kappa=B$. For $i<n$ the map $s_i$ sends this entire last set to $Y$ and sends its length to $p_{n+1}$. Restrict its point action to $p_n$. The first shift is $j$ on these points and $s_0^n(q)=d$.

The return $g$ is the factor $k$ copied inside $M_n$, restricted to ordinals below $p_{n+1}$. It takes $Y$ to $X$ and sends $p_{n+1}$ to $C$. Its critical point is $d$ and $g(d)=j^n(R)=R$, beyond all of $Y$. For well-ordered boards, “beyond” means above every position, with no maximum required.

### Why these maps preserve the searches

Full-board searches on an ordinal interval depend only on the given bit set and the order. They are absolute between transitive models with that interval and bit set. Induct on row maximum. All finite tuples below a given ordinal are present, the lower answers are already the same, and taking a least offer gives the same result. Also restricting to an initial part does not change its answers.

Apply elementarity to the full searches on $X\restriction p_n$ in the source of $s_i$, and on $Y$ in the source of $g$. The set-image identities just proved, together with absoluteness, give exactly the required reply equations. Section 2 finishes the proof. One embedding high enough for this fixed pair of restrictions works for every finite $n$.

## 4. The consistency lower bound

Let $S$ be ZFC with a separate axiom asserting existence of a $k$-subtle cardinal for each standard positive $k$. The lower proof has two parts. The reduction to Friedman's Lemma 5.3 is given here. From that lemma I use his published Part 5 argument in [*Finite functions and the necessary use of large cardinals*](https://arxiv.org/pdf/math/9811187), Annals of Mathematics 148 (1998), 803–893.

### The identities force regressive regularity

Set $E=\{p_0,\ldots,p_n\}$ in $Y$. The shifts take the given face in $X$ to all lists omitting one of the first $n$ slots, by the deletion calculation of §2. Identity on the common part gives the list omitting the last slot. Hence every $r$-tuple from $E$ is a row of $Y$ when $r\le n$.

Fix one search. Among rows on $E$ with the same order type, either no reply is below every entry, or every such row has the same reply below every entry. To see this, slide one occupied slot into a neighboring empty slot, moving all repeated occurrences together. The two arrangements come from the same row of $X$ by the maps omitting slots $i$ and $i+1$. For the last omission use identity. The row uses $p_i$, so a reply below its minimum lies strictly below $p_i$. Both maps fix that reply. Order preservation and the copy equations give regressiveness on both sides or neither. All placements of a fixed number of occupied slots are connected by such slides, since one can slide them left in order.

### Getting the exact finite recursion

Fix $r,p>0$ and a bounded existential rule $B_0$ in Friedman's $\mathrm{BEF}(r+1,r)$. In his notation an answer at $a$ is the minimum of $h(a)$ and those field elements $z<h(a)$ satisfying a Boolean combination of comparisons on
$$
(a,z,b_1,\ldots,b_k,f(b_1),\ldots,f(b_k))
$$
for some $k$ lower rows. For $z<h(a)$ the bound on the witnesses is exactly $h(a)$.

Use $n\ge\max(2,r,p,k+1)$ and $t=k+1$. The first lower row nominates $z$. Ignore its remaining coordinates and its reply. Use the other $k$ rows as the witnesses and accept exactly those order patterns satisfying the indicated comparisons, independently of their bits. Every field element below $h(a)$ is available via its constant row. Conversely every accepted offer provides legal witnesses. Induction on $h(a)$ identifies the two recursions.

Number the positions of $Y$ in increasing order. Its $r$-rows give a finite subset of $\mathbb N^r$ closed under reselecting coordinates, and the preceding paragraph gives Friedman's $\mathrm{Df}(B_0;A)$. Restrict to $p$ positions of $E$. This proves exactly Lemma 5.3, pp. 839–840. In the downstream proof Lemma 5.4 is elementary, Lemma 5.5 invokes 5.3, and the ensuing construction leads to Lemmas 5.84 and 5.90, the model and subtlety conclusions used for Theorem 5.91. I am using that argument in ZFC. I have not formalized it over PA or derived a converse to Friedman's Proposition A.

**Limit of this lower bound.** It ignores the colors and the return, using only the overlap, forward maps and recursive replies. It does not identify the strength of the full two-board condition. A design precedent is the project's supercompact [moving-points investigation](../../supercompact/finite-operations/supercompact-moving-points.md), which also uses the slide argument and Friedman's recursion. Here the rule uses ordinary colored positions. The proof must keep every auxiliary face in the initial domains, and the return comes from a factor map between two different views.

## 5. A second upper proof using two measures

We can reproduce the entire finite principle without requiring the bit strings to be actual cardinal predicates. The next proof explains the cost of leaving those bits free.

Let $U_0,U_1$ be distinct normal measures on a common cardinal $\lambda$. Choose a bit function on $\lambda$ whose two color classes are respectively large for $U_0,U_1$. On the full colored ordinal $\lambda$ compute all the reply functions for the given $n$. Work in a countable Skolemized expansion of the ordered colored set with these functions named. Skolem functions can be chosen by least witness.

### Two colors of indiscernibles

There are disjoint $C_b\in U_b$ of the respective colors such that increasing tuples from $C_0\cup C_1$ with the same color sequence have the same type over any finite tuple of parameters below both first entries.

Here are the details. For a fixed arity, color sequence, formula and fixed parameters, decide the truth value by successive ultrafilter quantifiers, using the measure specified at each place. Starting with a good prefix, the set of next entries preserving the decision is large for the corresponding measure. Thin each color class by diagonal intersection over the bounds of earlier entries. For a fixed bound there are fewer than $\lambda$ prefixes to consider, so completeness handles them all. This makes the decision uniform on increasing lists. For each parameter bound intersect the homogeneous sets for all smaller parameter tuples, formulas, arities and color sequences. A further diagonal intersection over the bounds gives the stated low-parameter form. One can also intersect both sets with a club of simultaneous accumulation points of the two thinned classes, using that normal measures contain clubs.

Choose successive blocks from these classes. For $j<n$ take two points $p_j<q_j$, both color one. For $j\ge n$ use three points $p_j<u_j<q_j$ of colors $1,0,1$ respectively. Continue the blocks through $\omega$. Leave between $p_n$ and $u_n$ enough unused points of the two classes to realize any finite color sequence. This is possible since each class is unbounded and $\lambda$ is regular uncountable.

Let $H$ be the Skolem hull of the entire sequence, and $H^-$ the hull obtained by omitting $u_n$ from the generators. With all finite subsets allowed as faces, the actual full replies restricted to either hull are its own replies. Indeed each nondefault minimum in the ambient order has witnesses in the hull by elementarity, including its reply value. Induction on maximum excludes spurious earlier values.

### The gap between the hulls

The key equality of ordered sets is
$$
H\cap u_n=H^-\cap q_n. \tag{1}
$$
For an element of $H$ below $u_n$, express it as a term. Replace the generators from $u_n$ onwards by later ones of the same colors avoiding $u_n$. The equation saying that the term equals the old value has that value and all earlier arguments as low parameters. Indiscernibility preserves it. This puts the value in $H^-$.

Conversely let a term from $H^-$ have value $z<q_n$. Its arguments through $p_n$ are low. If there are later arguments, replace the part starting at or above $q_n$ by a disjoint still later list of the same colors. The value remains $z$ by low-parameter indiscernibility. Now use indiscernibility on the equation of these two term values, with only the arguments through $p_n$ as parameters. Move the first list into the spare interval $(p_n,u_n)$ and the second list to the original first list. Thus $z$ is also a term value using generators or spare points strictly below $u_n$. Such a term value lies below $u_n$ provided $u_n$ was chosen in the club of closure points for the countably many Skolem functions. We impose this club when choosing $u_n$. The same closure argument covers a term with no later arguments. This proves (1).

### Putting the maps on common positions

On the full hull $H$, use the maps of terms induced by skipping block $i$ for $0\le i<n$. More precisely send each $p_j,q_j$ with $j\ge i$ to $p_{j+1},q_{j+1}$, fix the earlier pairs and send each $u_j$ ($j\ge n$) to $u_{j+1}$. These substitutions preserve colors and order on the generators. Indiscernibility makes them well-defined elementary maps of the hull into itself, with range in $H^-$. They fix everything below $p_i$ by the low-parameter version. Their copying equations hold on generators by the slot calculation, and hence on terms.

Use $H$ for $X$ and $H^-$ for $Y$. Relabel the latter in increasing order as follows. Keep its positions below $q_n$ unchanged. Give $q_n$ the common label $d=u_n$ and place the rest of this copy of the tail in fresh positions after $d$ and before the old position $q_n$ of $X$. This is just an ordered insertion. The return $g$ undoes the relabeling and includes the result in $H$. By (1) it fixes the whole common prefix. The bits at $d$ are zero on $X$ and one on $Y$, and $g(d)$ is above all the positions of $Y$.

For $s_i$ restrict the block substitutions to $H\cap p_n$, using the new target labels. Compositions whose intermediate values are below $p_n$ are unaffected there. The successive images of $q_0$ end at the new label for $q_n$, namely $d$. All searches were named on the original order, so their replies are preserved by the substitutions and by inclusion of the smaller hull. Apply §2.

No Mitchell ordering between the two measures was assumed. The two measures let a zero of one view and a one of the other have the very same earlier positions after restriction to hulls. This is the point where the finite data allow a different interpretation of the genuine extender calculation.

## 6. A control with no reuse of replies

Keep every condition except that $P$ can see just the positions of $a,b_1,\ldots,b_t$ and their bits. The earlier replies are hidden from it. There is an elementary construction, even though the maps still have to carry the least successful positions.

Use consecutive blocks of order type $\omega$. Begin both boards with a common fixed block, alternating from zero. After it take $n+1$ pairs of blocks $P_i,Q_i$ in both boards, then add one further block $T$ to $X$. Let $p_i,q_i$ be their first points. All the following blocks alternate bits starting with one except $Q_n$ in $X$, which alternates starting with zero. Set $d=q_n$. The shifts fix the initial block and send pairs to pairs as in the smallest picture, preserving offsets. The return sends $Q_n$ of $Y$ to $T$, preserving offsets, and fixes earlier blocks.

For any fixed ordering and bit pattern extending the current entries, take its distinct new places in increasing order in each gap between successive current entries, including the gap before the first. Equality to a current entry is handled directly. All lower entries must be below the maximum. Within a block the gap is unchanged by copying. A gap across blocks already contains an infinite alternating tail of the earlier block, so every finite bit list fits and the earliest placement is in that tail. The initial gap has the same property when the first entry is beyond the first block, since all maps fix the first block. Greedy placement in each gap simultaneously minimizes each new position among placements of that pattern. Hence the least possible nomination for each pattern, and then for any union of patterns, is preserved.

There is an explicit finite bound for §2 here. Start all seed positions at offset zero. Write $L=2n^2+2$. Going from a face to a greedy witness face, its largest offset increases by at most $L$, since at most $n^2$ new positions need placement. The maximum block index never increases. Within a run with unchanged maximum block, the offset of the greatest point in that block strictly decreases. If the run starts with all offsets at most $a$, there are at most $a$ steps before the next drop of block index. Including that drop all new offsets are at most $a+L(a+1)$. There are at most $2n+4$ blocks, and the same bound covers the final run. Thus all needed offsets are below $(L+1)^{2n+5}$. The maps preserve offsets. The finite rule without earlier replies has a uniform elementary bound, even when all patterns are required simultaneously.

### A second control. Single positions, with full recursion

If $r=1$ throughout, the same two-board problem has witnesses with $O(n^3)$ positions, even allowing every $t\le n$ and all earlier replies. The following proof is independent of the block argument.

Build an alternating binary prefix. Fix one search for the moment. After $m$ positions, numbered $0,\ldots,m-1$, write $v_b(m)$ for the least offer that would be made to a new position of bit $b$, using $\infty$ if there is no offer. As $m$ increases each of these two quantities is nonincreasing. The new position is strictly above all the previous entries and replies. Thus an offer already made stays available to any later position of the same color.

Put $K=2n$. If the vector does not change during $K$ consecutive alternating positions starting at $m$, it stays unchanged under *any* continuation after them. To prove this, suppose a later position produces a first strict improvement when added to the available witnesses. Among the at most $t$ distinct witness positions at or above $m$, move the ordered color sequence to its earliest occurrence in the alternating block. It fits, and each new position is at most the old one. During the stable run a reply at any such position is either that position itself or a fixed position below $m$, determined by its bit. This is still true up through the first improving witness, whose own reply was computed before it became available. The move therefore preserves the entire pattern and can only lower the nominated position. The improvement would already have occurred by the end of the block.

On the infinite alternating string, the first change if any occurs by time $K$. The component that first becomes finite can change at most $K$ times in total, counting that first change, since its new value is below $K$. Until the second component becomes finite, there are at most these $K$ changes, with gaps of at most $K$ before any further change. Thus the second component, if ever finite, first becomes finite by time $K(K+2)$ and changes at most that many times in total. This includes simultaneous first changes. So a common alternating prefix of length
$$
K\bigl(K+K(K+2)+1\bigr)
$$
contains a stable block for every search. This is a uniform bound, independent of the number of patterns.

Place the elementary pair diagram from §1 after this prefix and fix the prefix under all maps. Every subsequent reply for every search is the current position or one of two fixed prefix positions according to the bit. The maps preserve these replies. This proves the claim.

For a very small example take $n=2$ and test only $r=t=1$. Prepending the fixed bits $010$ to the smallest picture gives the two strings $0101111101$ and $010111111$. They pass all 4,096 tests. Indeed a pattern has two choices each for current and witness bit, and the witness reply is either the witness itself or a strictly earlier position of one of two colors. Thus there are twelve possible patterns and $2^{12}$ sets to test. The checker also verifies that shorter alternating prefixes starting from zero fail for this particular diagram.

## 7. What this resolves and what it leaves open

The previous obstruction forced infinitely many labels when one fixed bit at the list $21$ had to survive all copies. Here one earlier bit is moved through $n$ steps to the very first split, and it is copied back to a later position. This is a different finite question. There is no single total left-distributive operation on arbitrary histories. The law applies on the specified initial parts.

The condition doing demonstrable proof-theoretic work is the reuse of the least successful observation as an input to another search. The lower proof is explicitly Friedman-based. The shifts and the recursive search alone already supply that part. I do not have a proof that $F$ exceeds the finite subtle hierarchy, or even that the return raises the consistency strength. The upper proof from two measures makes a calibration near a strong cardinal unlikely for this exact formulation.

The second upper proof reveals a precise weakness. After the first discrepancy, the order of the tail can be relabeled independently of the other board. A useful next test would keep *two* return maps with a common target, with the position chosen by the first required to be read by the second at its actual target label. It would have to prevent independent insertion of the two tails and have a direct finite closure argument. No assertion about that variant is used here.

### Checks and sources

The companion program `check-moving-extender-observations.py` checks the shift equations, the slot argument, the two-board diagram, all 4,096 effective unary single-witness searches on a small example, and finite samples of the block construction with earlier replies hidden. It does not verify the infinite embedding or consistency arguments. The displayed proofs are drafts for review. I have no priority claim for the principle.

* Harvey M. Friedman, [*Finite functions and the necessary use of large cardinals*](https://annals.math.princeton.edu/articles/13028), especially [Lemma 5.3 and the rest of Part 5](https://arxiv.org/pdf/math/9811187).
* Joel David Hamkins, [*Gap forcing*](https://arxiv.org/pdf/math/9808011), Lemma 9, for closure of short strongness ultrapowers.
* For the broader comparison, Trevor M. Wilson, [*The large cardinal strength of Weak Vopěnka's Principle*](https://arxiv.org/abs/1907.00284), studies an infinite algebraic characterization using extenders and bounded projections. Our finite rule has no reconstruction theorem for extenders.
