> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rank-exact-cover, commit 7c345ed10832, path jobs/2026-12-30-rank-exact-cover/Exact-Cover-simplified.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped, a passage referring to private messages cut and its neighbours restated. Not peer reviewed.

# Exact and Cover with the top color hidden

29 December 2026 · Finite statements and paper proofs

**Result.** Section 1 gives a single-parameter, nonrecursive formulation of each of the two principles in *Return-maps.md*. The reductions in §§2–4 work in PA. Section 5 gives a shorter copy rule with the same known large-cardinal upper bounds. Its converse is open.

## 1. The whole question

For every integer $n\ge 2$, find the following finite objects. Write $0$ for the least point of the chain.

**Rows.** On a finite chain, a card is a nonempty strictly increasing partial map $f\le\mathrm{id}$, of height $h(f)=\max\operatorname{dom} f$. Identify points $p$ with the singleton loops $\{(p,p)\}$. Only these cards may fix their height. Take a family $D$ of $n$-tuples of cards. For each row in $D$, every row formed by choosing entries independently from its cards and their heights must also belong to $D$. Row height is maximum entry height.

**Colorings.** Color each row $u$ by a point $c(u)\le h(u)$. Stack $u$ above $n$ rows $v_1,\ldots,v_n$ of strictly smaller height, allowing repeats. Hide $c(u)$. The pattern records the joint order, with ties, of all card heights, visible colors, and the results of applying each displayed card once to each displayed height or visible color. Record undefined entries separately. Keep the slots in order. No card identities are recorded.

A coloring is **supported** if each $u$ with $c(u)<h(u)$ tops a stack with $h(v_1)=c(u)$ such that **every** stack of that pattern satisfies
$$
 c(u')\le h(v'_1).
$$

**Copy.** Mark $a$ and $2n$ points on each side of it. Write $H$ for all $4n+1$ marks and $b=\max H$. An increasing injection $x$ on the points through $b$ fixes everything below $a$ and sends $a$ above $b$. Assign each card used through height $b$ a copy of height $x(h(f))$, with
$$
 (xf)(xz)=x(f(z))\qquad(z\le b)
$$
including agreement on undefinedness. Every row $u$ through height $b$ must copy entrywise to a row $xu$.

**Return.** Take a card $R$ of height $x(b)$, fixing everything below $a$, with range below $x(a)$.

* **Exact** requires $R=x^{-1}$ as partial maps.
* **Cover** requires $\operatorname{ran}x\subseteq\operatorname{dom} R$.

Include every row over $H\cup x[H]$ and the cuts $R\upharpoonright[0,x(p)]$ for $p\in H$, $p\ge a$, with arbitrary mixing and repetition.

**One board must work for every supported coloring.** Require
$$
 c(xu)=x(c(u))\qquad (h(u)\le b).
$$
On strictly increasing rows of marks containing $a$, the color below the first entry, or a blank if there is none, must depend only on the position of $a$.

That ends the statement. In particular there is no input predicate, certificate of a computation, or distinguished coloring. The finite check is primitive recursive. The choice of board precedes the quantifier over colorings.

### A small example of support

Take $n=2$, points $0,1,2$, and every plain pair as a row. Color a pair by its minimum. For $(1,2)$ one supporting stack has lower rows $(1,1),(0,0)$. The visible pattern forces the height of the first lower row to be the smaller entry upstairs. The same reasoning works on every unequal pair, repeating the first lower row when needed. The justification is a statement about all occurrences of the pattern. The top color plays no part in deciding which occurrences match.

## 2. Why hiding one color works

Temporarily pick any set $T$ of visible patterns. In ascending order of height put
$$
 c_T(u)=\min\bigl(\{h(u)\}\cup
 \{h(v_1): (u,v_1,\ldots,v_n)\text{ has pattern in }T\}\bigr).
$$
Only stacks as defined above are considered. The visible colors are already available because all lower rows have strictly smaller height.

**Lemma.** On a fixed board the supported colorings are exactly the $c_T$.

For the forward implication take $T$ to consist of the patterns chosen to support the drops of $c$. In the table computed with $c$, every accepted bid at $u$ is at least $c(u)$, and one attains $c(u)$ whenever it is below the default. Thus $c$ satisfies the displayed recursion. Induction on height gives uniqueness. Conversely, for $c_T$ choose any attaining stack for each drop. Its pattern is in $T$, so it never bids below the color of any row on which it occurs. This proves the lemma.

This supplies two simplifications at once. One only has to build a board for finitely many tables at a given $n$, and the final statement can forget the tables. Hiding the top color is essential to the induction.

## 3. From the original questions to §1

For reference, the old problem takes positive $r,t,k$ and **one** order test. Its rows have length $r$, lower lists have length $t$, and it marks $k$ points on each side of $a$. An accepted list bids the height of the first letter of its first row. A row takes the least bid or its own height by default. Plain points are separate from labelled maps at height $p$, which can be any strictly increasing partial maps on $[0,p]$ below or on the identity. The test sees map flags, heights, lower scores and single evaluations as in §1. It cannot compare labels. Coordinate closure, the mixed rows, copy and return have the same meanings, with an injective kind-preserving action on old labels. Regularity is required on **all** plain marked words of each order type relative to $a$. The score below $\min(a,\min u)$, with a blank otherwise, must be constant on that type.

### A single board for all patterns

Fix $n$. List all the sets of visible patterns $T_i$ of §2. Use $\ell\ge1$ bits to name an index. In the original question take
$$
 r=n+1+\ell,\qquad t=n+1,\qquad k=2n+1.
$$
Use just one test, defined below. Call a labelled map usable if it is defined at its height and strictly lowers that point. Plain letters are always usable. A plain letter acts as a singleton loop when computing a pattern, so every comparison in §1 is available.

For a usable $n$-tuple $u$ let a **code** consist of $u$, then a plain $q$ strictly below all its heights, then the bits of $i$ written with the two plain points $q,h(u_1)$. Keep $u$ in the new domain if some such $q$ occurs together with its letters in one old row. By coordinate closure this gives every index with that anchor. The anchor is allowed to vary from row to row. The new domain is closed under the required choices of entries. Its old part copies using $x(q)$ as anchor.

On a current code for $u,i$, require the last $n$ lower rows to be codes of $v_1,\ldots,v_n$ for $i$, with arbitrary valid anchors. Apply $T_i$ to the payloads and their lower scores. Require the first lower row to be plain constant at $h(v_1)$. That row is available by coordinate closure. This is exactly the desired nomination, and code height is payload height. Induction gives score $c_{T_i}(u)$ for **every** code of $u,i$. In particular all these scores commute with the same copy.

There is a trap in reading regularity off codes. The low anchor would lower the cutoff. Use the following second case of the very same test.

On a plain increasing payload $u$ followed by a plain $Q>\max u$ and the bits of $i$ written with $Q,u_1$, require the second lower row to be a code of $u,i$ and the first to be plain constant at its score. Ignore any remaining slots. The constant row exists because every score is a letter height somewhere, either in the row itself or in an attaining list. Both required rows are below $Q$. The score of this new row is exactly $c_{T_i}(u)$. Reject all lists in cases not specified.

Drop the least and greatest marks, using the least as a common low anchor for the remaining mixed rows and the greatest as $Q$ for the plain comparisons. All required rows exist by the original mixed cube. The new comparison rows for fixed $i$ and fixed position of $a$ have the same order type relative to $a$, and minimum $\min u$. Old regularity therefore gives the last line of §1. Restrict the copy to the new last mark and the return through its image. Both versions of the return condition survive.

### Removing labels

Replace points by loops. At a map letter the strict drop at the top distinguishes it from a point. On old points the property of being usable is preserved in both directions by the copy law. The required return cuts are usable since their inputs at the top are at least $x(a)$ and their values are below $x(a)$.

Below $a$, merge letters with the same graph. Copying preserves those graphs exactly. Such a merger never changes a score. Any lower list in the quotient lifts row by row, and equal payloads give the same pattern against every lower list. Induction on height proves the claim simultaneously for all tables.

For the remaining letters that must be distinct, insert a finite block of unused points **below the entire chain**. Extend $x$ and $R$ by the identity there. For each old map label of height at least $a$ put a different single loop from this block into its graph and that of its copy. These pairs of labels are disjoint because the copied heights exceed $b$. Each designated return cut gets the entire block of loops. There is no conflict. At its top $x(p)$ a return cut takes a value in $[a,x(a))$, since it fixes everything below $a$ and is strictly increasing. A copied old map takes a value in $\operatorname{ran}x$ at that input. These two sets are disjoint. Give any remaining auxiliary labels their own loops, using a block of at least two points and large enough for all choices.

The new bottom points are never row heights or scores, hence are invisible to all the patterns. Graphs remain increasing. The new copy commutes on these inputs too. No tags appear in the statement. This finishes the construction of §1.

## 4. Back to the original questions

Fix an old input $r,t,k,B$. Choose $n\ge\max(r+2,t+1,k,2)$. Let $P(u)$ append copies of the plain height of the first letter of an $r$-word $u$ out to length $n$. Use the domain
$$
 E=\{u:P(u)\in D\}.
$$
It has coordinate closure. Interpret loops as plain points and other cards as map letters. On any displayed card the evaluation at its own height detects this distinction. A copy of a loop is forced to be a loop. The action on old cards is injective, since the original graph is recovered by restricting the image to copied inputs and pulling it back. Only occurring letters need to be retained, together with the plain point at every height.

Use the first $k$ marks above $a$, any $k$ below, and $a$ itself. Let $b'$ be their last mark. Restrict $x$ through $b'$ and $R$ through $x(b')$. The mixed rows persist by padding. Write $s$ for the wanted old score on $E$.

One pattern table on $D$ computes $s$ on padded rows. On $P(u)$ require lower rows $2,\ldots,t+1$ to be $P(v_1),\ldots,P(v_t)$. Apply $B$ to their unpadded data and scores. Require the first lower row to be plain constant at the height of the first letter of $v_1$. Ignore unused slots. This gives exactly the old bids by induction. The table reads only permitted comparisons. Thus $s(xu)=x(s(u))$.

For each old order type $\tau$ relative to $a$, use this same table with one extra case, disjoint from the padded rows. For a strictly increasing plain row $Y$, project the first $d$ entries to an $r$-word $u$ according to $\tau$, where $d$ is the number of distinct points in the word together with $a$. The position occupied by $a$ in that sorted union is part of the recipe, so the test needs no named point. Require the second lower row to be $P(u)$ and the first to be plain constant at its score. This reads only plain heights and scores. It gives $Y$ color $s(u)$ whenever $Y$ is the sorted union followed by sufficiently high filler marks.

Indeed $d\le r+1<n$, and at least $2n-k\ge n$ spare marks remain above $b'$. The lower padded row has strictly smaller height. The required constant exists by closure. For each fixed type those $Y$ contain $a$ in a fixed position, and $\min Y=\min(a,\min u)$. Section 1 gives exactly the old regularity. The padded calculation is identical for every choice of extra case, so all types are handled on the same board.

All table listings, row operations and height inductions in §§2–4 are finite and formalizable in PA. No uniform upper bound on the size of the unknown board is used.

## 5. A shorter rule for copying

There is an attractive further change. Move **both ends of each arrow** to obtain the entire copy.
$$
 xf=\{(x(i),x(j)):(i,j)\in f\}.
$$
The assignment of copies is gone. Write $L$ for this version, separately for Exact and Cover. It implies §1 immediately. A proof in the other direction is missing.

### A seven-point check

Here is why one cannot simply erase the extra arrows in the original proof. Use the old one-test formulation with $r=t=k=1$, all plain rows on $0,\ldots,6$, marks $0,1,3$ and $x=(0,4,5,6)$. Include the two inverse cuts at 4 and 6, and the two rows
$$
 m=\{(0,0),(1,1),(3,2)\},\qquad
 m'=\{(i,i):0\le i\le4\}\cup\{(6,5)\}.
$$
Copy $m$ to $m'$. A lower plain $v$ bids on a map $f$ precisely if $v<f(h(f))$ and $f(v)$ is undefined. Plain current rows take no bids.

Both $m$ and $m'$ default, scoring 3 and 6 respectively. All plain scores are their heights, so the copy and regularity conditions hold. Replacing $m'$ by the literal image $\{(0,0),(4,4),(6,5)\}$ lets $1$ win. This refutes a proposed transformation of a given witness. It does not separate the quantified principles.

### Optional additional simplification of the row family

In $L$ one may also drop **all** coordinate closure if the pattern additionally records equality of the displayed cards. Call the changed pair $L'$. Here is a direct reduction from $L'$ to the old questions, in the sense that a witness to $L'$ yields the required old witness.

Use §4 with $n$ also at least $1+t(2r)^r$. Keep $u$ precisely when $P(w)\in D$ for every length-$r$ reselection $w$ from the cards of $u$ and their heights. This family is closed under reselection and literal copying. To admit a lower $P(v_i)$, require all these padded rows for $v_i$ among the lower slots, putting $P(v_i)$ itself first in its group. There are at most $(2r)^r$ slots per group, with repetition. Equality of cards checks the selected entries, while plain height replacements are recognized at their tops. All these rows are strictly lower. Evaluate $B$ on the designated rows and ignore the extra colors. The nominating constant row is among the available reselections. On the marked probes the full mixed cube supplies all the needed padded rows. If a probe needs a constant at a nondefault score, an attaining valid lower row supplies it. Thus §4 goes through.

There is a reason to keep the one-line closure of §1. It avoids adding equality of whole cards to the pattern. I would keep §1 as the reference formulation and use literal copying as the simpler new candidate.

## 6. Why literal copying keeps the original upper bounds

This argument proves the following implications over ZFC for both $L$ and $L'$.

| Hypothesis | Finite conclusion |
| --- | --- |
| A strongly compact cardinal | Cover with literal copying |
| A supercompact cardinal | Exact with literal copying |

The extra work for Exact is to keep **every old card small**. For an elementary embedding $j$ of critical point $\kappa$, a graph $f$ of size below $\kappa$ satisfies $j(f)=j''f$ by applying $j$ to an enumeration. For larger graphs this equality is unavailable in general.

### Allowed cards on ordinal segments

Use [Hamkins, *The Lottery Preparation*, Theorems 1.7, 1.8, 1.12 and 1.13](https://arxiv.org/pdf/math/9808012). In a fast function extension the appropriate cardinal property persists, and a function $g:\kappa\to\kappa$ has the corresponding Menas property. Fill undefined entries with zero. An arithmetic conclusion obtained in this extension holds in the ground universe by absoluteness. Put
$$
 C=\{\alpha\le\kappa:g''\alpha\subseteq\alpha\},\qquad
 d(p)=\max(C\cap(p+1)).
$$
The maximum exists since $C$ is closed and contains 0. On an ordinal segment use all loops, all other cards of §1 of size strictly below $d(p)$ at height $p$, and all rows. Every card has a largest input. Each of the finitely many tables, including those seeing card equality, is evaluated by transfinite recursion. The computation commutes with restricting the top of the board.

Use $a=\kappa$. On a sufficiently large preliminary segment ending at $\Theta$, choose $2n$ marks above $\kappa$ and $2n$ below with the regularity in §1 for all tables. Here are details. For each possible number of high entries, color the increasing tuples of high ordinals by the table of all resulting colors on increasing rows containing $\kappa$, with arbitrary low entries, truncating values at $\kappa$. There are at most $2^\kappa$ colors. Finitely many applications of the Erdős–Rado partition theorem give the high marks, choosing the starting size backwards from the desired size. With these fixed use a normal measure on $\kappa$ for the low coordinates. A function on increasing low tuples whose value is below the first entry or blank is constant on all such tuples from a measure-one set. For a fixed nonempty prefix, completeness chooses a constant on a measure-one tail, since there are fewer than $\kappa$ choices. Diagonal intersection over prefixes grouped by maximum and induction reduce to normality for one coordinate, treating the blank separately. Intersect the finitely many measure-one sets. With no low entries the truncated high table already suffices. Truncate the preliminary board at the last mark $b$.

### The larger board and its return

Fix a cardinal $\lambda>\Theta$. In Cover take the Menas ultrapower by a fine $\kappa$-complete measure on $P_\kappa\lambda$, so for $Z=[\mathrm{id}]$,
$$
 j''\lambda\subseteq Z,\qquad |Z|^M<j(g)(\kappa)<j\kappa.
$$
In Exact take a $\lambda$-supercompactness embedding with $j(g)(\kappa)>\lambda$. In either case $j(g)(\kappa)>\Theta$, since $Z$ in the first case contains $\lambda$ distinct elements. Thus $\kappa\in j(C)$ but $j(C)\cap(\kappa,\Theta]=\varnothing$, and $j(d)$ agrees with $d$ through $b$.

Write $J=j\upharpoonright(b+1)$. The image board has exactly the old cards at old heights. Below $\kappa$ this follows by critical point, and above it up to $b$ both models use exactly the graphs of size less than $\kappa$ subject to the same card conditions. The ultrapowers contain all sequences of fewer than $\kappa$ ordinals, by combining representatives. Consequently the earlier scores agree, and elementarity gives
$$
 c_T(ju)=j(c_T(u))
$$
for every old row. On its cards $j$ acts literally on the endpoints of the arrows.

In Exact, $J$ belongs to $M$ by closure, and $J^{-1}$ has size below $j\kappa$ there. In Cover use
$$
 Z_0=(Z\cap(j(b)+1))\setminus[\kappa,j\kappa).
$$
Invert its increasing enumeration. The indices are below $j\kappa$ since it is a cardinal in $M$ and $|Z_0|^M<j\kappa$. Keep indices below $\kappa$ unchanged and send each larger index $\xi$ to $(b+1)+\xi$ by ordinal addition. These values lie strictly between $b$ and $j\kappa$, and their inputs are at least $j\kappa$. The resulting map $R$ fixes everything below $\kappa$, covers $J[b+1]$ and has range below $j\kappa$. This adjustment will prevent unwanted new old points in the finite cut.

In both cases the required cuts through $j(p)$ for high marks and $p=a$ are cards because $j(d)(j(p))=j\kappa$ and each cut lowers its top.

### The finite cut

In the image board start with all mixed rows. Close under coordinate reselection and plain height replacement. For every retained row and every table, choose one attaining lower list whenever the score drops, and close the new rows in the same way. This gives a finite family $D_0$. The bundle of reselections of one row is finite and closed. Each next generation of bundles has strictly smaller maximum height, so the finitely branching construction terminates.

Add all images of old rows of $D_0$. These already have attaining lists by copying their old lists. An added row still at old height was fixed, since all its entries were below $\kappa$. Thus the resulting family $D$ is closed and contains the copies of all its old rows.

Let $Y_0$ contain the finitely many card heights in $D$ and every defined value of each retained card on these heights. These include all inputs needed to check a pattern, since each nondefault score is attained. For each pair of distinct retained cards keep both endpoints of one arrow in their symmetric difference as well. This preserves equality tests. Now set
$$
 X=(Y_0\cap[0,b])\cup J^{-1}[Y_0],\qquad
 Y=Y_0\cup J[X]\cup R[J[X]].
$$
Then $Y\cap[0,b]=X$ and $Y\cap\operatorname{ran}J=J[X]$. In Exact the return values added are precisely $X$. In Cover each added value is either a fixed point below $\kappa$ or lies strictly between $b$ and $j\kappa$, outside the image.

Restrict each retained graph to $Y\times Y$. Its top arrow survives. For an old graph $f$ one now has
$$
 j(f)\cap Y^2=(J\times J)[f\cap X^2].
$$
This is where it matters that every old card was small and that preimages were added to $X$. All inverse or cover cuts survive. Every tested pattern is unchanged by induction on height, including the patterns of lists never selected. The attaining lists are present. Hence the finite board has exactly its intended scores for all tables. Renumber $Y$ increasingly. This proves both upper bounds.

## 7. A different approach that removes the small-color condition

Here is a second strengthening, for comparison. It replaces the last line of §1 by additional copies, each with its own inverse in the same rows. It works with literal copying. It costs more words but brings the two requirements closer together.

For each increasing marked row $A$ containing $a$, let $B$ be the rightmost such row with $a$ in the same position. Thus choose the largest possible entries on each side. Require a strictly increasing partial map $\sigma_A$ above or on the identity, with domain
$$
 [0,\min A)\ \cup\ A\ \cup\ \{c(A): c\text{ supported}\},
$$
fixing the first interval, sending $A$ onto $xB$ and satisfying $\sigma_A(c(A))=c(xB)$ simultaneously for every supported coloring. Include all $\sigma_A^{-1}$ among the cards in the mixed cube. These auxiliary inverses are exact in both versions. The original difference at the main return remains.

**Reduction.** For a fixed slot of $a$ the point $c(xB)$ is common. It is below $\min(xB)$ exactly when $c(A)<\min A$. In that case the fixed initial interval gives $c(A)=c(xB)$. Thus the old small-color condition follows.

**Upper bound.** In §6 additionally homogenize the finite order diagrams of all the scores and marked coordinates, including comparisons between the scores of any two increasing rows. This uses tuples of length at most $2n$ on each side. In the high step store all finite comparisons for all low parameters along with the old truncations. There are still at most $2^\kappa$ colors. Leave an uncountable homogeneous high set by increasing $\Theta$ in advance. In the low step add the finitely many ordinary finite colorings of low tuples to the normal-measure argument. Keep room for infinitely many intermediate choices between consecutive selected marks on each side.

For a single row this gives an order isomorphism $y$ from its entries and all its table scores to those for $B$, fixing every score below the first entry. Extend by the identity below that entry. No score decreases in passing from $A$ to $B$. To see this, increase one coordinate at a time, rightmost first on each side. If a particular table score decreased at one step, the homogeneous comparison for the union of the two tuples would give the same strict decrease for every pair of intermediate choices in increasing order with the other entries fixed. An infinite descending sequence of ordinals would result. Hence $y$ lies above or on the identity.

Use $\sigma_A=J\circ y$ on this domain. Its inverse is an initial identity segment of length at most $\kappa$ together with finitely many pairs. It belongs to the target, fits below the size bound $j\kappa$ at its top, and lowers that top. Include these inverses when starting the finite cut. The finitely many exceptional endpoints are marks, copied marks, or attained scores on the specified rows. The fixed initial segments restrict to the required finite initial segments. By §2 all colors in the finite statement are accounted for, so there are exactly the required domains after restriction.

This route avoids assuming a second large cardinal for the additional copies. It also shows what one pays for eliminating the explicit regularity clause. The extra copies have much smaller domains than the main one.

## 8. Checks and choices

Two earlier simplification efforts in the project guided this one. The [UNF variants](../../unf/table-variants/README.md) separate reversible changes of a statement from stronger questions that need their own proofs. The [RW simplifications](../../rw/three-questions/STATEMENTS.md) suggested asking how much information the finite statement must reveal.

* **Computational check.** On all nine plain pairs from $0,1,2$, the height bounds allow 1,944 colorings. For each coloring I discarded every pattern occurring with $h(v_1)<c(u)$ and checked that each drop still had an attaining pattern. Exactly 507 passed. In every passing case, taking one surviving attaining pattern per drop and recomputing from the bottom reproduced the coloring. The seven-point calculation in §5 was also checked directly. These checks concern examples.
* **What is essential in this proof.** A positive justification at a drop and a global restriction on where its visible pattern occurs together recover the scoring rule. Hiding the earlier colors as well would lose the recursion. Exposing the top color would let a pattern certify its own conclusion.
* **Which statement to use.** Section 1 for equivalence, literal copies in §5 for a fresh attempt at a lower bound, and §7 if the goal is a statement formulated entirely through copies. Encoding the original tables as words or changing the procedure into a two-player game did less to reduce the mathematical content.
* **Limits.** These are paper proofs. Equivalence transfers the earlier bounds to §1. The same old lower bound transfers to the stronger questions by implication. That argument uses just the plain fragment. Nothing here separates Exact from Cover, establishes a compactness-level lower bound, or proves that literal copying follows from the original statements.

