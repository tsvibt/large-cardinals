> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rank-exact-cover, commit 7c345ed10832, path jobs/2026-12-30-rank-exact-cover/Strength.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for three upper bounds, which are checked by a second reader (Claude, claude-opus-5-6), assuming published theorems of Baumgartner and of Erdős and Rado: separated Rank Exact at order n from one (n+1)-subtle cardinal (sections 2 to 5); Rank Exact and Rank Cover from U, and over ZFC from Σ⁰₁ soundness of T (section 6); Crossed Matchings with 2k+1 marks from one (2k+1)-ineffable cardinal (section 7). The lower bound Con(T) stays draft. Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-ec-xm-subtle-upper-summary.md](../../../reviews/2026-12-31-claude-ec-xm-subtle-upper-summary.md), for those three bounds only.

# How strong are Exact and Cover?

30 December 2026 · Paper proof, without a proof-assistant check

**New upper bound.** A single $(n+1)$-subtle cardinal suffices for the order-$n$ instance of **separated Rank Exact**. Consequently the whole main family falls in the same interval between consistency and 1-consistency as the finite-functions problem. The old supercompact and strongly compact proofs still give sufficient hypotheses. They substantially overestimate what is needed.

Use the two theories

* $T=\mathsf{ZFC}+\{\text{there is a }d\text{-subtle cardinal}\}_{d=1,2,\ldots}$, a recursive scheme,
* $U=\mathsf{ZFC}+\text{“for every positive integer }d\text{ there is a }d\text{-subtle cardinal”}$, with one quantified axiom.

Write $1\text{-Con}(T)$ for arithmetical $\Sigma^0_1$ soundness. For each main principle $P$ we obtain

$$
 U\vdash P,\qquad
 \mathsf{ZFC}\vdash 1\text{-Con}(T)\ \longrightarrow\ P\ \longrightarrow\ \operatorname{Con}(T).
$$

The upper bound here is new to this investigation. The rightmost arrow uses Friedman's published argument as specified below. The scheme and the single quantified axiom must be distinguished. If $T$ is consistent it cannot prove $P$, even though it proves the existence of the required finite board at each fixed standard order.

My guess is that the main formulations have the same strength, plausibly $1\text{-Con}(T)$. The proof leaves both a reversal to 1-consistency and equivalences between the different formulations open. In particular it gives no implication from Cover to Exact over PA. The guess depends in part on how sharp Friedman's lower argument is for this fragment.

## 1. Which principles?

Use the [rank definitions and finite conversion](Rank-Exact-Cover.md), [one-expression reductions](One-rank-expression.md), [original return maps](Return-maps.md), [supported rows](Exact-Cover-simplified.md) and [pointed faces](pointed-faces.md). With the star meaning that each set is separated, the following reductions are available over PA, for each suffix Exact or Cover.

$$
 \mathrm{Rank}_*\ \Longleftrightarrow\ \mathrm{Selectors}_*,
 \qquad
 \mathrm{Rank}_*\ \Longrightarrow\ \mathrm{Rank}\ \Longrightarrow\ \mathrm{Selectors}
 \ \Longrightarrow\ \mathrm{Bids}\ \Longrightarrow\ \mathrm{Original}.
$$

The separated selector-to-bid reduction also preserves separation. Original is equivalent to the supported-row and pointed-face formulations. Exact implies Cover throughout. The [two rank games](rank-games.md) describe the coloring calculation on the same board. The proof below also applies directly to literal copying as explained in §6. Separate families are discussed in §7.

## 2. Use full boards with a simple size cutoff

Fix $n\ge 2$. By the Baumgartner results in [Friedman 1998, §2, Theorems 2.1–2.3](https://arxiv.org/pdf/math/9811187#page=15), an $(n+1)$-subtle cardinal gives an $n$-ineffable $\kappa$. This $\kappa$ is strongly inaccessible and in particular $\kappa^{<\kappa}=\kappa$. We use $n$-ineffability to choose the low marks and ordinary ineffability to obtain a small elementary embedding. These two applications can use different homogeneous sets.

On a segment of ordinals use the auxiliary full board of [Rank, §4.1](Rank-Exact-Cover.md) with $q=4n+3$ vertices per face at most. The middle point is $a=\kappa$. Replace the cutoff in that note by

$$
 d_\kappa(p)=\min(\kappa,|p|).
$$

Every point vertex $p$ is available with the single operation $p\mapsto 0$. A nonpoint vertex at $p$ consists of the increasing matching between two equally ordered sets $D,L$ with maxima, sending $D$ to $L$, where

$$
 \max D=p,\qquad 0<\min L\le\max L<d_\kappa(p)\le\min D,
 \qquad |D|<d_\kappa(p).
$$

It also acts by the identity below $\min L$, and is undefined elsewhere. Use all such vertices and all nonempty faces of size at most $q$. A diagram records the vertices, memberships in the displayed faces, maxima, lower colors and 0, closed under the displayed operations with order and undefinedness. It omits the current color. Each operation can act strictly at most once on a descending path. Thus the diagrams seen by a face and at most its size many lower faces have a bound depending only on $q$. There are finitely many tables, even on the transfinite board. For each table calculate the minimum of the height and all offered generated points over the allowed lower lists. These calculations are absolute for a fixed board and unchanged on restricting to a prefix.

Choose $n$ high marks above $\kappa$ on a long preliminary segment. For each high tuple of length at most $n$ record all table values on plain marked candidates consisting of that tuple, $\kappa$ and any at most $n$ lower ordinals, truncating at $\kappa$. There are at most $2^\kappa$ possibilities. Finitely many applications of Erdős–Rado, with sizes chosen backwards, give simultaneous homogeneity. This step takes place in the ambient universe with no upper restriction on the initial segment length.

For each positive low arity $s\le n$, high choice and table, record the color if below the first low point and a blank otherwise. To homogenize all these functions at once on a stationary set, on an increasing $n$-tuple take the vector of the answers for its first $s$ entries for every such function. Code the vector below the first point on a club of infinite ordinals closed under a fixed finite-tuple coding function, using separate tags for blanks. Apply $n$-ineffability to the singleton of the code, using the empty set off the club. On the homogeneous stationary set intersected with the club, singleton coherence forces equality of the codes. Extend any shorter tuple on that set by a tail to obtain agreement for each arity. Take $n$ low marks there. Zero low points are handled by the high truncation. For each marked face size the regressive value or blank depends only on the position of $\kappa$, as required.

Truncate at the last mark $b_0$. The only apparent obstacle is that $b_0$ may be very large. The next step removes it.

## 3. Shrink the old board before copying

Choose a sufficiently large regular $\chi$ and $X\prec H_\chi$ of size $\kappa$, closed under sequences of length $<\kappa$, containing the board, all calculations, the marks and every ordinal through $\kappa$. Such a hull is obtained by alternating Skolem closure and adjoining short sequences in a chain of length $\kappa$. Let $\pi$ be its transitive collapse and put $b=\pi(b_0)$. Then

$$
 \kappa<b<\kappa^+.
$$

**Claim.** The collapsed board is exactly the ambient full board through $b$ for the same cutoff $d_\kappa$, and its table scores are the true scores there.

For $p<\kappa$ everything relevant at that height is fixed. On the interval beginning at $\kappa$, the original cutoff was constantly $\kappa$ and the actual new cutoff is also constantly $\kappa$. An old strict graph belonging to $X$ has all its pairs in $X$, by an enumeration of length $<\kappa$. Its collapse is therefore an allowed graph. Conversely lift any allowable strict graph through $b$ by replacing its endpoints with their unique preimages in $X$. This is a list of fewer than $\kappa$ pairs of elements of $X$, so it belongs to $X$ and is a legal graph there. The initial identity is determined by a fixed ordinal below $\kappa$. All finite faces of these vertices occur. Thus there is full agreement on the board. The recursion in the collapse agrees with the external recursion by induction on height, since every finite list of lower faces occurs and all diagram computations are absolute. This proves the claim. Regularity of the collapsed marks follows by elementarity and preservation of their displayed order and scores.

The collapse need not compute all cardinals correctly. The cap at $\kappa$ is essential in the preceding argument. Also, a bijection from $\kappa$ onto $b+1$ need not belong to this first collapse. We choose a **second** model after shrinking.

## 4. Obtain an embedding with the whole inverse

Choose in the ambient universe a surjection $e:\kappa\to b+1$. Take another elementary hull of a sufficiently large $H_\xi$, again of size $\kappa$ and closed under shorter sequences. Include $e$, every ordinal through $b$, the new board with its calculations and marks, and their transitive closures. This fits since there are only $\kappa$ short graphs and finite faces on $b+1$. Write $W$ for the transitive collapse. It contains the actual $e$ and these actual data. It satisfies the needed set theory without power set, including collection, choice and well-order collapse.

Here is a direct construction of $j:W\to N$ with critical point $\kappa$. Enumerate $\mathcal P(\kappa)\cap W$ externally as $\langle A_i:i<\kappa\rangle$. Apply ordinary ineffability to

$$
 \alpha\longmapsto\{i<\alpha:\alpha\in A_i\}.
$$

On a homogeneous stationary set $S$, membership in $A_i$ is constant above $i$. The subsets in $W$ containing a tail of $S$ form a nonprincipal ultrafilter on this algebra. Intersections of fewer than $\kappa$ such tails contain a tail, even for externally given lists. The ultrapower using functions in $W$ satisfies Łoś by collection and choice in $W$. It is well-founded since a descending sequence would give a descending sequence at one index in the common tail. Collapse it to $N$. Every function in $W$ from $\kappa$ into an ordinal below $\kappa$ is constant on a measure-one set by the tail property. The identity class dominates every constant below $\kappa$ and is below $j(\kappa)$. This proves the critical point assertion.

We also have $N^{<\kappa}\subseteq N$. For a sequence of length $\gamma<\kappa$ choose representatives in $W$. Their sequence is in $W$ by closure, so the function taking each index to the sequence of values represents the desired sequence, since $j(\gamma)=\gamma$.

Now in $N$ form

$$
 Z=j(e)\,''\kappa=j\,''(b+1).
$$

The equality follows because all indices below $\kappa$ are fixed. The increasing enumeration of $Z$ in the transitive target is exactly $J=j\upharpoonright(b+1)$, by absoluteness of ordinal order type. Thus $J$ and $J^{-1}$ belong to $N$. The surjection from $\kappa$ onto $Z$ shows that $N$ computes $|b+1|=\kappa$, so $b<j(\kappa)$ as $j(\kappa)$ is a larger cardinal there. It also shows that $N$ computes $|p|=\kappa$ for every $\kappa\le p\le b$.

Consequently $j(d_\kappa)(p)=d_\kappa(p)$ throughout the old segment. Below $\kappa$ this follows by elementarity at fixed points. At and above $\kappa$ it follows from the preceding cardinal computation. All the permitted old strict graphs are present in $N$ by short-sequence closure, and every graph allowed there is genuinely small. Thus the image board through $b$ is the same old board, including **all** old scores. Elementarity gives, for every table $D$ and old face $F$,

$$
 c_D^{j(B)}(j(F))=j(c_D^B(F))=J(c_D^{j(B)}(F)),
$$

where $B$ is the shrunk board. Every old strict graph copies pair by pair by its small enumeration. Its initial identity part stays fixed.

At each copied mark $J(p)$ for $\kappa\le p\le b$ the cutoff is $j(\kappa)$. The pairs $J(z)\mapsto z$ for $\kappa\le z\le p$ have size at most $\kappa$ in $N$, all inputs at least $j(\kappa)$ and all outputs below it. Together with the identity below $\kappa$ they are the required legal inverse prefix. This is why short-sequence closure alone was enough. The length-$\kappa$ graph needed here was obtained by enumerating $Z$.

## 5. Return to finite ranks

Use the finite cut and simultaneous rank conversion of [Rank, §§4.4–5](Rank-Exact-Cover.md). Here are the details that matter for the weaker hypothesis.

1. In the target start with the marked points, their copies and the inverse prefixes as one face. There are at most $4n+3$ vertices. Include subfaces. For every face and table keep one attaining list for each strict decrease from the default and take subfaces again. Each step between bundles strictly lowers the height and the branching is finite, so this terminates. Adjoin the images of all retained old faces. Their attaining lists are already supplied by the same copying. Any added face still old was fixed.
2. Keep 0, all displayed maxima, all colors, and every point in every generated diagram on these faces over all relevant lists and tables. Keep the ends of first and last strict pairs, and a distinguishing strict pair for each pair of different nonpoint vertices. Calling the result $Y_0$, take $A=(Y_0\cap(b+1))\cup J^{-1}[Y_0]$ and $Y=Y_0\cup A\cup J[A]$. Then $Y\cap(b+1)=A$ and $Y\cap\operatorname{ran}J=J[A]$. Restrict strict graphs to $Y^2$. The copy law, inverse prefixes, and diagrams of **all** competing lists survive. Induction gives equality of scores.
3. Renumber in order. For strict pairs $t_i\mapsto l_i$, include all points below $l_1$, the inputs $t_i$, and immediately before each later input $t_{i+1}$ as many fresh points as there are points strictly between $l_i$ and $l_{i+1}$. Share blocks using the maximum length needed there. Work upwards, since $l_{i+1}<t_i$. The resulting ranks on original points are the specified operations. Each resulting set is separated since every moving input is above its largest rank.
4. Do this first through the old top. All old outputs of strict pairs are below the middle, and old vertices at or above the middle have all strict inputs at or above it. The new points below the middle are fixed. In the inverse conversion the successive original outputs cover exactly the old interval from the middle through the top. Thus each fresh old point above the middle has its corresponding fresh input in the inverse set. Use those as its images and represent every copied old vertex by the pointwise image of its old set. These sets have the intended ranks because old outputs are fixed. They stay separated. A copied old vertex cannot collide with a high inverse prefix, by its top rank. The resulting sequence exhausts the inverse set $T$, and its largest rank is strictly below the first moved image.
5. All calculation diagrams still start and remain on original points. Local colors are exactly the table calculations by [Rank, §2](Rank-Exact-Cover.md). In brief, a witnessing list forces the top color to be a generated point by the identity on that diagram. Offering it wherever the same diagram occurs is safe by locality. Conversely an attaining list witnesses locality for a minimum calculation. Thus all local colors and the regressive counts survive. This proves separated Rank Exact.

## 6. Consequences and logical accounting

The same embedding argument works directly for the [literal-copy variants](Exact-Cover-simplified.md). At $p$ allow the plain loop and all legal other graphs of size $<d_\kappa(p)$. All old graphs lift in §3 and copy literally in §4. Exact inverse prefixes have size at most $\kappa$ in $N$ and lower their tops. Use a sufficiently high finite degree of ineffability for the number of low coordinates, and the same finite extraction as in §6 of the literal-copy note. Its §7 extra comparison maps use finitely many ordinary comparisons on at most $2n$ low variables as well. Include them in the low vector using $2n$-ineffability, leaving infinitely many intermediate choices before collapsing. The monotonicity argument is made before collapse and its finitely many conclusions survive. The extra inverse maps have fixed initial segments of length at most $\kappa$ and finitely many exceptional pairs, so they too are in $N$.

**Uniform upper bound.** The proof gives a single ZFC argument with $n$ variable from the existence of an $(n+1)$-subtle cardinal to the finite witness assertion at $n$. For the scheme $T$, substitute a numeral for $n$ and use the corresponding axiom. This effectively produces a $T$-proof of the $\Sigma^0_1$ instance for each $n$. Proof generation is primitive recursive using a fixed proof and numeral substitution, with the usual uniform coding of the degree axioms. Hence $1\text{-Con}(T)$ suffices for the universal arithmetic assertion. This last syntactic upper reduction can also be carried out in PA once the single ZFC proof is fixed. The distinction between a scheme and a single quantified assertion does real work here.

**Lower bound with attribution.** For the original Cover, let the test use only plain words. Use one extra first lower word to nominate the proposed output, and evaluate the order test in [Friedman, Lemma 5.3](https://arxiv.org/pdf/math/9811187#page=38) on the remaining lower words and scores. Every smaller point in the field of the plain family has a constant word there by reselection. The default is the height. Induction gives Friedman's recursion exactly, and the low marked cube gives its regressive regularity. This finite reduction is available over PA. The [published paper](https://annals.math.princeton.edu/articles/13028) uses Lemma 5.3 explicitly in Lemma 5.5 and continues through Lemmas 5.84 and 5.90 to the consistency claim of Theorem 5.91 over ZFC. The theorem as printed starts with Proposition A. We enter its proof at the intermediate lemma. I rely on the published downstream argument and have not independently verified every lemma or obtained a PA lower reduction to consistency.

**How much is excluded?** A measurable cardinal proves the uniform finite-subtlety hypothesis, for instance by normal-measure homogeneity for each finite arity. For subset-valued regressive maps on tuples, fix the first coordinate, homogenize the remaining tuple to one of fewer than $\kappa$ possible values by completeness and diagonal intersection, then use normality to get coherent initial segments for the resulting one-variable list. In detail, for each index decide its membership on a measure-one set and take the diagonal intersection. Intersect with any given club. Hence if ZFC with a measurable is consistent, none of these main principles implies the consistency of that theory over ZFC, by Gödel's second incompleteness theorem. The same exclusion applies to stronger theories proving these principles. The argument leaves open whether the two return rules are equivalent or how close each is to the two arithmetic endpoints.

## 7. Other proposals in the same investigation

### Crossed matchings

The [last argument of the crossed-matchings note](crossed-matchings.md) also works at finite degrees of subtlety. For $m=2k+1$ take an $m$-ineffable $\kappa$ and the full two-score board on $\kappa$, in a countable Skolemized language including the point order, the graph relation, both scores and the sorts. Obtain a stationary set of order indiscernibles for tuples of up to $m$ points with all ordinal parameters below the first point of the tuple. In detail, on an $m$-tuple with first point $\alpha$, record as a subset of $\alpha$ all true formula instances on initial subtuples with finite tuples of ordinal parameters below $\alpha$. Use a fixed injective coding of formulas and finite parameter tuples, on a club of closure points for the coding, and the empty set off the club. Ineffability gives coherence on a stationary set intersected with this club. Extend shorter tuples by tails. For two such tuples, each instance with parameters below both minima has a code below both, so the answers agree.

This gives regressive regularity on any $m$ marks there. First test the formula saying that the outer score is below the minimum, which is constant in truth value for tuples of each type. When true, take the score at a tuple with the smallest possible minimum of that type. Using this ordinal as a parameter in the equality test gives the same score everywhere. Move the middle and suffix of the marks to fresh indiscernibles above the countable source hull. The isomorphism of the two Skolem hulls fixes every hull point below the middle, by using that point and the earlier marks as parameters in a formula on the suffix. Its action on hull points is a legal sparse extra matching. All source witnesses can be taken in the hull. The extra local computation can choose arbitrary witnesses in the ambient board. Restrict the source as in the final argument of the note, retaining each hull point used by that extra computation. This preserves all tested graph incidences. The previous plain lower bound still applies.

### Team Prices

There is a second, separate simplification of the upper bound for a control in [Team Prices](team-prices.md).

**Proposition.** Allow every earlier price and every earlier indexed failure record to be read, but hide earlier successful token selections. Then both Private and Shared lie between the same arithmetic bounds as the main family.

Use the original full ordinal construction with $\kappa$ of sufficiently high finite ineffability degree. At a face $F$ take the least $p<h(F)$ such that each group of fewer than $\kappa$ players can be served internally in one row of price at most $p$, defaulting to $h(F)$. For each cheaper threshold fix a bad group and choose a missed member for each row. Shrink to the designated players and give distinct indices as in the original proof. A player designated by a low row gets the first such row as index, and the rest use arbitrary distinct unused indices below $\kappa$. This makes the index of each miss at most its row, and all indices are bounded below $\kappa$. These choices are final and can be read by later rules. **Leave all successful token choices undecided.** The modified rules permit this at every stage.

Use the original high-mark thinning, leaving $\kappa^+$ many homogeneous points before spacing the selected ones. Each designated team has size less than $\kappa$, so the comparison with a free high variable forces avoidance of every unrelated spaced high mark. Low marks are chosen above all the bounds of the finitely many special teams using the stationary homogeneous set in §2, with enough arity for the low positions. Thus we have all required prices and negative records on the infinite board.

During the finite cut, when processing height $h$, all faces of height $h$ have already been fixed, since later steps add only lower faces or their closure under subfaces and adjoining 0. In particular the set of players required at a retained face $F$ of height $h$ by the condition $F\cup\{v,d\}\in K$ is now **finite and final**. No higher record can have requested a successful choice. If $c(F)<h$, choose one row of price at most $c(F)$ serving this whole finite group internally. Keep its price and the witnesses for its offers. This meets even the pair condition using one common row. If the group is empty no choices are needed.

The remaining descent is the same as for [Team Prices](team-prices.md). Requested lower failure entries bring their indices and thresholds as active points strictly below the face that bears them. At the end of heights above $\kappa$ keep all required misses at active rows at least $\kappa$ and activate their lower indices. At each lower active row keep the designated misses for the already settled cheaper thresholds at or above that row. An equal index needs only the existing singleton. There is no circular enlargement of the links at the current height. A retained record or positive witness is real in the infinite calculation, and removing potential owners preserves the designated failures. This proves the finite assertion. The plain lower proof uses only prices so it still applies. In particular the prices-only versions, including Shared, have this bound too.

**Full Team Prices.** When both kinds of record are visible the preceding deferment fails. A higher face may already have prescribed tokens for some players before their final set of companions is known. I do not have a finite-subtlety proof here. The original one-cardinal bounds can at least be localized. For every positive integer $m$, suppose there is an uncountable regular $\kappa$, possibly depending on $m$, carrying the relevant degree of compactness up to $\beth_m(\kappa)$, where $\beth_0(\kappa)=\kappa$. Precisely, require a fine $\kappa$-complete ultrafilter on $P_\kappa(\beth_m(\kappa))$, normal in Shared. This suffices. For fixed order, finitely many Erdős–Rado applications starting with $2^\kappa$ colors and aiming for $\kappa^+$ spaced choices require only a finite number of power sets and successors. Bound this by some $\beth_m(\kappa)$ uniformly in $\kappa$. The set of players at any height has at most that cardinality, so the filter projects to the needed player sets by intersection after relabeling. Fineness and completeness, and normality when required, are preserved. Measurability at $\kappa$ follows by projecting to a uniform measure on $\kappa$ and normalizing. All other steps are unchanged. This is a sufficient condition only. The unrestricted infinite pair-agreement reversal does not supply a lower bound for the finite assertion.

### Other comparisons

* [Overlapping groups](Overlapping-groups.md) has the earlier sufficient assumption of a measurable $\lambda$ above a cutoff $\kappa$ that has the corresponding fine measures at all sizes below $\lambda$. It inherits the plain lower bound. It is a different question from Team Prices.
* [Every subset is a copy](common-source.md) has the plain lower bound via its reduction to Original. The archived sufficient hypothesis is a normal measure on $\lambda$ concentrating on $<\lambda$-supercompact cardinals. The two-hull construction here supplies a single outgoing copy. It does not supply a common source for all the required incoming copies.
* [Blocks and Cuts](Block-jumps.md) are separate algebraic proposals. The paper gives an iterated hypothesis on supercompactness measures and a Vopěnka-cardinal ceiling. It records a possible adaptation of the UNF lower argument, with no completed reduction. I would not assign the plain lower bound to these two on this evidence.

## 8. Assessment

I would set aside the single-copy family as a way of reaching the strong compactness–supercompactness region. The obstruction to the old measurable argument was real for the particular hull used there. Shrinking the entire full board before taking the embedding eliminates the obstruction without exempting any old word from copying. The unbounded finite degrees in the new proof come from the regressive regularity demanded by the plain part.

For a further search I would isolate access to earlier successful selections in Team Prices. The proof above shows that even arbitrary feedback from earlier failed teams by itself cannot force the desired strength. In the other direction, the earlier private control with readable successes and hidden failures costs at most a measurable. The combined rule remains worth testing. I have no evidence yet that it reaches the full upper bound.

The new arguments are on paper. The previous finite Python checks concern the rank conversion and expression translation only. They do not test the elementary embeddings or the consistency argument.
