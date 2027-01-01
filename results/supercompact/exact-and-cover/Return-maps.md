> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rank-exact-cover, commit 7c345ed10832, path jobs/2026-12-30-rank-exact-cover/Return-maps.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Can a copy keep its scores when its inverse joins the game?

29 December 2026 · Finite principles for strong compactness and supercompactness · Research draft

The two proposed principles differ in one place. In **Cover**, a map must give short, increasing indices to all the copied points. In **Exact**, it must give them their original indices. The interesting part is that the indexing map is itself a letter in the game. Every old word used in computing the scores, even one first needed because of this new letter, must survive the copy.

| Finite assertion | Sufficient hypothesis over ZFC | Consequence over ZFC |
| --- | --- | --- |
| Cover | One strongly compact cardinal | Consistency of the finite subtlety scheme |
| Exact | One supercompact cardinal | The same consistency statement |

These are paper arguments, without a proof-assistant check. The lower bound uses Friedman's published proof and ignores the new interaction. **The gap between the two columns is open.** I have no separation of the arithmetic assertions, no priority claim, and no proof that either requires even a measurable. Section 5 gives two reductions to a measurable when a rule is removed. Section 6 explains an earlier failure.

## 1. The finite question

The inputs are positive integers $r,t,k$ and a finite test. The following objects are to be found.

**Letters.** Use a finite chain of points. Each point $p$ is a plain letter at height $p$. There may also be letters at $p$ carrying strictly increasing partial maps $m$ of the interval $[0,p]$ into itself with $m(z)\le z$ wherever defined. Here $0$ names the least point. Different letters may carry the same map. Call a letter of the second kind a map letter.

**Scoring.** Take a family $D$ of length-$r$ words. From any one word one may reselect coordinates, with repetitions, and replace any map letters by their heights. Require all words so obtained to belong to $D$. Write $h(u)$ for the largest height in $u$.

To score $u$, consider all ordered lists of $t$ words $v_i\in D$ of strictly smaller height. Each passing list nominates the height of the first letter of $v_1$. The score $s(u)$ is the least nomination, defaulting to $h(u)$ if none passes. Repetitions are allowed.

The test gets the letters of $u,v_1,\ldots,v_t$ and the scores $s(v_i)$. It can see which letters are maps, compare all displayed heights and scores, and apply any displayed map once to any displayed height or score. It can compare the results with one another and with the displayed points. Undefined is a separate flag. Equivalently the test is any table on these finite patterns, with ties. There are no other inputs to the test. Scores are uniquely determined by the board, going up in height.

**The copy.** Mark $2k+1$ points $H$ with middle point $a$ and last point $b$. Call points and letters of height at most $b$ old. Give a strictly increasing map $x$ of all old points into the chain, fixing points below $a$, with $x(a)>b$. Extend $x$ injectively to old letters, sending plain letters to plain letters, map letters to map letters, and heights $p$ to $x(p)$. Require for each old map letter $m$ and each old point $z$
$$
 (xm)(xz)=x(m(z))
$$
including agreement on undefinedness. Write $xu$ for letterwise copying. Require
$$
 u\in D,\quad h(u)\le b\quad\Longrightarrow\quad xu\in D,\qquad s(xu)=x(s(u)).
$$

**The return map.** Give a strictly increasing partial map $R$ on $[0,x(b)]$ with $R(z)\le z$ and all values below $x(a)$. It fixes every point below $a$.

* **Cover** requires $R$ to be defined at every $x(p)$ for $p\le b$.
* **Exact** requires $R=x^{-1}$, with domain exactly $\{x(p):p\le b\}$.

For each mark $p\ge a$ include a map letter at $x(p)$ carrying the restriction of $R$ to inputs at most $x(p)$. Require **all words** over these letters and the plain points of $H\cup x[H]$ to be in $D$. Thus an initial part of $R$ can bid at a later copied mark.

**Regularity.** On plain words in $H^r$ of any one order type relative to $a$ (include the comparisons with $a$), require either
$$
 s(u)\ge\min(a,\min u)\quad\text{throughout},
 \qquad\text{or}\qquad
 s(u)\text{ is constant and }s(u)<\min(a,\min u)\quad\text{throughout}.
$$
In the latter case on words using marks below $a$, the value is below the first mark whenever a variable can occupy that first position.

**Question.** Does such a board exist for every input? This gives two $\Pi^0_2$ sentences with primitive recursive checks. PA proves $\mathrm{Exact}\to\mathrm{Cover}$. The point chain may include spare points which never occur as letters in a scored word. They are still copied if old. Map values at them must obey the copy rule.

## 2. A distinction on seven points

Use $k=r=1,t=2$, the chain $0,\ldots,6$, marks $0,1,2$ and $x=(0,5,6)$ in order of input. The scored words are the five single plain letters $0,1,2,5,6$ and the required map letters at 5 and 6. There are no old map letters. Pass a list exactly when $v_1$ is plain, $v_2$ is a map letter, and $v_2$ sends its own height to the height of $v_1$.

| Inputs of $R$ | $0$ | $5$ | $6$ | Score of plain 6 |
| --- | ---: | ---: | ---: | ---: |
| A cover | 0 | 3 | 4 | 6 |
| Exact inverse | 0 | 1 | 2 | 1 |

With the cover every score defaults. The map at 5 points to 3 and there is no scored plain 3. Replacing the cover by the inverse makes the list consisting of plain 1 and the map at 5 win at 6. The old 2 still scores 2, so the copy rule breaks. Exhaustive enumeration of the ordered pairs of lower letters gives the scores in the table. This distinguishes the rules on fixed data only. For example, adding old map letters can change the original scores.

## 3. Upper bounds

There are three tasks. Make many points regular. Arrange that old scores are unchanged in the larger board and that a return map is present there. Finally cut down to finitely many words without losing any of these facts.

### 3.1 Full boards and regular marks

On an ordinal segment install a chosen family of allowed maps at each height and take **all** words. Scores are defined by transfinite recursion. As long as the allowed letters up to an old height stay the same, so do the scores there. The candidates and all earlier scores are the same at each step. In particular this works for two transitive universes with the same letters on that segment, since lists have finite length.

In both constructions let $a=\kappa$ be measurable. Take the upper end $\Theta$ of a preliminary board sufficiently large for the following finite use of Erdős–Rado. Choose the allowed families independently of the final top, so taking a prefix will not alter old scores.

For each increasing tuple of high points above $\kappa$ of length $1,\ldots,r$, color it by the table of all plain scores, truncated at $\kappa$, obtained by filling some slots of the word with those points and all remaining slots with arbitrary ordinals at most $\kappa$. This has at most $2^\kappa$ colors. Thin successively, starting with the largest arity, to get $k$ high marks homogeneous for all the tables. For example, to leave a set of infinite size $\rho$ in a step of arity $s$, start that step with at least $\beth_{s-1}(\max(\rho,2^\kappa))^+$ points, using $\beth_0(\tau)=\tau$. Choose these sizes in reverse order. A sufficiently large finite iteration of power sets and successors above $2^\kappa$ suffices by the [Erdős–Rado partition theorem](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Rado_theorem).

With those marks fixed, use a normal measure on $\kappa$ for the low coordinates. For each pattern, homogenize whether the score is below the first low coordinate. If so, make it constant. A regressive function on increasing tuples is constant on all increasing tuples from some measure-one set. For a fixed nonempty prefix, completeness chooses a constant value on a measure-one tail in the last coordinate. Diagonal intersection over prefixes grouped by maximum, followed by induction, reduces to normality in arity one. There are finitely many patterns. The high tables handle patterns with no low coordinates as well as changes of high parameters. This proves the required regularity with $k$ low marks, the middle mark $\kappa$, and the $k$ high marks. Truncate the preliminary board at its last mark $b$.

### 3.2 Exact

Use all the partial maps allowed in §1 at each height. Let $j:V\to M$ witness supercompactness with critical point $\kappa$, $j\kappa>\Theta$ and closure under sequences of length at least $|\Theta+1|$. Here and below the embeddings can be taken to be ultrapowers by set ultrafilters.

Write $B$ for the full board through $b$. In $j(B)$ the old letters are exactly those in $B$, since the target has every old graph by closure. Consequently every old score is unchanged. By elementarity
$$
 s_{j(B)}(ju)=j(s_B(u)).
$$
The graph $J=j\upharpoonright(b+1)$ belongs to $M$, and $J^{-1}$ is available there, also restricted at every $j(p)$ required by the grid. Its values are at most $b<j\kappa$. These maps are legal letters at their respective heights. The required copy on points is $J$, and on old map letters it is the actual $j$-image.

### 3.3 Cover

The obstacle is agreement on the old board. A strong compactness ultrapower can cover $j''(b+1)$ without containing every matching on $b+1$. We can choose the allowed families so that all the old maps are small, yet the family at a copied high mark can include a large return map.

We use [Hamkins, *The Lottery Preparation*, §1, especially Theorems 1.7 and 1.12](https://arxiv.org/pdf/math/9808012#page=13). Fast function forcing preserves strong compactness and supplies a function $f$ with the Menas property. We work in that extension. This is sufficient for a theorem of the original theory about the arithmetic question, by forcing absoluteness for arithmetic. Extend a partial $f$ by zero outside its domain.

Put
$$
 C=\{\alpha\le\kappa:f''\alpha\subseteq\alpha\},\qquad
 d(p)=\max(C\cap(p+1)).
$$
The maximum exists by closure and $0\in C$. In particular $d(p)=\kappa$ for $p\ge\kappa$. At height $p$ allow just the maps of §1 whose graphs have cardinality strictly below $d(p)$. Plain points are always available. Apply §3.1 with these choices.

Take a cardinal $\lambda>\Theta$ and a fine $\kappa$-complete ultrafilter on $P_\kappa\lambda$ witnessing the Menas property. For the resulting $j:V\to M$ and $Z=[\mathrm{id}]$, we have
$$
 j''\lambda\subseteq Z,\qquad |Z|^M<j(f)(\kappa)<j\kappa.
$$
Since $\lambda$ is a cardinal in the ambient universe and $Z$ contains $\lambda$ distinct points, $|Z|^M\ge\lambda$. Thus $j(C)$ includes $\kappa$ but has no point in $(\kappa,\Theta]$. Indeed $j(f)(\kappa)>\Theta$ prevents every such point being closed. Hence $j(d)$ agrees with $d$ throughout the old board. For heights below $\kappa$ the models agree by critical point. At the remaining old heights, all allowed graphs have size $<\kappa$ and belong to $M$. Every sequence of fewer than $\kappa$ ordinals belongs to the ultrapower by using a sequence of representatives. This also gives agreement on the size test. So all old scores agree.

In $M$ form $Z_0=(Z\cap(j(b)+1))\setminus[\kappa,j\kappa)$. This discards no copied point. Invert the increasing enumeration of $Z_0$. This gives a strictly increasing index function on a set covering the copied points. Its range is an ordinal below $j\kappa$ since $j\kappa$ is a cardinal of $M$ and the set has smaller internal size. Its indices below $\kappa$ equal the inputs. Make one adjustment for the finite cut. For each index $\xi\ge\kappa$ replace it by $(b+1)+\xi$ using ordinal addition. All such indices remain below $j\kappa$ and are now above $b$. All adjusted indices are assigned to inputs at least $j\kappa$, so the function still satisfies $R(z)\le z$. Call the result $R$. Its restrictions at the copied high marks are available, since $j(d)(j(p))=j\kappa$ for $p\ge\kappa$.

The adjustment keeps newly needed high indices from introducing further old points that would themselves require new indices. It imposes no extra condition in the finite question.

### 3.4 The finite cut, common to both arguments

Work externally with the actual set of letters of $j(B)$. Its full score calculation is absolute even in the cover case. We are not adding any missing matching to the full board. We will restrict its existing letters only at the end.

1. Start with the required cube of mixed words. Close under reselection and replacing map letters by plain heights. Whenever a word has a nondefault score choose one attaining list and add all its words. This terminates with a finite family $D_0$. Each bundle of reselections of a single word is finite and already closed under further reselection. The next generation of bundles has strictly smaller maximum height along every branch. An infinite finitely branching tree would have an infinite branch, contradicting well-foundedness.

2. Put $D=D_0\cup j''\{u\in D_0:h(u)\le b\}$. The old words have exactly their old scores. Their new images already have witnesses to their scores, by copying the old witnesses. No new descent is needed. Reselections of an image are images of reselections. Any added word which is old must have had all source heights below $\kappa$, hence was fixed, since every letter below $\kappa$ has rank below $\kappa$. Thus **all** old words of $D$ are covered by this step. The image of an old map letter of height at least $\kappa$ has height above $b$.

3. Keep the finitely many letters in $D$. Start with the set of all their heights. It contains all scores of words in $D$, since every nondefault score is attained. Also keep each defined output of each retained map on each of these heights. These are all the outputs that any test can compare, even if a list was never chosen as a witness. Tests have just one level of function evaluation.

4. Let $X$ consist of the points so far at most $b$, closed under all retained old maps. This is finite because the maps never increase a point, and any path producing new points strictly decreases after repetitions are removed. Keep all points in $J[X]$ as well. In Cover also keep the indices $R(Jp)$ for $p\in X$. Each of these is either $p<\kappa$ or above $b$ by the adjustment in §3.3. In Exact each such index is $p$. Therefore the finite chain $Y$ of kept points satisfies $Y\cap[0,b]=X$ with no need to repeat the construction. Include a plain letter for every kept point, without enlarging $D$.

5. Restrict each graph to pairs with both endpoints kept, retaining separate labels if graphs coincide. For an old map $m$ and $p\in X$ its true value, if defined, belongs to $X$ by closure. The graph of $j(m)$ therefore has the required value at $Jp$ after restriction, and preserves undefinedness too. All required return letters are restrictions of the same graph. In Exact its retained domain is precisely $J[X]$, because keeping the output of an inverse pair requires keeping its old index. In Cover the designated pairs have all been kept. Use $x=J\upharpoonright X$ on points and the indicated copies on map letters.

Induct on height in $D$. Every tested list has the same pattern as on the original board, by step 3 and the induction hypothesis on earlier scores. Hence no smaller nomination was introduced. Steps 1 and 2 retain a witness whenever one is needed. This proves equality of the scores after the cut, including for all mixed words. Increasing renumbering concludes the proof.

## 4. A lower bound that both inherit

Let $S$ be ZFC plus a separate axiom asserting a $d$-subtle cardinal for each standard $d\ge1$. Write $F_3$ here only for the assertion of [Friedman's Lemma 5.3, pp. 839–840](https://arxiv.org/pdf/math/9811187#page=37) in *Finite functions and the necessary use of large cardinals*, Annals of Mathematics 148 (1998).

**Finite reduction, over PA.** Use a test allowing only all-plain words, both for the current word and for all witnesses. The plain subfamily is closed and contains the low marked cube. Given Friedman's bounded existential test on $u$, a proposed output $p$, and a list of lower witnesses and their scores, use an additional first word $v_1$ to nominate $p$ and run his test on the rest. Every field point $p<h(u)$ in the plain subfamily has a plain constant word there, by reselection. Thus the recursion on plain words is exactly his $\mathrm{Df}$, by induction. Take $k$ at least the requested size. On the low cube the cutoff $a$ has no effect. If the regressive case holds the constant is below its least mark, by evaluating at a tuple whose minimum is that mark. This gives
$$
 \mathrm{PA}\vdash\mathrm{Exact}\to\mathrm{Cover}\to F_3 .
$$

**Published proof used over ZFC.** [Lemma 5.5](https://arxiv.org/pdf/math/9811187#page=39) invokes Lemma 5.3. Following the construction from there through [Lemma 5.90 and the first conclusion of Theorem 5.91](https://arxiv.org/pdf/math/9811187#page=90) gives $\mathrm{Con}(S)$. The printed theorem names Proposition A as its hypothesis. The use here enters the proof at its intermediate finite lemma. I have not formalized the rest over PA or independently rechecked every lemma. In particular this is a consistency claim over ZFC, with no claimed uniform reflection at this strength.

That explains why a proof in consistent ZFC would be surprising. It also identifies the weakness in our evidence. This reduction discards every map. It cannot establish that either new rule adds strength to the older question.

## 5. Two controls

**Omit the return letters.** One measurable cardinal suffices, keeping the mixed plain grid and all the old-word obligations. Use only plain letters. Take a normal ultrapower $i:V\to N$ at $\kappa$. In $V$ choose a measure-one set $A$ regressively regular for the full plain recursion on $\kappa$. Then $i(A)$ contains $\kappa$ and has arbitrarily many members on either side below $i\kappa$. Pick the marks there, with $a=\kappa$ and $b<i\kappa$. The untruncated regularity on these marks implies the cutoff version by splitting at $a$. The ordinal-only recursion up to each height is absolute between transitive universes, and is unchanged on taking a prefix. So $i$ carries the full calculation through $b$ into that through $i(b)$, with agreement on the old prefix. Apply §3.4 without the map steps.

**Require regularity only on the low cube.** Even retaining the exact returns and the entire mixed cube, one measurable again suffices. Take $a=\kappa$, $b=\kappa+k$, and use the $k$ successor marks above $\kappa$. In the full source let the size limit be $d(p)=\min(\kappa,|p|)$, with graph size strictly below the limit. A normal ultrapower $i$ agrees on this limit throughout the old segment, including the finitely many successors where it is $\kappa$. Both models have exactly the same old allowed letters by closure under shorter sequences. The graph of $i$ on this segment consists of the identity below $\kappa$ and finitely many pairs. It belongs to the target, and its inverse prefixes have size below $i\kappa$ at the copied high marks. Choose the low marks by normality. The extraction is unchanged.

These controls rule out two reasons one might have expected the full hypotheses to be needed. Neither gives a lower bound for the combined rule.

## 6. Why insist on every old word?

An earlier version used a separate local score for each matching. Only a distinguished outer family of words had to preserve its scores. The witnesses needed to evaluate the new matching could use additional old points with no obligation to copy their computations. Here is the failure mechanism.

On a measurable $\kappa$ take the full board with every partial increasing matching and Skolem functions choosing the relevant witnesses. A normal measure gives a set of order indiscernibles over smaller ordinal parameters, by diagonal intersection applied to the formulas with parameters below each cutoff. Choose finitely many marks, and let $T$ be the ordinal part of their countable Skolem hull. Replace the middle and higher marks by new indiscernibles above $\sup T$. The induced hull isomorphism fixes the hull ordinals below the middle mark. Its restriction to $T$ is already a legal sparse increasing matching in the full ambient board. Its inverse is likewise a legal partial downward map. Outer witnesses can be taken in the hull, and the separate mixed computation can use points outside $T$.

On the present board any word of old height required by that computation belongs to the same $D$. The hull map does not supply images of old points outside $T$, let alone equality of scores on those words. Extending it just as a monotone map does not establish the score equations. This pinpoints the missing step in that construction. It remains possible that some other argument from a measurable, or even from finite subtlety, succeeds.

## 7. Assessment and next test

* **Finite objects.** A board supplies one decreasing computation on words, a copy and partial increasing maps. There is no demand for a truth predicate, formula witnesses, a membership relation or an elementary diagram. The broad order tests have real expressive power, as in Friedman's problem. That is the main reason to be cautious about novelty.
* **Simplicity.** There is one score, one grid and one inverse. The weakest aspect is still the length of the definition, especially the truncation in the regularity rule. If one allows a measurable above the target cardinal, the same proof can instead use ordinary regressive regularity on a high grid entirely above the cutoff, by a normal measure there. For that variation in the cover proof one may first force the Menas property at the lower cardinal. The forcing has size below the higher measurable and preserves it.
* **Closest work.** Compare Friedman's §5 cited above, his [FOM 363 greedy games](https://fomarchive.ugent.be/2009-September/014014.html), and the project's [moving-point width calculation](../finite-operations/mp-width.md) and [stabilized replay comparison](../finite-operations/replay-friedman-comparison.md). The new feature to compare is a downward map indexing the copy that competes on the same domain where every exposed old score must transfer. I found no exact identification in the searches. This is not a priority determination.
* **Upper benchmark.** The stated upper proofs are well below the project's LT benchmark. There is only one upward copy and no axiom iterating it at or above its own first moved image. There is no reduction here recovering a Laver table. Assuming [Hu's preprint, Theorem A](https://hexagonmath.org/pdf/2612.03816v1), the comparison can be made over PA. Let $T_H$ denote ZFC with one existence axiom for each finite order of hugeness. Even one huge embedding with critical point $\mu$ and target height $j\mu$ gives a transitive model $V_{j\mu}$ with a supercompact. Closure makes $j\mu$ inaccessible, and below it one derives the normal fine measures from $j''\lambda$ for $\mu\le\lambda<j\mu$. Thus $T_H$ proves the two arithmetic assertions by absoluteness. Given such a fixed proof of a $\Pi^0_2$ assertion, PA can produce proofs of its existential instances uniformly by numeral substitution. Hu's reflection implication therefore gives $\mathrm{PA}\vdash\mathrm{LT}\to\mathrm{Exact}$. Conversely a PA proof of $\mathrm{Exact}\to\mathrm{LT}$ would make $T_H$ prove its own consistency. Hence, assuming $T_H$ consistent, neither assertion implies LT over PA.
* **First problem.** Try to arrange that every old witness needed in the presence of the inverse lies in a single hull on which the shift preserves scores. If that works at a measurable, set aside the pair as candidates for this gap. In the other direction the first goal is an interpretation where an unbounded collection of the exposed inputs really is covered by a single small increasing index map. Merely interpreting the plain fragment cannot accomplish this.

**Decision.** Continue as a candidate pair. The upper proofs use the desired distinction and the elementary counterexample tests a genuine interaction. Its necessity for consistency strength remains the main open question.
