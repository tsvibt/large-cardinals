> **Provenance.** Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/strong-word-traces.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# How much of a composition of strongness embeddings can a finite set of points see?

Strong cardinals · 26 December 2026 · [Research agenda](../../program/questions-by-cardinal/README.md#strong) · Companion program `check-strong-word-traces.py`

**Result for review.** From one strong cardinal, take successively longer restrictions of a single extender. Form arbitrary words in the corresponding embeddings, applied to an initial copy of the old relations. Observe their answers on the critical point and its images under short words. This gives a finite monoid. On these points, **one unary test and one equivalence relation together distinguish everything that all old relations of all finite arities can distinguish**. A single weakly regressive function supplies both tests.

The monoid has a short independent construction. A second extraction in §7 gives an exact triangular array of extra positions when we take least preimages under the factor maps themselves. That is good news for understanding exactly what the embeddings do and bad news for getting arithmetic independence out of this particular statistic. The full construction below works for every finite alphabet and depth, and the finite part can be proved in PA. The earlier tournament games are separate. Their upper bound remains open.

## 1. Play with the finite object first

Use letters $1,\ldots,h$. Keep a weakly decreasing list. Read a word from left to right. For each incoming letter, erase all strictly smaller letters from the right end, then append the incoming letter. Keep ties.

For example, the word $21132$ visits

$$
\varnothing,\quad 2,\quad 21,\quad 211,\quad 3,\quad 32.
$$

Here $\varnothing$ denotes the empty word. Order lists lexicographically with a prefix before its extensions. Each step goes strictly forward. The list at a prefix $p$ is the sequence $r(p)$ of its weak right-to-left maxima, written in their original order.

**The board** $D=D_{h,d}$ lists all weakly decreasing words of length at most $d$ in this order. There are $m=\binom{h+d}{d}$ of them. Record two things about a run.

1. **Mark** each board position actually visited, including the empty word.
2. **Cut** between consecutive board positions $u<v$ if a visit occurred in $(u,v]$. Visits deeper than $d$ count here. In particular every noninitial mark starts a new block.

The marked board and cuts are the *trace*. Multiplication is concatenation of runs, with the left factor read first. Section 2 proves this is well-defined. Section 3 explains the meaning of the positions, marks and cuts for elementary embeddings.

### The smallest separation

Use two letters and depth one. The board is $\varnothing,1,2$. There are five traces.

| Representative | Marks besides the root | Blocks of positions |
|---|---|---|
| empty word | none | $\{\varnothing,1,2\}$ |
| $1$ | $1$ | $\{\varnothing\},\{1,2\}$ |
| $11$ | $1$ | $\{\varnothing\},\{1\},\{2\}$ |
| $2$ | $2$ | $\{\varnothing,1\},\{2\}$ |
| $12$ | $1,2$ | $\{\varnothing\},\{1\},\{2\}$ |

The extra visit $11$ sits strictly between $1$ and $2$. In the realization below, the histories $1$ and $11$ agree at each of the three positions for **every** old unary test. One old equivalence relation puts positions $1,2$ together for the first history and apart for the second. In the other direction $11$ and $12$ show why the equivalence relation alone does not suffice.

## 2. Exact finite classification

### Which traces occur?

The marked set $S$ is precisely an arbitrary prefix-closed subset of the board containing the root. The only free choices of cuts occur immediately after a marked position at depth $d$ whose immediate successor on the board exists and is unmarked. Each of those cuts may be chosen independently.

To see this, appending a letter creates just one new list and all of its proper prefixes have been visited. A visit deeper than $d$ lies in the gap after its marked length-$d$ prefix, or past the board. Conversely, read the marked nodes in lexicographic order, appending the last letter of each nonempty one. When moving to a later branch, the incoming letter pops exactly the portion below the common ancestor. Between a marked leaf at depth $d$ and the next mark, insert a single $1$ for a requested extra cut. The next marked node, if any, leaves that branch and pops the inserted letter. For $d=0$ there are no gaps.

**The shortest length is exactly the number of cuts.** Each cut needs a step in its own disjoint interval, and this construction uses just that many steps. In particular the largest minimum length is $m-1$. Every position can be marked in the same run.

### Why multiplication works

On the right, the first $d$ entries of the current list, or the entire list if shorter, suffice to process a further letter. If the retained list has length $d$ and the new letter is at most its last entry, the result is hidden immediately after that retained node. Otherwise the new list is known exactly. For $d>0$ the retained list is always the last mark so far. Thus equal traces stay equal under appending a letter.

On the left, prepend $i$. Each old visit $s$ becomes $is$ if $s$ is empty or begins at most at $i$, and stays $s$ if its first letter exceeds $i$. Include a new initial root. This follows by taking right-to-left maxima. Visible visits transform by this rule. For a hidden visit after a depth-$d$ mark $v$, either the first letter exceeds $i$ and it stays in its old gap, or $iv$ is already hidden in the same new gap as that visit. An unrecorded hidden visit immediately before a marked successor causes no ambiguity in the first case, since the successor also stays put. A hidden visit past the final node cannot create a new cut. Depth zero is trivial. This proves invariance under prepending too.

### Counts

Let $U(h,d)$ count the possible markings and $B(h,d)$ count traces. Then

$$
U(h,0)=U(0,d)=1,\qquad U(h,d)=U(h-1,d)\big(1+U(h,d-1)\big)
$$

for $h,d>0$. Split off the subtree beginning with $h$. For the second count,

$$
B(h,d)=\sum_{S}2^{g(S)}
$$

over the rooted prefix-closed $S$, where $g$ counts the eligible free cuts above. The program also evaluates this by a two-state recurrence. Traverse the board in order, remembering whether the previous position was marked at maximum depth. Skipping an entire unmarked subtree has multiplicity two in that state and one otherwise, and clears the state. Entering a marked subtree always clears the incoming state and passes on the state of its last node.

| Letters | Depth | Positions | Unary classes | All classes | Longest shortest word |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 3 | 4 | 5 | 2 |
| 2 | 2 | 6 | 15 | 19 | 5 |
| 2 | 3 | 10 | 64 | 81 | 9 |
| 3 | 2 | 10 | 135 | 253 | 9 |
| 3 | 3 | 20 | 8,704 | 20,598 | 19 |
| 4 | 2 | 15 | 2,295 | 7,685 | 14 |

These counting identities and the representative algorithm use only bounded finite searches and induction. The proof of the large-cardinal origin follows separately.

## 3. The embedding statement

Work in ZFC with a strong cardinal $\kappa$. There is an embedding $J$ with critical point $\kappa$, with a sequence of successively longer extender factors $j_1,j_2,\ldots$ of $J$, and a single function $f:\kappa\to\kappa$ with $f(x)\le x$ and $f(f(x))=f(x)$, as follows. For a word $w=i_1\cdots i_n$ write

$$
j_w=j_{i_1}\circ\cdots\circ j_{i_n},\qquad
H_w(A)=j_w(J(A)),\qquad c_w=j_w(\kappa).
$$

The first letter is the outermost embedding. The empty product acts identically. These are images of actual sets under actual embeddings of $V$. We need no assumption that an embedding is elementary from $V$ to $V$.

Observe a relation $A\subseteq\kappa^r$ by recording $H_w(A)$ on all tuples from $\{c_v:v\in D_{h,d}\}$. The finite board is the same for all words on $1,\ldots,h$. The following are equivalent for two words.

1. Their marked boards and cuts agree.
2. They agree on the images of $P(x)\iff f(x)=x$ and $E(x,y)\iff f(x)=f(y)$.
3. They agree on the images of **every** old relation $A\subseteq\kappa^r$, simultaneously for every positive finite $r$.

Moreover, equality of markings alone is equivalent to agreement on all unary tests. The statement concerns separately applying the same word to each old relation. Comparing outputs from two different words directly is a different operation, discussed in §6.

The coordinates have a particularly simple order. We have $c_w=c_{r(w)}$, and the $c_v$ for decreasing lists, allowing ties, have exactly the lexicographic order. In fact, on the whole tree of finite decreasing lists,

$$
\boxed{\quad H_w(f)(c_v)=c_{\max\{r(p):p\text{ is a prefix of }w,\ r(p)\le v\}}.\quad}
$$

Thus the copied function rounds each position down to the latest visit at or before it. Its fixed points give the marks, and its equal-value classes give the blocks. The maximum can be off the finite board.

## 4. Constructing the embeddings and the function

### Factor one embedding

Choose a strictly increasing sequence of beth fixed points $\theta_i$ above $\kappa$, of cofinality $\kappa^+$, with $\theta_i^+<\theta_{i+1}$. Such points are obtained by taking limits of increasing continuous sequences of fixed points of length $\kappa^+$. We have $|V_{\theta_i}|=\theta_i$ and $\theta_i^\kappa=\theta_i$ by strong limit and cofinality. Choose $J:V\to M$ strong through a rank strictly above all these cardinals with $J(\kappa)$ above that rank. Use a set-coded extender witness so its set restrictions are available.

For $\theta=\theta_i$, collapse the hull in $M$ consisting of the $J(g)(s)$ with $s\in V_\theta$ and $g$ on $V_\kappa$. Finite tuples of parameters can be coded by one such $s$. The usual witness-choice argument gives elementarity of the hull. Write $j_i:V\to M_i$ for the resulting ultrapower and $k_i:M_i\to M$ for the factor map, so $k_i j_i=J$. Every $s\in V_\theta$ is in the hull by the identity function, and collapse fixes it because this set of parameters is transitive. In particular

$$
V_\theta\subseteq M_i,\quad j_i(\kappa)\ge\theta,\quad
j_i(A)\cap \theta^r=J(A)\cap \theta^r
\quad(A\subseteq\kappa^r).
$$

Here and below the last equality concerns membership of tuples of ordinals below $\theta$. It follows by applying $k_i$ to the tuple and the relation. This shared restriction across different factors is essential to §5.

The model $M_i$ is closed under $\kappa$-sequences from $V$. For a sequence of terms $j_i(g_\xi)(s_\xi)$, the sequence of seeds belongs to $V_\theta$ by cofinality. The sequence of the $j_i(g_\xi)$ is the restriction to $\kappa$ of the image of the original function sequence. Evaluate pointwise in $M_i$. This is the natural-embedding closure argument in [Hamkins, *Gap forcing*, Lemma 9](https://arxiv.org/pdf/math/9808011).

### Size and fixed points

Two elementary facts about these hulls are worth checking. They prevent the argument from silently assuming closure through $j_i(\kappa)$.

**Size.** If $0<\alpha<\theta_i^+$, then $j_i(\alpha)<\theta_i^+$. Its predecessors have representatives $j_i(g)(s)$ for functions $g:V_\kappa\to\alpha$ by changing irrelevant values. There are at most $\theta_i^\kappa\cdot\theta_i=\theta_i$ pairs. Induction now puts every nonempty decreasing list $iv$ in the interval

$$
\theta_i\le c_{iv}<\theta_i^+.
$$

Distinct leading letters give disjoint ordered intervals. Equal leading letters can be canceled by strict increase of $j_i$ on ordinals. The empty list gives $\kappa$, below them all.

**Fixed points.** If $a<i$, then $j_a(c_{iv})=c_{iv}$. The following details justify both internal and external computations of ordinal images.

Use the property $Q(\rho,\alpha)$ saying that every extender coded in $V_\rho$ fixes $\alpha$ in its ordinal ultrapower, whenever the relevant reduced order is well-founded. For specificity, one can quantify over small directed systems of ultrafilters with their finite support projections and use the order of equivalence classes of supported functions into $\alpha$. All codes, including index sets, are in $V_\rho$. In a derived extender the order type is the ordinal image. One may use just the coherent systems on finite powers of a single base, which include all the factor extenders here.

We have $Q(\kappa,\kappa)$. The constants are cofinal, every representing function having bounded range by regularity. Each constant has fewer than $\kappa$ predecessors by inaccessibility, counting all small supports and functions into its bound. The order type is therefore $\kappa$.

Induct on the length of a decreasing word, assuming $Q(\kappa,c_v)$. By elementarity $M_i$ satisfies $Q(j_i(\kappa),c_{iv})$. This gives the same fixed-point calculation in $V$ for the following codes.

* Every code in $V_\kappa$.
* The extender for $j_a$ for every $a<i$. Its seeds are in $V_{\theta_a}$, its base is $V_\kappa$ of size $\kappa$, and its whole code has rank less than $\theta_i$. In particular it is in $V_{j_i(\kappa)}^{M_i}$.

Indeed $M_i$ contains these codes and has every function from any of their finite-power bases into the ordinal under consideration, by $\kappa$-closure. The representatives and the comparisons are therefore the very same. Well-foundedness and order type agree for this set-sized order. The first group proves the induction step for $Q$, and the second proves the claimed fixed points.

Consequently prepending $a$ to a decreasing word does nothing to its coordinate if that word begins above $a$. Otherwise it prepends $a$ to the list. This is the right-to-left maxima rule, proving $c_w=c_{r(w)}$. All these coordinates are below $J(\kappa)$, and subsequent embeddings can only increase that bound or leave it fixed.

### A common projection to the critical point

Define $f$ below $\kappa$ by the following ordinal rule.

* Fix each inaccessible ordinal.
* Otherwise, if $\operatorname{cf}(|x|)=\delta^+$ for an inaccessible $\delta\le x$, return $\delta$.
* Return $0$ in all remaining cases.

The rule is regressive in the weak sense and idempotent. At the root, $J(f)(\kappa)=\kappa$. Every other $c_{iv}$ has cardinality $\theta_i$ and is not inaccessible. This includes the possibility of equality with $\theta_i$, which is singular. Thus $J(f)(c_{iv})=\kappa$ as well, since $M$ contains a rank far above the entire construction. Also $j_i(f)(c_v)=\kappa$ whenever $v$ is empty or begins below $i$. These are precisely the coordinates below the new scale. The cofinality choice is what makes one and the same function work at all of them.

## 5. Why no third test is needed

### Reading one coordinate

Start with the list $v$. Read $w$ from the left, maintaining an unconsumed tail $t$ of $v$.

* A letter $i$ below the head of $t$ leaves the coordinate fixed.
* An equal letter strips the head, using $c_{it'}=j_i(c_{t'})$.
* A larger letter, or any letter when $t$ is empty, finishes this coordinate. Retain its remaining tail and the finishing time. If no such letter occurs, finish at the final $J$.

Before finishing, the head comparisons simply undo the images at the front of the word. At a finishing letter $i$ write $w=p i q$. We have $c_t<\theta_i$ and $H_q(f)\restriction\kappa=f$, hence

$$
j_i(H_q(f))(c_t)=j_i(f)(c_t)=\kappa.
$$

Restoring the preceding letters gives $c_p$. Finishing at $J$ gives $c_w$ by the same calculation.

Here is a direct check of the ordering behind the algorithm. Before finishing, the consumed prefix $a$ of $v$ has been visited and the current stack consists of $a$ followed by a list of letters below the next required letter. For an empty remaining tail the stack is exactly $v$. A matching letter pops the extra list and visits the next prefix of $v$. A larger letter takes the stack strictly above $v$ for the first time. Thus $r(p)$ is the greatest visit at or below $v$. This proves the boxed formula. The only information needed to recover the remaining tail is the longest prefix of $v$ that is marked, removed from $v$.

Two coordinates finish together exactly when their greatest visits agree, equivalently when they lie in the same block. Finish times are nondecreasing in board order. This proves that $P$ and $E$ read the claimed data.

### Reading an arbitrary tuple simultaneously

For any finite tuple of positions, group its entries by finishing time, earliest first. For each group take the tuple $b$ of its remaining coordinates $c_t$ in their original slots. Repetitions are allowed. Define an ultrafilter on the corresponding power of $\kappa$ by

$$
U_b=\{C\subseteq\kappa^{|b|}:b\in J(C)\}.
$$

The answer to the original test is obtained by evaluating its characteristic function in successive ultrafilter limits over these groups, the earliest group outermost. In particular two slots finishing at the same letter must be evaluated **jointly**.

To verify the assertion, let $i$ be the first letter. Entries which survive it are images under $j_i$ of their new coordinates. Suppose the tuple of finishing entries is $b$ and the surviving entries are $j_i(z)$. Permute slots for notation. With $C=H_q(A)$ for the remaining word $q$, the answer is

$$
(b,j_i(z))\in j_i(C)
\quad\Longleftrightarrow\quad
b\in j_i\big(\{x\in\kappa^{|b|}:(x,z)\in C\}\big).
$$

The restriction to $\kappa$ is legitimate because $b$ lies below $j_i(\kappa)$ componentwise. The expression on the right is unchanged when the **outer** $j_i$ is replaced by $J$, since $b$ lies below $\theta_i$ and the section is a ground-model subset of a power of $\kappa$. For fixed $x$ in that section test, the remaining test is exactly the image by $H_q$ of the corresponding section of $A$, as $x$ is fixed. This proves the limit formula by induction, including steps with no finishes. At the final $J$ all remaining entries form one joint group.

The marks determine each remaining tail. The cuts determine the grouping and its order. Thus the trace determines all the answers, as claimed. With one coordinate there is only one group, so the marks alone suffice. Conversely $P$ detects every mark, and $E$ every cut. One could combine these in a single binary relation using the diagonal for $P$ and the off-diagonal for $E$.

This reduction covers all relations on the original $\kappa$, including graphs and sections of arbitrary old functions. It does not require a bound on arity chosen in advance. It is specific to the chosen coordinates and common-factor construction.

## 6. Strength checks and the next operation

**What the strong cardinal contributed.** All the embeddings are factors of one $J$. The sections used in §5 depend on earlier answers. Nevertheless their joint votes at the same tuple below a factor's scale always agree with $J$. The second ingredient is that the final target sees the actual sizes and cofinalities of all the earlier critical images, so one function identifies simultaneous finishes. The visible difference between one and two tests persists even after allowing arbitrary unary predicates.

**A bounded upper bound.** The proof uses a single height. For instance choose the $\theta_i$ recursively as the least eligible fixed points above the preceding successor, starting above $\kappa^+$. Strongness through $\sup_i\theta_i+\omega$ with the critical image above that ordinal already suffices, taking the supremum first and then adding $\omega$. This gives all $h,d$ simultaneously. No lower bound for this embedding realization is claimed. Normal ultrapowers by distinct measures on $\kappa$ cannot directly be the factors used here. Agreement at the single seed $\kappa$ for every old subset of $\kappa$ would make their normal measures equal.

**Even the two particular tests can be imitated with less structure.** Here is a comparison for a *fixed* finite alphabet. Suppose $U_1,\ldots,U_h,U_*$ are distinct normal measures on $\kappa$, with every earlier measure belonging to the ultrapower by every later one. Use their ultrapowers in the same positions as $j_1,\ldots,j_h,J$. There exists a weakly regressive idempotent $g$ such that the fixed-point and equal-value tests for $g$ display exactly the same marks and cuts, simultaneously at every finite depth. This comparison only concerns the two displayed tests. Section 5's assertion about *all* old relations need not hold and in fact fails for words with identical traces.

Here are details of that comparison.

1. The later ultrapower models are $\kappa$-closed. Inside each, the earlier normal measure has hereditary size less than the later critical image, which is inaccessible there. The ordinal ultrapower calculations agree by closure. The argument with $Q$ in §4 therefore still gives the same fixed-point law. All decreasing words with letters earlier than $i$ give coordinates below $j_i(\kappa)$, since every earlier map fixes that bound. This also proves the required separation of the letter intervals.
2. For each $i$, including the final star, consider all seeds $b=c_v$ for earlier letters, including $\kappa$. These are distinct and lie in $[\kappa,j_i(\kappa))$. Write $b=[u_b]_{U_i}$, allowing the representing function to depend on $i$. It is nonconstant modulo $U_i$ and injective on a measure-one set. Indeed, choosing the first earlier repetition where one exists would give a regressive function, hence a constant on a measure-one set if repetitions were prevalent.
3. All the derived ultrafilters $(u_b)_*U_i$ for these indexed seeds are distinct. To see this, normalize one by a function $p$ representing the least nonconstant ordinal in its ultrapower. The normalization of a nonprincipal ultrafilter is unique as an ultrafilter, since any two representatives of that ordinal agree almost everywhere. Here the inverse of $u_b$ on its injectivity set represents precisely that ordinal, by the isomorphism with the original normal ultrapower, where the identity represents $\kappa$. Consequently equality of derived ultrafilters forces the same $U_i$. For this $i$ the inverse functions then agree almost everywhere, so the original seeds agree.
4. There are countably many derived ultrafilters. Give them disjoint large sets by choosing a complementary separating pair for each pair and intersecting at each index. Countable completeness suffices. On the piece for $b$ define a function by the inverse of $u_b$ on its injectivity set, restricted further to where the result does not exceed its input. These restrictions stay large since $b\ge\kappa$. Use the identity elsewhere. For the root seed use the identity as representative. The resulting function $g_0$ satisfies $j_i(g_0)(b)=\kappa$ for all these seeds. Make it idempotent by keeping $g_0(x)$ when that value is fixed by $g_0$, and returning $0$ otherwise. The required equations survive since $j_i(g_0)(\kappa)=\kappa$.

The calculation of §5 for $f$ now applies to $g$. This explains why the visible two-test algebra alone cannot distinguish the two origins.

**A whole-board separation.** At depth zero any two different first letters work. At positive depth take $w=2^d1$ and $w'=2^d2$ on a two-letter alphabet (or use the largest letter $h$ instead of $2$). The common prefix reaches the very last board node. Both subsequent visits are past the board, so the markings and cuts agree. At that last node the old votes are respectively $U_1$ and $U_2$. Thus even the full two-test trace can miss a unary distinction for the separate normal ultrapowers.

### What would genuinely change the problem?

A longer list of predicates on this board cannot help. Even evaluating terms in arbitrary old functions transported by the **same** word and comparing their results is covered by taking the corresponding old relation. In contrast, letting two words use each other's *actual* outputs can lose finiteness immediately.

For example, on the two-letter board with depth one,

$$
H_{1^n}(f)(c_2)=c_{1^n}\quad(n\ge1).
$$

The values are strictly increasing and all below $c_2$. All these histories from $n=2$ on have the same trace on this board. Comparing those outputs across different words recovers an infinite chain. The change in quantifiers matters.

For a fixed finite family of words, closing any finite starting board under their copied $f$'s is again elementary. All new positions belong to the union of their finite prefix paths. Each operation is just taking the greatest point of its path below or equal to the argument. Even unrestricted repeated interaction of these particular operations has this bound.

## 7. Moving between factors creates new positions

On the old positions even the forward factor maps have a simple rule. Something different happens when we ask for the first input that reaches a given position.

For $a<b$ the nested hulls give $k_{ab}:M_a\to M_b$ with $k_{ab}j_a=j_b$ and $k_{bc}k_{ab}=k_{ac}$. These follow by including the smaller uncollapsed hull into the larger one. The maps fix all seeds in $V_{\theta_a}$. On an old coordinate $c_v$, $k_{ab}$ has the following action.

* It fixes the root and coordinates with first letter below $a$ or above $b$.
* It replaces a first letter $a$ by $b$.
* It prepends $b$ if the first letter is strictly above $a$ and at most $b$.

Indeed the positions below $a$ are fixed seeds. At a first letter $a$ use $k_{ab}j_a=j_b$. On later positions $j_a$ fixes the input, so $k_{ab}$ acts as $j_b$.

For a strictly increasing ordinal map $e$ write
$$
L_e(y)=\min\{x:e(x)\ge y\},\qquad L_{ab}=L_{k_{ab}}.
$$
These are nondecreasing contractions in the sense $L_e(y)\le y$, and $L_{e\circ g}=L_g\circ L_e$ by the defining inequality. The closure of a finite list under finitely many such maps is finite. After dropping stationary steps an infinite finitely branching tree of trajectories would give an infinite strict descent.

**A forced triangle of new positions.** Use the least eligible $\theta_i$ convention of §6. Write $c_t$ for the coordinate of the one-letter word $t$. For $a\le t<b$, put
$$
p_a^t=L_{ab}(c_t).
$$
This is independent of the particular $b>t$. It obeys
$$
\theta_a<p_a^a<p_a^{a+1}<\cdots<c_a,\qquad
L_{ab}(p_b^t)=p_a^t\quad(a<b\le t).
$$
In the infinite chain the first display means that every finite initial segment of the indicated sequence lies strictly below $c_a$. No old word coordinate lies in $(\theta_a,c_a)$. With $n$ factors the first backward step from the $n$ one-letter coordinates therefore produces at least $\binom n2$ distinct new positions. With three factors one gets $p_1^1<p_1^2<c_1$ and $p_2^2<c_2$, with $L_{12}(p_2^2)=p_1^2$.

**Proof.** In $M_a$ let $D_a(t)$ be the $t$-th ordinal of the defining sequence of beth fixed points computed there using parameter $\kappa$, and $F_a(t)$ its successor cardinal there. These are below $c_a$, inaccessible in $M_a$. Indeed the recursion finding the next such fixed point stays below any inaccessible above $\kappa^+$ by closed unboundedness of beth fixed points there and taking a limit of cofinality $\kappa^+$. Since $k_{ab}$ fixes $\kappa$, it sends both sequences to the corresponding sequences in $M_b$.

All these computations below $\theta_a$ are correct by rank agreement. Hence $D_a(a)\ge\theta_a$ and in particular $c_a>\theta_a$. If $t<b$, the two values in $M_b$ are the true $\theta_t$ and $\theta_t^+$. Thus
$$
k_{ab}(D_a(t))=\theta_t<c_t<\theta_t^+=k_{ab}(F_a(t)),
$$
so $D_a(t)<p_a^t\le F_a(t)<D_a(t+1)$. This proves strict separation. For $b'>b>t$, $k_{bb'}$ fixes $c_t$. Hence $L_{bb'}(c_t)=c_t$, giving independence of $b$ by composition. Applying the same composition identity with the final index greater than $t$ proves the last formula for the triangle.

**The closure is exactly this triangle together with the old board.** Here is a proof giving every entry of the finite operations. First,
$$
D_a(a)=\theta_a,\qquad \operatorname{crit}(k_{ab})=F_a(a).
$$
Indeed $k_{ab}(D_a(a))=\theta_a$ and $D_a(a)\ge\theta_a$, so equality holds and the map fixes $\theta_a$. The map moves $F_a(a)$ to $\theta_a^+>c_a$. Its first moved ordinal must be a cardinal in the source, since a surjection from a smaller ordinal would otherwise force it to be fixed. There is no source cardinal strictly between $\theta_a$ and $F_a(a)$.

In fact $p_a^t=F_a(t)$ throughout. For $a=t$ this follows from the critical point calculation. If $a<t<b$, the map $k_{at}$ takes $F_a(t)$ to $F_t(t)$. Every smaller input maps strictly below $F_t(t)$ and is then fixed by $k_{tb}$. But $F_t(t)$ itself is taken to $\theta_t^+$. Consequently
$$
L_{ab}(y)=F_a(t)\qquad\text{for }F_t(t)\le y\le\theta_t^+,\quad a\le t<b.
$$

Use $n$ factors and any depth $d\ge1$. Besides the old board $D_{n,d}$, use pairs $(s,t)$ for $1\le s\le t<n$ representing $F_s(t)$. Their row sits strictly between the preceding scale and the start $c_s$ of scale $s$, ordered by $t$. For $1\le a<b\le n$ the complete rule is

| Input | $s<a$ or $s>b$ | $a\le s<b$ | $s=b$ |
|---|---|---|---|
| Nonempty old list $sv$ | unchanged | $(a,s)$ | $r(av)$ |
| Pair $(s,t)$ | unchanged | $(a,s)$ | $(a,t)$ |

Here $sv$ and $av$ denote concatenation. The root is fixed. The middle column follows from the preceding interval formula. The last column follows from $k_{ab}j_a=j_b$ and $k_{ab}(F_a(t))=F_b(t)$, since least inverse recovers an exact preimage.

For the unchanged column the only remaining point to prove is that maps $j_i$ with $i<s$ fix $F_s(t)$ for $t\ge s$, which then gives the same for $k_{ab}$ when $a<b<s$. Compute in $M_s$, using its $\kappa$-closure to agree with the external ordinal ultrapower as in §4. Internally $D=D_s(t)\ge\theta_s$ is a strong limit of cofinality $\kappa^+$, so $D^\kappa=D$. The earlier extender has size below $D$. Each ordinal below $D^+$ has at most $D$ many representatives of predecessors in this ultrapower, by counting supports and functions. Also every function from a base of size $\kappa$ into $D^+$ is bounded there. The ordinal image $j_i(D^+)$ computed on ordinals in $M_s$, is therefore $D^+$ itself. This proves the claim since $F_s(t)=(D^+)^{M_s}$.

Including the backward maps for the original $j_a$'s causes no further growth. They fix the root and inputs with $s>a$. On an old list beginning with $a$ they strip the first letter. All other inputs are sent to the root, since they are between $\kappa$ and $c_a$ inclusive. This completes the upper bound. Every pair $(a,t)$ occurs by applying $L_{a,t+1}$ to $c_t$. Thus the exact size is
$$
\boxed{\binom{n+d}{d}+\binom n2.}
$$

In particular this second extraction is also elementary, now even with all the backward maps acting on one another's outputs. The choice of the least definable scales mattered. It placed separators for the later ranks in every earlier hull.

### Varying the ranks cannot give a larger closure

In fact the same table gives an **upper bound for arbitrary choices** of the $\theta_i$ in §4. Definability allowed us to separate the pairs. Without it several entries can denote the same point. The following proof does not use the sequences $D_a,F_a$.

For $t<b$, the first moved ordinal $\delta_t$ of $k_{tb}$ lies in $[\theta_t,c_t]$, since $c_t$ moves to $c_b$. Its image is a cardinal in $M_b$, strictly above $\theta_t$, hence at least $\theta_t^+$ by rank agreement. Every ordinal below $\delta_t$ stays fixed. This proves
$$
L_{tb}(y)=\delta_t\qquad(\delta_t\le y\le\theta_t^+).
$$
In particular $\delta_t=L_{tb}(c_t)$, independent of $b$ by the previous composition argument. Put $p_s^t=L_{sb}(c_t)$ for $s\le t<b$ as before. Factoring through $t$ now gives
$$
p_s^t=L_{sb}(\theta_t^+),\qquad
\theta_s\le\delta_s=p_s^s\le p_s^t\le c_s.
$$
All these inequalities hold even when $c_s=\theta_s$. The column $a\le s<b$ of the table follows by factoring through $s$ and applying the interval calculation to any input in $[\delta_s,\theta_s^+]$. The column $s=b$ is unchanged by the composition law.

It remains to show that $j_i$ for $i<s$ fixes $\xi=p_s^t$. Work with $k=k_{sb}$ for $b>t$. This $\xi$ is the least ordinal whose $k$-image reaches $\theta_t^+$. Three facts follow.

* $\xi$ is a cardinal in $M_s$. Otherwise its smaller cardinality would map to the cardinality of $k(\xi)$ in $M_b$, already at least $\theta_t^+$.
* $\operatorname{cf}^{M_s}(\xi)>\kappa$. Otherwise $k$ would carry a cofinal sequence of length at most $\kappa$ to its pointwise image, cofinal in $k(\xi)$ but bounded below $\theta_t^+$ by regularity there.
* For each $\beta<\xi$, $M_s$ computes $|\beta|^\kappa<\xi$. Its image is computed at $k(\beta)<\theta_t^+$ with $k(\kappa)=\kappa$, and is at most $\theta_t^\kappa=\theta_t$.

Thus inside $M_s$ every function on the earlier extender's base into $\xi$ is bounded there, and for each bound the number of supported representatives is below $\xi$, counting the fewer than $\theta_s$ supports as well. The ordinal calculation agrees with $V$ by closure. Hence $j_i(\xi)=\xi$. This proves the unchanged column, and completes the argument for arbitrary ranks.

Consequently the table for the canonical choice maps onto every one of these finite algebras by interpreting the pair $(s,t)$ as $p_s^t$ and each old word as its coordinate. No iteration of these backward maps alone can exceed the displayed bound.

### Combining both finite operations

For the canonical factors, even simultaneous closure under all the backward maps and all $H_w(f)$ for $|w|\le d$ adds at most the single position $0$ to the enlarged board. The boxed formula keeps the old nodes inside the board. On a pair $p_s^t=F_s(t)$, the final $J(f)$ returns $\kappa$ by true cardinality. A factor $j_i(f)$ for $i>s$ gives the same answer by rank agreement. But $j_s(f)(p_s^t)=0$, since $M_s$ sees a successor cardinal whose predecessor $D_s(t)$ is singular. Earlier letters $i<s$ fix $p_s^t$ and can be stripped until the first letter at least $s$, or until $J$. At that step the argument is below the current critical image. Only the restriction of the remaining function to $\kappa$ matters, which is $f$. Restoring the stripped prefix $p$ therefore gives $0$ or $c_p$. All maps fix $0$. With $n\ge2$ and $d\ge1$, the extra point really occurs by applying $H_1(f)$ to $p_1^1$.

**Where this leaves the agenda.** The calculations rule out straightforward growth arguments from repeatedly adding old predicates, closing under these copies of the rounding function, or adjoining the backward maps to the word board. What they leave out is the action of embeddings on the *codes of the other embeddings*. For example, copying a short extender $E_b$ by $j_a$ changes its critical point to $c_a$. Testing this transported extender at the new factor thresholds is a different operation from composing the original ordinal maps. I would next ask whether its least inverse preserves the same finite set, and if it does not, which new positions appear. There is no claimed lower bound for that further problem.

## 8. Sources, checks and scope

* [Hamkins, *Gap forcing*, Lemma 9](https://arxiv.org/pdf/math/9808011) gives the natural strongness embedding and closure calculation. The proof above specifies the seed ranks and closure actually used.
* [Dougherty–Jech, *Finite left-distributive algebras and embedding algebras*](https://arxiv.org/abs/math/9209202) is a benchmark for what one wants from a finite quotient. The binary operation here is word concatenation. It does not include the application operation of that paper.
* [Hayut–Poveda, *The Gluing Property*](https://arxiv.org/abs/2212.03333) concerns the realization of many measures in an embedding. The argument here uses common factors of an existing extender and does not invoke a gluing hypothesis.
* I did not find this exact finite quotient in the targeted literature search. That is not a claim of originality. The arithmetic target in the [agenda](../../program/questions-by-cardinal/README.md#strong) remains open.

Run `python check-strong-word-traces.py` with assertions enabled. It constructs all marked subtrees with optional cuts for the tabulated boards, checks their shortest representatives by two algorithms, compares the two counting methods, and tests 12,770 word/board pairs with left and right extensions. For 40 additional boards it checks that the factor tables are ordered, contracting and closed, generate exactly the displayed positions, and satisfy the reversed composition identities. It does not check the set theory.
