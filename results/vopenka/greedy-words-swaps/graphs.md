> **Provenance.** Imported 2026-12-31. Source: branch cardinals/greedy-words-swaps, commit 6f395a6d4be8, path jobs/2026-12-30-greedy-words-swaps/graphs.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The theorem that for every m the question with exactly half the products is equivalent to GW_m over PA is checked by a second reader (Claude, claude-opus-5-6; two reports). Changes at import: 1 link remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-gw-equivalent-forms-summary.md](../../../reviews/2026-12-31-claude-gw-equivalent-forms-summary.md), for that claim only.

# Half the products

30 December 2026. Paper proof. This gives a direct finite equivalence with [Greedy Words, §1](../../unf/copying-jumps/Vopenka-greedy-words.md). It does not depend on the proposed consistency reversal.

## Question

Fix $m\ge1$. For every $n,d\ge2$ and nonempty set $F$ of ordered triples of distinct positions from $1$ to $2d$, can we do the following?

Take a finite ordered partial magma $A$. Every row $x\mapsto ax$ is strictly increasing, uses inputs and outputs below $a$, and preserves and reflects product triples on its domain. Split $A$ into $m$ nonempty consecutive intervals.

Make a graph on $A^d$. For two distinct words, put the lexicographically larger first and concatenate them into $w$. Join the words if **exactly half** of the triples $(i,j,k)$ in $F$ satisfy
$$
w_i w_j=w_k.
$$
An undefined product fails. Each ordered triple counts once.

Find an independent set $K$ and nested subsets $X_0\subseteq\dots\subseteq X_n$ of $A$.

* In each interval its minimum lies in $X_0$ and its maxima $b_i$ in $X_i$ increase strictly.
* For $i<n$, $X_{i+1}$ contains all defined products from $X_i$ and all letters of the lexicographically first earlier neighbor in $K$ of each word in $X_i^d\setminus K$. Each such neighbor must exist.
* In each interval for $i<j<n$, a row named in $X_{j+1}$ maps $S=X_{n-1}\cap(-\infty,b_j]$ into $X_n$, fixes everything there below $b_i$ and sends $b_i,b_j$ into the interval above $b_j$. Applying it coordinatewise preserves and reflects $K$ on $S^d$, also if the first position instead holds any one letter of $X_{i-1}$ left unchanged. Take $X_{-1}=\varnothing$.

The graph uses one score, no choice of patterns, no product appended to words, and no dictionary. A pair of words interacts only through product triples on their actual letters. The rule is symmetric because the larger word is always put first.

## Theorem

For every $m$ this question is equivalent to $\mathsf{GW}_m$ by uniform primitive recursive transformations, provable in PA. In particular the equivalence holds for the diagonal questions. Any independently established upper or lower bound on GW transfers. The draft lower bound for GW still needs its own review.

An intermediate version allows **every graph rule determined by the induced ordered partial magma on the $2d$ entries**. In other words, a finite truth table chooses the edges as a function of all order, equality and product triples on those positions. This is also equivalent. Here and below a triple $xy=z$ compares three actual entries. Products outside the entries do not appear in that diagram.

The argument has two independent parts. First a recursive greedy scan can interpret any local graph. Second a single score can represent all GW conflicts using extra coordinates of earlier words. Both transformations work on finite witnesses.

### GW gives every local graph

For the desired graph let $E(x,y)$ be the rule on a larger tuple $x$ and a smaller tuple $y$. Run the original GW question with longer words. We describe its pattern list. Write $[U]$ for the assertion that word $U$ is kept in that scan.

Use words of the form
$$
(x,\ \text{tags},\ g,\ y,\ u,v)
$$
where $x,y$ are $d$-tuples. Tags are a fixed increasing list of distinct letters and $g$ is one of them. Fill unused places with the least tag. An ordinary pattern copies the tag block, tests the source gate $g$ by matching it to the corresponding copied tag, and sets every target position by copying a source position. A free target position is simply left unconstrained. Align the gates in increasing order so each ordinary call goes to a smaller gate at the same $x$. One exception below can change $x$.

The root $R(x)$ has the highest gate, with everything after the gate filled by the least tag. Its only potential blockers are lower words $G(x,y)$, one for each arbitrary $y$, ordered by $y$. The two potential blockers of $G(x,y)$ are as follows.

1. A lower word expressing $\neg E(x,y)$ by NOR gates.
2. A lower word $C(x,y)$ whose only pattern goes to $R(y)$. This is the exception changing the first tuple.

Indeed $R(y)$ is earlier than $C(x,y)$ exactly when $y<x$, since on a tie the root gate is higher. Hence for all $x,y$ over the last stage of the witness
$$
[G(x,y)]\quad\Longleftrightarrow\quad
E(x,y)\ \land\ y<x\ \land\ [R(y)].
$$

For clarity, every Boolean gate uses its selected lower inputs as potential blockers, computing NOR. An atomic product $ab=c$ can be tested by going to a lower terminal with final two letters $a,b$ and matching $c$ against its appended product. A terminal has no outgoing patterns. This computes the negated atom. The equality test identifies two source letters with one target slot. For strict order $a<b$ use a special test word with $b$ in a comparison slot after its gate and a low flag immediately afterward. Its pattern copies the same gate, replaces $b$ by $a$ and raises the flag, making a terminal earlier exactly when $a<b$. Test the flag as well as the gate. Allocate these two slots in all words if needed. An extra negation gives either sign. All calls from $G$ are deterministic once $x,y$ are given, using only their letters and the tags. A full final box in the dictionary therefore suffices, regardless of its other words. In particular the root formula uses no evaluation of the scan on an assumed well-order beyond this finite witness.

With $L$ tags take GW height $L+n$. Choose the first $L$ bottom-interval maxima as tags, and take $X'_i=X_{L+i}$. Define $K$ only on $(X'_n)^d$ by $[R(x)]$, leaving every other word out. The displayed equivalence gives independence. For $x\in (X'_i)^d$ with $i<n$ and rejected root, the first actual blocker has form $G(x,y)$ with $y\in (X'_{i+1})^d$ by the old stage rule. It is the first earlier neighbor in $K$ by the same equivalence and the order of the $G$ words. All tags are fixed by all required rows. At the root the first letter of $x$ occurs only in position one, so the old frozen test applies verbatim. The unchanged table, intervals and shifted stages discharge the other requirements.

This also proves the graph implication for rules with far more Boolean complexity than the single score needs.

### Half the products gives GW

Fix original GW input $d,n$ and a list of patterns. Use enlarged words with an ordinary $d$-letter head followed by extra letters. In comparing two enlarged words denote their heads by $x,y$, in that order. Read extra letters **only from the second word**, named $r,z$ and some further slots to be specified.

First consider the following truth test.

* Require $r x_i=x_i$ for all $i$, and require that the two heads differ, using $r x_i=y_i$ to test equality in each position.
* Test a match on any original pattern. An ordinary comparison $x_i=y_j$ becomes $r x_i=y_j$. A comparison with one appended product is already a product triple. A comparison of both appended products becomes the conjunction $x_{d-1}x_d=z$ and $y_{d-1}y_d=z$.

Every atom now uses only three positions of the concatenation. A passing test implies a genuine original match with distinct heads. Conversely a genuine match between distinct heads passes for any $r$ fixing $x$ and suitable $z$. There is just one possible product on either side, so a single extra $z$ suffices, and when not needed it can be arbitrary.

**One score implements this test.** Number its atomic tests $0,\ldots,s-1$. Put $N=2^s$. Give the $i$th test multiplicity $2^i$ so its total score together with the others is a number $P<N$. For each accepting number $t$ add one new slot $a_t$ in the second word and give the test $r x_1=a_t$ multiplicity $2N-1-t$. Aim for total score $T=2N-1$. Every new weight is at least $N$, so exactly one new test must succeed and it must be indexed by $P$. Conversely when $P$ is accepted the desired bit can be set by choosing $a_P=x_1$ and every other $a_t$ different from $x_1$.

To make $T$ an exact half, write $D$ for the current total multiplicity and take $M>D$. Add $M$ copies of $r x_1=x_1$ and $2T+M-D$ copies of $x_1 x_1=x_1$. The latter always fail by the input restriction on rows. The new half is $T+M$, unreachable when $r$ fails to fix $x_1$. When it does fix $x_1$, this is exactly the intended test.

**Remove multiplicities and repetitions of positions.** Let $W$ be the number of triples counted with multiplicity so far. Call the positions actually used by these triples original positions. For each such position $p$ introduce a block $B_p$ containing $p$ and more than $3W$ fresh copies, all fresh positions placed in the second word's suffix. Replace each occurrence in the $W$ triples by its own fresh copy. This gives $W$ distinct triples of distinct positions. Further copies can be unused in this step.

For each block use $W+1$ fresh pairs of positions $(u,v)$, also in the second suffix. For each pair and each $q\in B_p$ insert both
$$
(u,q,v),\qquad (v,q,u).
$$
The inserted triples are all distinct, and disjoint from the first $W$ triples. Of each two at most one can succeed, since the row name exceeds the output. For a fixed pair the possible orientation is determined by the order of the letters at $u,v$. If every $q$ in the block succeeds in that orientation, injectivity forces the block to be constant.

If a block is nonconstant, each of its $W+1$ pairs loses at least one success relative to half. If all blocks are constant but an inserted pair fails at any position, it fails on the whole block, losing more than $W$ successes. Neither loss can be compensated by the first $W$ triples. Thus exactly half requires all blocks constant and every inserted pair attaining its maximum. In that case it is precisely the former test. To realize a passing test, copy the original letters and use for $u$ a row fixing every original letter and for $v$ the common letter of its block.

**Project the witness.** Request height $H=n+9$. Put $Y_i=X_i$ for $i<n$ and $Y_n=X_{n+1}$. This last gap will accommodate the images of jumps. For distinct heads from $X_{n+2}$ an original match with the earlier head $y$ is realized by a suffix of $y$ in $X_{H-1}$. Use the top-interval jump at $i=n+3$, $j=n+4$ for $r$. Its name belongs to $X_{n+5}$ and it fixes every letter of $X_{n+2}$. The shared product if needed is in $X_{n+3}$. Two different letters are available for setting bits because the maxima increase. To supply the extra pairs in the last construction, use the top-interval jump at $i=n+6$, $j=n+7$. Its name lies in $X_{n+8}$ and it fixes every original letter used so far, all of which can be chosen in $X_{n+5}$.

All enlarged words over $X_{H-1}$ with a common head have the same $K$ status. They have exactly the same earlier neighbors in the entire graph, since the score ignores the first suffix and equal heads are never joined. Independence and the requirement of an earlier neighbor for every nonmember in the box prove the assertion.

Let $B$ consist of the heads over $X_{n+2}$ whose enlargements in this box belong to $K$. No later member of $B$ can match an earlier one, by realizability of suffixes and independence. For $x\in X_i^d\setminus B$, $i\le n+1$, extend $x$ using only its first letter. Its first earlier neighbor in $K$ is over $X_{i+1}$, with head $y\in B$ genuinely matching $x$. A smaller such head in $B$ could be extended to a still earlier neighbor by the realization argument. Thus $y$ is the least matching earlier member of $B$.

Use the dictionary $Y_n^d\cup B$. Its greedy scan keeps exactly $B$ by induction, with the required first blockers. Use the stages $Y_i$ and the original rows at $i<j<n$. These rows map all required inputs into $Y_n$, since the name belongs to $X_{j+1}\subseteq X_n$ and product closure puts every output on $X_{n-1}$ in $X_{n+1}$. To test a jump append a suffix of copies of a letter in $S$, for example the minimum of the whole alphabet. The extra letters and their images belong to $X_{H-1}$, so the test projects to heads. This also works when the first position is left unchanged. Thus the projected data meet all GW requirements.

## What is simplified

The graph question has no dictionary and no family of conjunctions. Each edge uses a single exact count on the existing product relation. The primitive recursive conversion to a set of triples can be very large. The proof also shows that this apparently elementary score can implement arbitrary Boolean tests through extra positions. Consequently this simplification by itself does not resolve the concern about simulating finite model fragments. The main strength of the result is a reversible change of the finite combinatorics, with no appeal to the contested parts of the earlier lower proof.

## Finite checks

Run `python3 graphs_check.py` with assertions enabled. The script checks 4,244 cases of the score and padding calculation (all Boolean tables through three atomic bits), 3,840 clone-pair cases on all four-letter increasing row systems with inputs and outputs below the name, and 32,768 root-gate simulations on five vertices with arbitrary diagonal bits. These tests cover local calculations. They do not verify the whole translation, the PA metatheorem or either large-cardinal bound.
