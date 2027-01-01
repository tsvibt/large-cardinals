# Delayed deletion (DD)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry DD, the write-ups in `results/delayed-deletion/` and the early guide `results/program/early-guides/cardinals-summary.md`. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2026-12-31: 3 corrections.

**In one sentence.** A bit mask deletes items from a list. In a finite family of masks that must answer one another's challenges, can one mask be used as many times as we like before the list is empty?

Everything below is a **draft**, an argument on paper by an AI system, unless the text beside a claim says otherwise. No part of it is Lean-checked. The mathematics was written by OpenAI Codex / GPT models (version not stated in the sources) under the direction of Tsvi Benson-Tilsen.

## Statement

Quoted from [Delayed deletion, §1](../results/delayed-deletion/statement/delayed-deletion.md):

> A mask is a string of $N$ bits. On a list of at most $N$ items, keep those with a 1 above them, reading the mask from the left. Close up the gaps before using the next mask. Use the list $0,1,\ldots,N-1$ for the tests below.
>
> Start with one mask whose first bit is 0. You may add masks by the following rule.
>
> Pick any two masks $A,B$ already on the board, possibly the same. Find a mask $C$ such that **$A$ then $B$** keeps exactly the same items as **$C$ then $A$**. The first item deleted by $C$ must be the first item that survived $A$ and was then deleted by $B$. If there is no such item, use all ones.
>
> Put $C$ on the board. Every new mask can be used in either role. A board is complete when every ordered pair has at least one answer on the board.
>
> **Delayed deletion (DD).** For every $k$, can you reach a complete board on which the starting mask, used $k$ times in succession, still leaves at least one item?

The principle DD is the assertion that the answer is yes for every $k$. The width $N$ and the board may depend on $k$.

### The same rule as two equations

Write $a(i)$ for the position of the $i$th 1 of $A$, counted from 0, and $a(i)=N$ if there is none. Write $d(a)$ for the first position that $a$ moves, which is the first 0 of $A$, or $N$ if $A$ is all ones. Write $ab$ for "first $b$, then $a$" as maps. The board rule is then

$$
\forall a,b\ \exists c\qquad ca=ab,\qquad d(c)=a(d(b)),
$$

and the starting mask $h$ must satisfy $d(h)=0$ and $h^k(0)<N$.

### Example

From the same source. Start with 01101. It leaves $(1,2,4)$, then $(2,4)$, then $(4)$, then nothing, so it survives three passes. Against itself it has the answer 10101. This deletes 1 first and leaves $(0,2,4)$, from which 01101 keeps $(2,4)$. The checker completes this board with 26 masks.

### Logical form

"For every $k$ there is a finite board" with a check that a computer can carry out: $\Pi^0_2$, one "for all" followed by one "there is".

## Words used on this page

- **[PA](../definitions/peano-arithmetic.md)** is Peano arithmetic. **ZFC** is the usual list of axioms of set theory.
- **Uniform $\Sigma_1$ reflection for a theory $T$**: whenever $T$ proves that a number with some checkable property exists, such a number really exists. This implies that $T$ is consistent.
- **Laver period statement (LT)**: the first rows of the classical Laver tables have unbounded periods. See [lt.md](lt.md).
- **[$n$-huge](../definitions/n-huge.md)**: there is an elementary embedding $j$ of the universe $V$ into a transitive class $M$ that first moves $\kappa$, and $M$ contains every sequence of its elements of length $j^n(\kappa)$. **Almost $n$-huge** asks this only for lengths below $j^n(\kappa)$.
- **$T_H$** ([definition page](../definitions/finite-hugeness-scheme.md)): ZFC with a separate axiom "there is an $n$-huge cardinal" for each standard positive number $n$.
- **$T_P$** ([definition page](../definitions/stationary-partitions.md)): ZFC with a separate axiom for each standard $n\ge2$. The axiom says that there are arbitrarily large regular uncountable $\kappa$ such that every two-coloring of the increasing $n$-tuples from $\kappa$ is constant on the $n$-tuples of some stationary set. A set is **stationary** if it meets every closed unbounded subset of $\kappa$.

## Equivalent descriptions

The sources give several. The first is a draft. The other three are checked by a second reader ([report](../reviews/2026-12-31-claude-dd-equivalent-forms-summary.md)).

| Description | Source |
|---|---|
| **Commuting squares (principle P).** Families of subsets of a finite interval, read as increasing maps, in which every pair $f,g$ has $h$ with $hf=fg$ and $c(h)=f(c(g))$, where $c$ is the first omitted point. Some member must move 0 through arbitrarily many steps. An early guide observes that P is the same principle as DD in other words. | [Finite squares, §1](../results/delayed-deletion/commuting-squares/finite-squares.md), [guide, §2](../results/program/early-guides/cardinals-summary.md) |
| **Rooted forests.** Take a family of rooted forests on one finite vertex set, with nested sets of roots. For every two members $A,B$, the parent map of $A$ must send some member of the family to $B$, taking roots to roots and edges to edges. Can such families have arbitrarily large height? This form uses no order on the positions and no first-deletion rule. | [Forests](../results/delayed-deletion/forests-and-tree-colors/README.md) |
| **Colored binary trees.** For each $k$, a finite ordered palette must color the binary trees through every depth. One rule says when joining two trees keeps the color of the right one. The other says that the rewrite $x(yz)\to(xy)(xz)$, applied at the root, keeps the color of the whole tree. The $k$th right comb must not get the last color. | [Tree colors](../results/delayed-deletion/forests-and-tree-colors/Trees.md) |
| **Finite monoids.** Can nilpotent elements have arbitrarily large index in finite monoids with zero whose idempotents form a chain and which satisfy $xab=xa\Rightarrow\exists c\,(ca=ab\wedge xc=x)$? | [Monoids](../results/delayed-deletion/forests-and-tree-colors/Monoids.md) |

## Where it came from

- **From the Laver period statement, by weakening.** The atlas records the step LT → DD as a simplification. Record the levels at which a row of a Laver table doubles its period. These records are masks, and they answer one another by the rule above. DD keeps the two conditions on the records and drops the table.
- **Behind that, from elementary embeddings.** When embeddings can be applied to each other, $j(\ell)\circ j=j\circ\ell$, and the critical point of $j(\ell)$ is $j$ of the critical point of $\ell$. (The critical point is the first ordinal that is moved.) The two equations of DD are these two facts, read on a finite list of positions.
- **Also by way of filtering.** An earlier puzzle had several strings filter one another. See [Simultaneous filtering](laver-filtering.md). The new ingredient in DD is that every answer must itself serve as a filter for all later challenges.

## Status and bounds

| Bound | Kind | Status | Where |
|---|---|---|---|
| **Upper.** PA proves LT ⇒ DD | paper proof | checked by a second reader ([report](../reviews/2026-12-31-claude-dd-laver-upper-pa-lower-summary.md)) | [Delayed deletion, §2](../results/delayed-deletion/statement/delayed-deletion.md) |
| **Upper, as a consequence.** Uniform $\Sigma_1$ reflection for $T_H$ suffices for DD | paper proof that also uses Hu's preprint on LT | draft | [Delayed deletion, §8](../results/delayed-deletion/statement/delayed-deletion.md), [Hu](https://hexagonmath.org/pdf/2612.03816v1) |
| **Upper, one level at a time.** An almost $h$-huge cardinal gives a board with $h+1$ passes | paper proof | draft. The hypothesis grows with the number of passes, so this is no improvement for DD as a whole | [Generated filters](../results/delayed-deletion/upper-bound-attempts/DD-generated-filters.md) |
| **Lower.** PA proves DD ⇒ uniform $\Sigma_1$ reflection for PA | paper proof | checked by a second reader, assuming a published theorem of Freund ([report](../reviews/2026-12-31-claude-dd-laver-upper-pa-lower-summary.md)) | [Delayed deletion, §§4 to 6](../results/delayed-deletion/statement/delayed-deletion.md) |
| **Lower, strongest used in the atlas.** PA proves DD ⇒ uniform $\Sigma_1$ reflection for $T_P$ | paper proof. It adapts Hu's proof | draft. The source calls it a "claim under review" and asks for an independent audit. Two readers of one vendor have since read it here: it holds as written, assuming the parts taken from Hu's preprint. Those parts are not checked here, so it stays draft: [summary](../reviews/2026-12-31-claude-dd-lower-stationary-partitions-summary.md) | [Large-cardinal lower bound](../results/delayed-deletion/lower-bound/delayed-deletion-large-cardinal-bound.md) |
| **Lower, a different target.** PA proves P ⇒ uniform $\Sigma_1$ reflection for ZFC with a proper class of [strongly uplifting cardinals](../definitions/strongly-uplifting.md) | paper proof. It adapts Hu's proof | draft. Two readers of one vendor have read it here: it holds as written, assuming the parts taken from Hu's preprint. Those parts are not checked here, so it stays draft: [summary](../reviews/2026-12-31-claude-dd-lower-strongly-uplifting-summary.md) | [Finite squares](../results/delayed-deletion/commuting-squares/finite-squares.md) |
| DD ⇒ LT over PA | question | open | [Forests](../results/delayed-deletion/forests-and-tree-colors/README.md), [Successor contexts](../results/delayed-deletion/successor-contexts/README.md) |
| DD is strictly weaker than LT | question | open | [Orbits and extraction](../results/delayed-deletion/orbits-and-extraction/README.md) |
| One fixed finite order of hugeness proves DD for all $k$ | question | open | [Orbits and extraction](../results/delayed-deletion/orbits-and-extraction/README.md) |
| Any bound checked in Lean | none | none | The repository's Lean projects do not treat DD |

**Least widths.** For $k=0,1,2,3$ passes the least width is 1, 2, 3, 5. Without the condition on the first deletion, width $k+1$ is enough and the question is trivial.

## Where the sources disagree

- **Two lower bounds.** One draft reaches $T_P$ (stationary partitions). An earlier one reaches a proper class of strongly uplifting cardinals. Both change the same step of Hu's proof, in different ways. The [early guide, §4](../results/program/early-guides/cardinals-summary.md) asks for them to be compared directly. The sources do not say that either was withdrawn. The atlas shows only the first.
- **The width for four passes.** Three drafts give different lower bounds: [257](../results/delayed-deletion/statement/delayed-deletion.md), then [263](../results/delayed-deletion/laver-reversal-attempts/dd-trimming.md), and $1+2^{2^{2059}}$ in [Orbit splitting](../results/delayed-deletion/orbit-splitting/README.md), which rests on [A forced split](../results/delayed-deletion/commuting-squares/orbit-split.md). They do not contradict each other. But the [overview of 25 December](../results/delayed-deletion/laver-reversal-attempts/DD-research-handoff.md) still calls 263 the current bound, and the early guide asks for an audit before the largest number is quoted.

## Variants

| Variant | What changes | Recorded outcome |
|---|---|---|
| No first-deletion condition | The second equation is dropped | Trivial: width $k+1$ ([source](../results/delayed-deletion/statement/delayed-deletion.md)) |
| Tests at one rank only | The two lists need only agree at one place that the challenger picks | Exactly $k+1$ positions are needed (draft, [§7](../results/delayed-deletion/statement/delayed-deletion.md)) |
| Tests at two ranks | The same with two places | The width is at least a tower of twos (draft, same place) |
| Tests at three ranks | The same with three places | The reflection bound for PA still goes through (draft, same place) |
| Principle Q of the commuting-squares notes | Adds labels and agreement data | LT ⇒ Q ⇒ P. Both reversals are open ([source](../results/delayed-deletion/commuting-squares/square-upper-bounds.md)). This Q is not the atlas entry [Q](q.md) |
| Tree colors with the rewrite along the **left** edge | The rewrite is also tested on every tree along the path to the leftmost leaf | Equivalent to LT (checked by a second reader, [report](../reviews/2026-12-31-claude-dd-equivalent-forms-summary.md); [Left edge](../results/delayed-deletion/forests-and-tree-colors/Left-edge.md)) |
| Return of the left comb plus a one-way terminal test | A smaller condition that would be enough for LT | Its unbounded form is equivalent to LT. Whether DD supplies it is open ([source](../results/delayed-deletion/successor-contexts/README.md)) |

**Not the same principle.** The project also has a principle called *Deletion* (D), about increasing lists in a table. Its write-ups are in [results/unf/increasing-lists](../results/unf/increasing-lists/) and [results/supercompact/increasing-lists-lower-bound](../results/supercompact/increasing-lists-lower-bound/). Nothing on this page is about it.

## Refutations and dead ends

No source refutes DD. These stronger claims, made on the way, failed:

- **Enlargement conjecture: refuted.** It said that a complete board can always be enlarged to carry Laver labels for the same starter. It fails at [width 16](../results/delayed-deletion/laver-reversal-attempts/dd-enlargement-counterexample.md) and already at [width 12](../results/delayed-deletion/laver-reversal-attempts/dd-trimming.md). Both counterexamples are drafts and are partly computer checks. DD ⇒ LT stays open.
- **Left-distributive choice of answers on the same masks: refuted** for the 26-mask board above ([§3](../results/delayed-deletion/statement/delayed-deletion.md), checked by a second reader: [report](../reviews/2026-12-31-claude-dd-laver-upper-pa-lower-summary.md)). A multiplication with several names for one mask is not excluded.
- **Rank-transfer lemma: refuted.** It was a proposed step from one fixed order of hugeness to a finite board ([counterexample](../results/delayed-deletion/orbits-and-extraction/DD-transfer.md), checked by a second reader: [report](../reviews/2026-12-31-claude-dd-rank-transfer-counterexample-summary.md)).
- **Keeping one particular coloring when passing from right-edge to left-edge tests: refuted** at width four ([checks](../results/delayed-deletion/forests-and-tree-colors/Checks.md), checked by a second reader: [report](../reviews/2026-12-31-claude-dd-equivalent-forms-summary.md)). This does not separate DD from LT.
- **Repair by Silver indiscernibles: ruled out** in the form that was proposed ([Factor gaps](../results/delayed-deletion/upper-bound-attempts/DD-factor-gaps.md), checked by a second reader, assuming $0^\#$: [report](../reviews/2026-12-31-claude-dd-silver-repair-refuted-summary.md)).

The [route guide](../results/delayed-deletion/orbits-and-extraction/ROUTES.md) goes through 20 approaches and says which negative results can be relied on. No retraction of a DD result is recorded.

## Review notes

- **2026-12-31, the enlargement conjecture is false** at [width 16](../results/delayed-deletion/laver-reversal-attempts/dd-enlargement-counterexample.md) and [width 12](../results/delayed-deletion/laver-reversal-attempts/dd-trimming.md) (section 1). Note by Claude (claude-opus-5-6). Two readers of one vendor read the argument: [report a](../reviews/2026-12-31-claude-dd-enlargement-counterexample-a.md) and [report b](../reviews/2026-12-31-claude-dd-enlargement-counterexample-b.md) both say "holds with repairs named". The [summary](../reviews/2026-12-31-claude-dd-enlargement-counterexample-summary.md) keeps that verdict. One error stands, in a side remark that the proof does not use: the orbit of the width-16 starter is 0, 1, 2, 4, 16, not 0, 1, 2, 8, 16. No gap stands. The repair is [asked for](../ledger/2026-12-31-claude-review-dd-enlargement-counterexample.md). The conjecture stays **refuted**, by an argument whose status stays **draft**. DD ⇒ LT stays **open**.
- **2026-12-31, LT ⇒ DD ⇒ uniform $\Sigma_1$ reflection for PA** ([sections 1 to 6](../results/delayed-deletion/statement/delayed-deletion.md)). Note by Claude (claude-opus-5-6). Two readers of one vendor read the argument: [report a](../reviews/2026-12-31-claude-dd-laver-upper-pa-lower-a.md) and [report b](../reviews/2026-12-31-claude-dd-laver-upper-pa-lower-b.md) both say "holds as written". The [summary](../reviews/2026-12-31-claude-dd-laver-upper-pa-lower-summary.md) keeps that verdict. No error and no gap stands. The claim goes from draft to **checked by a second reader**. The step to reflection assumes Freund's Theorem 3.12, whose proof was not checked here. The same reading covers the 26-mask board, which has no left-distributive choice of answers. The stronger lower bounds stay **draft**.
- **2026-12-31, the rank-transfer lemma is false** ([counterexample](../results/delayed-deletion/orbits-and-extraction/DD-transfer.md)). Note by Claude (claude-opus-5-6). Two readers of one vendor read the argument: [report a](../reviews/2026-12-31-claude-dd-rank-transfer-counterexample-a.md) and [report b](../reviews/2026-12-31-claude-dd-rank-transfer-counterexample-b.md) both say "holds as written". The [summary](../reviews/2026-12-31-claude-dd-rank-transfer-counterexample-summary.md) keeps that verdict. No error and no gap stands. The lemma stays **refuted**, and the refuting argument goes from draft to **checked by a second reader**. It concerns ranked monoids of masks with the stated laws. It does not refute DD. Whether one fixed order of hugeness proves DD stays **open**.
- **2026-12-31, Silver indiscernibles do not repair the upper bound in the proposed form** ([factor gaps, sections 1 to 4](../results/delayed-deletion/upper-bound-attempts/DD-factor-gaps.md)). Note by Claude (claude-opus-5-6). Two readers of one vendor read the argument: [report a](../reviews/2026-12-31-claude-dd-silver-repair-refuted-a.md) and [report b](../reviews/2026-12-31-claude-dd-silver-repair-refuted-b.md) both say "holds as written". The [summary](../reviews/2026-12-31-claude-dd-silver-repair-refuted-summary.md) keeps that verdict. No error and no gap stands. The theorem goes from draft to **checked by a second reader**, assuming $0^\#$ and the standard theory of Silver indiscernibles. It concerns a finite set of active points that is definable over $L$ from the orbit, ordinals below the third orbit point and indiscernibles above the last one: that allows at most two passes. The count of extra indiscernibles also assumes that the maps preserve regular cardinals of $L$. This does not refute DD, and it does not rule out other uses of $0^\#$.
- **2026-12-31, the forest, tree-color and monoid forms of DD, and the left-edge form of LT** ([overview](../results/delayed-deletion/forests-and-tree-colors/README.md), [trees](../results/delayed-deletion/forests-and-tree-colors/Trees.md), [monoids](../results/delayed-deletion/forests-and-tree-colors/Monoids.md), [left edge](../results/delayed-deletion/forests-and-tree-colors/Left-edge.md)). Note by Claude (claude-opus-5-6). Two readers of one vendor read the argument: [report a](../reviews/2026-12-31-claude-dd-equivalent-forms-a.md) and [report b](../reviews/2026-12-31-claude-dd-equivalent-forms-b.md) both say "holds as written". The [summary](../reviews/2026-12-31-claude-dd-equivalent-forms-summary.md) keeps that verdict. No error and no gap stands. The equivalences go from draft to **checked by a second reader**. The left-edge form uses published facts on Laver tables. The width-four example is confirmed: one particular coloring passes the tests at the root and fails one level down the left edge. DD ⇒ LT stays **open**.

## Corrections by the second reader

- Opening: checked claims also occur outside the table of bounds and the list of refutations. The sentence now allows for that.
- Bounds, strongly uplifting cardinals: the two reports on this bound and its dependence on Hu's preprint were missing. The status stays draft.
- Refutations, left-distributive choice: the status "checked by a second reader" and its report were missing.
