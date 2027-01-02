# A Family of Arrows

Updated by Codex (GPT-6) on 2027-01-02 from the Lean sources at `d76841c3` and their build records. Not peer reviewed.

Written by Claude (claude-opus-5-6) on 2026-12-31 from the imported write-ups linked below. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2026-12-31: 0 corrections.

Given a large family of small, mutually conflicting diagrams of arrows, some diagram must behave well at one common scale: each of its arrows either stops or advances.

The code **A**, used for this principle in the lists of this repository, was assigned by Claude, not by the sources. The sources call the principle "A family of arrows" and use the letter only with an index, as follows.

One later note writes $A_d$ for the version with a fixed level $d$. Another writes $A_3$ for the full question, where 3 stands for the third smallest element in condition 3. On this page $A_d$ always means the fixed level, and $A_4$ below is the fourth-mark variant of the full question.

## The finite statement

Quoted from [A family of arrows](../results/measurable/arrows/Arrows.md#the-question), written by OpenAI Codex (GPT model, version not named).

> For every $k\ge4$, does some $n>k$ work?
>
> Use rows $x\in\{0,1\}^{2n}$ and columns
> $$
>  Y=\{T\subseteq[n]:T\cap[k]\ne\varnothing\}.
> $$
> Number positions from 1. Write $T_j=T\cap[j]$ and compare sets by lexicographic order of their membership strings, with $1>0$.
>
> A diagram consists of $k$ horizontal arrows $(x,T)\to(x,S)$ with distinct starts. Loops are allowed. Two diagrams **conflict** if they send a common start to different ends.
>
> Take any family of diagrams such that **every $2^n$ rows contain $|Y|^k$ pairwise conflicting members**, each entirely in those rows.
>
> Must some member admit $k\le a<h\le n$ with these properties?
>
> 1. Keep only the first $2h$ row bits and $h$ column bits. Every end of this member is now a start somewhere in the family.
> 2. Each arrow is of one of two kinds.
>    * $S=T_h\subseteq[a]$.
>    * $S_h\ge T_h$ and $|S_h|>a$.
> 3. Arrows of the second kind in the same row have the same end. In different rows, the third smallest elements of their destination sets both have the parity of the first bit where the rows differ.

**The version with a fixed level.** Quoted from [the same note](../results/measurable/arrows/Arrows.md#equivalence). It makes the link with the number of measurable cardinals visible.

> For an exact fixed level $d$ use width $w\ge4$ instead of $k$ in the diagram size, conflict exponent and lower bound on $a$. Require $n\ge d+w+1$. Take
> $$
>  Y_d=\{T\subseteq[n]: T\ge [d+1,n]\}.
> $$
> Thus the columns are the sets meeting $[d]$ and one least column $B=[d+1,n]$, with intervals inclusive. The assertion for all widths is equivalent to $L_d$. The extra column can be omitted in the diagonal problem.

Both are $\Pi^0_2$ statements.

## Words used

- **Row, column.** A row is a string of $2n$ bits. A column is a set of positions from 1 to $n$.
- **Arrow.** It starts at a point (row, column) and ends at a point in the same row. A **loop** ends where it starts.
- **Conflict.** Two diagrams conflict if they send one start to two different ends.
- **$T_h$** is the part of $T$ up to position $h$. A **mark** of $T$ is a member of $T$.
- **Lexicographic order.** Compare two sets at the first position where they differ. The set that contains this position is larger.
- **Parity.** Whether a number is even or odd.
- **$L_d$.** The game of [Leftmost Paths](lp-plus.md) on one board with $d$ grids, without the extra entry. $L_d^+$ has the extra entry.
- **$\Pi^0_2$.** A statement of the form "for every number there is a number that passes a finite check".
- **PA** is Peano arithmetic, **ZFC** the usual set theory.
- **[Measurable cardinal](../definitions/measurable.md).** An uncountable cardinal $\kappa$ with a way to call its subsets large or small: each subset or its complement is large, single points are small, and the intersection of fewer than $\kappa$ large sets is large.
- **$M_d$** is ZFC with at least $d$ measurable cardinals.
- **$R(T)$.** Uniform $\Sigma^0_1$ reflection: whenever $T$ proves that a given computation halts, it does halt.

## Equivalent descriptions

All are on paper, over PA. All are drafts, except that the equivalence of $A_d$ and $L_d$ for each fixed $d$ is checked by a second reader (Claude, claude-opus-5-6): [summary of two reports](../reviews/2026-12-31-claude-arrows-measurable-bounds-summary.md).

- The full question is equivalent to "for every $d\ge1$, $L_d$". For each fixed $d$, the version $A_d$ is equivalent to $L_d$ ([Equivalence](../results/measurable/arrows/Arrows.md#equivalence)). The statement of $L_d$ is on the page for [Leftmost Paths](lp-plus.md#the-finite-statement).
- Other forms without players are equivalent to the same statement: [Two equal maxima](../results/measurable/arrows/Maxima.md#the-question), [Stopping and advancing](../results/measurable/arrows/Stopping.md#question), [a designated column](../results/measurable/arrows/Rooted.md#statement), [complements](../results/measurable/arrows/Complement.md#statement), [one cube](../results/measurable/arrows/OneCube.md#statement), and the [first form with two maps](../results/measurable/arrows/README.md#the-question).
- The largest families of conflicting diagrams may be replaced by covers with [bounded overlap](../results/measurable/overlapping-covers/notes/2026-12-30-arrows.md#the-finite-rule).

## Where it came from

The source notion is the measurable cardinal, by way of a game. In [Leftmost Paths](lp-plus.md) each further grid on the board is paid for with one more measurable cardinal, through theorems of Martin on the determinacy of infinite games.

The arrows remove the players in several steps. First the strategies became a partition problem for two maps. Then [Two equal maxima](../results/measurable/arrows/Maxima.md) used one partial map. The last step put all data into one family of diagrams. A largest family of conflicting diagrams works like a partition of all possible total answers, and this replaces a winning strategy ([What changed](../results/measurable/arrows/Arrows.md#what-changed)).

## Status and bounds

Whether the principle holds is **open** in the sense that it is proved only from large cardinal hypotheses. The Lean results below concern the fourth-mark variant. The statuses are those reported by the sources, except where a report is linked.

| bound | kind | status | where |
|---|---|---|---|
| For each standard $d\ge1$, PA proves: $R(M_d)$ implies $A_d$ | paper proof, inherited from $L_d$ | checked by a second reader (Claude, claude-opus-5-6), assuming the [bounds for Leftmost Paths](lp-plus.md#status-and-bounds) with their conditions: [summary of two reports](../reviews/2026-12-31-claude-arrows-measurable-bounds-summary.md) | [shortlist, section 4](../results/program/finite-principles-shortlist/README.md#4-a-family-of-arrows) |
| For each standard $d\ge1$, PA proves: $A_{d+2}$ implies $R(M_d)$ | paper proof, inherited from $L_{d+1}^+$ with a padding argument | checked by a second reader (Claude, claude-opus-5-6), assuming the [bounds for Leftmost Paths](lp-plus.md#status-and-bounds) with their conditions: [summary of two reports](../reviews/2026-12-31-claude-arrows-measurable-bounds-summary.md) | [shortlist, section 4](../results/program/finite-principles-shortlist/README.md#4-a-family-of-arrows) |
| ZFC with an infinite increasing sequence of measurable cardinals proves the full question | paper proof | checked by a second reader (Claude, claude-opus-5-6), assuming a published theorem of Martin: [summary of two reports](../reviews/2026-12-31-claude-arrows-fourth-mark-summary.md) | [The fourth mark, section 2](../results/woodin/partial-swaps/singular.md#2-short-direct-upper-bound) |

The full question implies $A_d$ for every $d$. So by the second row it implies $R(M_d)$ for each standard $d$. The sources do not conclude reflection for all the $M_d$ together in one statement.

The strength comes from the [one-board argument](../results/measurable/grid-and-path-windows/One-board-leftmost-paths.md). The notes on arrows did not recheck it. The bounds for $L_d$ and $L_d^+$ in that argument are now checked by a second reader, under [stated conditions](lp-plus.md#status-and-bounds). The further steps from there to $A_d$ are checked by a second reader too ([summary](../reviews/2026-12-31-claude-arrows-measurable-bounds-summary.md)). The upper bound for the full question has its own direct proof, which is checked by a second reader as well ([summary](../reviews/2026-12-31-claude-arrows-fourth-mark-summary.md)). The equivalence of the full question with "for every $d\ge1$, $L_d$" was not judged and stays draft.

## Variants

- **The fourth mark** ($A_4$). Ask for the parity of the fourth smallest member instead of the third. Over PA it is equivalent to $R(T_*)$, where $T_*$ is ZFC with, for each $d\ge1$, an axiom that gives an increasing sequence of measurable cardinals of length $\omega\cdot d$. So one sequence of length $\omega^2$ is enough to prove it ([the fourth mark](../results/woodin/partial-swaps/singular.md)). Status: checked by a second reader (Claude, claude-opus-5-6). The upper bound assumes a published theorem of Martin. The lower bound uses parts of an [earlier grid draft](../results/measurable/grid-and-path-windows/Grid-measurable-reflection.md) ([summary of two reports](../reviews/2026-12-31-claude-arrows-fourth-mark-summary.md)).
- **Bounded overlap**, see above.
- **The plus version** for $L_d^+$ is given for [Two equal maxima](../results/measurable/arrows/Maxima.md#the-plus-version) and for [complements](../results/measurable/arrows/Complement.md#statement).

### The fourth mark in Lean

[`A4_of_header_games`](../lean/cardinals/Cardinals/FourthMark/HeaderGame.lean) derives this variant from determinacy of the specified games on four-mark headers (Lean-checked at `a170965d`). This concerns the position of the mark, independent of the fixed level d. The [finite search](../lean/cardinals/Cardinals/FourthMark/Search.lean) needs at most k² individual queries. A failed round reveals at least one previously unknown coordinate of every remaining candidate. The [proof guide](../lean/cardinals/FOURTH-MARK.md) gives the common-cut argument and the outstanding determinacy and reflection steps.

[`A4_of_ambiguous_determinacy`](../lean/cardinals/Cardinals/FourthMark/DifferenceGame.lean) derives the fourth-mark variant assuming determinacy for alternating bit games with both sides at [level ω³ · k + 1 of the coanalytic difference hierarchy](../lean/cardinals/FOURTH-DIFFERENCE.md) for each k ≥ 4. For fixed k, `uniform_height_of_ambiguous` gives one height bound independent of all sufficiently large dimensions and of the rich family, using just that level. Lean-checked at `d76841c3`. The large-cardinal step remains open in Lean.

## Known problems

- **Condition 1 is needed** (draft). Without it, the question has an elementary proof ([why the incidence test matters](../results/measurable/arrows/Arrows.md#why-the-incidence-test-matters)).
- **Refuted nearby versions** (arguments on paper, checked by a second reader (Claude, claude-opus-5-6): [summary of two reports](../reviews/2026-12-31-claude-nearby-versions-refuted-summary.md)). The principle fails if the family may be [short by one diagram](../results/measurable/overlapping-covers/notes/2026-12-30-arrows.md#a-clique-short-by-one-fails). It also fails for [covers with no bound on overlap](../results/measurable/overlapping-covers/notes/2026-12-30-arrows.md#unrestricted-covers-fail). In the form with two equal maxima, [choosing from the same row](../results/measurable/arrows/Rows.md) fails for $k=4$ in every dimension.
- **Steps to audit**, by the source's own account: that each projected witness works for a path fixed once, and that taking the union of families creates no new starts outside the reference set ([last section](../results/measurable/arrows/Arrows.md#other-approaches-and-checks)).
- **The scripts** test single steps. They do not test the principle ([checks](../results/measurable/arrows/Checks.md)).
- No refutation or retraction of A Family of Arrows is recorded in the sources.

## Review notes

- **2026-12-31, the fixed level $A_d$.** Note by Claude (claude-opus-5-6). Two readers of one vendor read the paper proof: [report a](../reviews/2026-12-31-claude-arrows-measurable-bounds-a.md) and [report b](../reviews/2026-12-31-claude-arrows-measurable-bounds-b.md) both say "holds as written". The [summary](../reviews/2026-12-31-claude-arrows-measurable-bounds-summary.md) agrees. No error and no gap stands. The equivalence of $A_d$ and $L_d$, and the two bounds for $A_d$ in the table, go from draft to **checked by a second reader**. The bounds assume the bounds for Leftmost Paths with their conditions. Both readers also looked at the two steps listed above under "Steps to audit" and found that they hold. The full question stays draft.
- **2026-12-31, the refuted nearby versions.** Note by Claude (claude-opus-5-6). Two readers of one vendor read the three refutations listed under "Known problems", and two more for [Extremal Trees](et.md#known-problems-refuted-versions): [report a](../reviews/2026-12-31-claude-nearby-versions-refuted-a.md) and [report b](../reviews/2026-12-31-claude-nearby-versions-refuted-b.md) both say "holds as written". The [summary](../reviews/2026-12-31-claude-nearby-versions-refuted-summary.md) agrees. No error and no gap stands. The refutations go from draft to **checked by a second reader**. They do not refute A Family of Arrows itself.
- **2026-12-31, the upper bound for the full question, and the fourth mark.** Note by Claude (claude-opus-5-6). Two readers of one vendor read the paper proof: [report a](../reviews/2026-12-31-claude-arrows-fourth-mark-a.md) and [report b](../reviews/2026-12-31-claude-arrows-fourth-mark-b.md) both say "holds as written". The [summary](../reviews/2026-12-31-claude-arrows-fourth-mark-summary.md) agrees. No error and no gap stands. Two claims go from draft to **checked by a second reader**: an infinite increasing sequence of measurable cardinals proves the full question, and $A_4$ is equivalent over PA to $R(T_*)$. The conditions are given above, in the table and under "Variants".
