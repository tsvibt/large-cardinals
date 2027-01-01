> **Provenance.** Imported 2026-12-31. Source: branch cardinals/virtual-woodin-partial-swaps, commit ac280d448445, path jobs/2026-12-31-virtual-woodin-partial-swaps/families.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Intervals of partial maps

31 December 2026 · Paper draft · A $\Pi^0_1$ version of [Partial Swaps](virtual.md)

An ordinary interval of rows can replace the support of a second matching. Each row is a partial increasing function. No matching names, permutations, separate initial condition on a family, or closure of the sample under all the maps are needed. Even the parameters at the same stage can be fixed.

## The finite statement

For $m\ge1$, $n\ge3$, $d\ge2$ and any set $F$ of triples of distinct positions from $[2d]$, seek a finite chain $A$ split into $m$ successive nonempty intervals. Give each $b\in A$ a partial strictly increasing function $f_b$ on $A$ with
$$
                    x<f_b(x)<b
$$
where defined. Take nested $X_0\subseteq\cdots\subseteq X_n=A$ with all interval minima in $X_0$. In each interval $I$ the records $b_i=\max(X_i\cap I)$ must strictly increase.

**Greedy words.** Concatenate two different words from $A^d$, lexicographically larger first. Join them if at every triple in $F$ the three letters $b,x,y$ either have a repetition or satisfy $f_b(x)=y$. Find an independent set $K$ such that every excluded word over $X_l$, $l<n$, has an earlier neighbor in $K$ over $X_{l+1}$.

**Moving a block.** For each $I$ and $i<j<n$ put $B=[b_i,b_j]$. There must be a nonempty interval $J\subseteq I$ above $B$, with both endpoints in $X_{j+1}$.

* Every row in $J$ maps part of $B$ above $B$. Acting as the identity outside $B$, it preserves and reflects $K$ wherever defined on words over $A_{\le b_j}\cup X_i$.
* For $j<l<n$, $b\in J\cap X_l$ and $x\in B\cap X_l$, some $c\in J\cap X_{l+1}$ satisfies
  $$
            f_c\supseteq f_b,\qquad f_c(x)\in X_{l+1}.
  $$

Here “maps part” means the entire domain is contained in $B$ and can be empty. The last membership requires that the value exist. Both endpoints of $J$ can be the same letter. There is no common-extension demand on two rows. The order inequalities imply that destinations are in $I$.

Write $Q_m$ for this statement at fixed $m$ and $Q$ for its universal closure.

### Eleven letters

Take $m=1,n=3,d=2$, $F=\{(1,2,3),(1,2,4)\}$ and $A=\{0,\ldots,10\}$. Use
$$
 X_0=\{0,1\},\qquad X_1=\{0,1,2\},\qquad X_2=\{0,1,2,6,9\},\qquad X_3=A .
$$
The only nonempty rows are

| $b$ | $f_b(1)$ | $f_b(2)$ |
|---|---|---|
| 6 | 3 | undefined |
| 7 | 3 | 4 |
| 8 | 4 | 5 |
| 9 | 4 | undefined |

Use $J_{01}=[6,9]$, $J_{02}=J_{12}=\{10\}$. The last two blocks have no later requests. For $[1,2]$, rows 6 and 9 make incompatible choices at 1. Rows 7 and 8 respectively extend them to 2.

Keep $(0,0)$ and every $(x,y)$ with $0<x<y$. In a positive increasing word $f_x(y)$ is undefined, so an earlier neighbor must have both letters in $\{x,y\}$ and cannot be kept. Every positive decreasing word sees its reversal. Every other rejected word sees $(0,0)$. The nonempty rows preserve strict order on their domains and keep zero fixed under the specified action. This gives 46 kept words. The companion check is in [families_check.py](families_check.py).

## The bound and the quantifiers

Put $H=mn^2$. One can take
$$
 q_0=2m,\qquad q_{l+1}=q_l+m+2H+dq_l^d+2Hq_l^2.
$$
Indeed thin to $Y_l\subseteq X_l$ retaining all minima and first records initially. Retain $Y_l$, all next records, the two endpoints of every interval with $j=l$, one earlier kept neighbor for each rejected word on $Y_l$, and for every earlier interval and applicable pair $(b,x)$ one extending label $c$ **and its value** $f_c(x)$. The displayed estimate counts these letters. At the end restrict each graph to pairs with both entries retained and restrict $K$. A triple on retained letters inspects only a relation on those same letters, so no greedy edge changes on retained words. Row intervals become their traces on the retained chain. They keep their endpoints, do not acquire any labels, and inclusion between two rows survives restriction. Each required value was explicitly retained. The preservation test is inherited because every retained input where the restricted action is defined has the same output as before. Extra pairs whose targets were deleted simply cease to be tested. This proves the bound.

Thus the statement can begin **“For every instance, among chains with at most $q_n$ letters …”**. A primitive recursive test enumerates the chains of those sizes and all choices. Its universal closure is $\Pi^0_1$ over PA, as usual using primitive recursive notation or the absence of a finite failed computation. No existential arithmetic witness beyond this bounded search is needed. Keeping the size implicit gives an equivalent $\Pi^0_2$ presentation with a shorter matrix.

## Upper proof

Use the same $m$ virtually Woodin cardinals as in [the original proof](virtual.md#3-upper-proof). In each interval $I$ with right boundary $\delta$ independently reserve a private consecutive interval of labels for every nonempty **bounded** collection of finite partial strictly increasing maps from $I$ into $I$ moving inputs upwards. Here bounded means one common bound below $\delta$ on inputs and outputs. Require a first and last label and place the labels strictly above that bound. A listing of limit length can be made to have a last entry by appending another copy of any listed member. For each bound there are fewer than $\delta$ possible collections by strong limit. Enumerate all the collections in $\delta$ steps, at each step allocating a new interval of length below $\delta$ above the prescribed bound and all previously used labels. Regularity supplies the space. Empty rows at unused labels complete the array. This construction precedes the greedy computation.

After computing the global greedy set, choose the stages by the original argument, with three changes.

1. Choose each stage's new records **from the highest interval downwards** after all other obligations for the stage have been met. When picking $b_i$ in $I$, all letters of $X_i$ in higher intervals are already known. Include every section of $K$ formed with these finitely many frozen parameters in the predicate for choosing the critical point. Letters of $X_i$ in $I$ other than $b_i$ will be below $b_i$ and are fixed automatically.
2. At $b_j$ take the collection of all finite parts of a single virtual jump on $[b_i,b_j]$ individually forced by stronger conditions below one condition bounding its range. Each finite part must be forced all at once. This gives one of the preloaded intervals. Its labels are above $b_j$ since the collection includes a map defined at $b_j$. No label in that interval was already present in $X_j$ since $b_j$ was its record in $I$. Every row preserves the requested greedy bits and admits extension at any requested input. Add the two endpoints in $X_{j+1}$, including when $j=n-1$.
3. At each extension add the chosen label and its value, in place of closing under swaps. Include ordinary earlier greedy witnesses. The sample is finite at every stage. Restrict at the end exactly as in the thinning proof.

## Lower proof and scope

The modifications below reduce the reverse proof to [§§4–6 of Partial Swaps](virtual.md#4-from-the-finite-problem-to-a-linear-order-with-partial-symmetries).

* Write $D(b,x,y)$ for the edge test on three letters. The graph of the partial application operation is the restriction of $D$ to three distinct inputs. The conjunction $D(b,x,y)\land D(x,b,y)$ still tests for repetition since a genuine application requires its first letter to exceed both other letters. Thus the entire finite compilation goes through, with the new ternary test. In particular the use of order intervals in the family definition is available in the interpreted language.
* In the union $L$ of the standard stages of the ultraproduct, the ternary relation is restricted to $L$. No closure outside the selected intervals is needed for that restriction or for the graph tests on words. Inside a chosen interval, whenever $b,x$ are present, choose a common sufficiently late stage and request $x$. If the old value exists it is the new value by extension, hence is present at the next stage. If it does not, the response supplies it on the larger row. All previously visible graph pairs persist. The endpoints of $J$ occur together at a standard stage. Their interval in $L$ is nonempty and has the required extension property at every member.
* For fixed parameters and a finite list of tests, take $i$ late enough for all parameters to be in $X_i$ and all control tags to be below the critical point $b_i$. Given a desired endpoint $t$, go through some $b_j\ge t$. Restrict the rows to $[b_i,t]$, adjoining the identity below $b_i$. An old parameter in a higher interval is fixed by the same-stage clause. Every other old parameter is below $b_i$ after taking $i$ sufficiently large. Thus the first-order family assertion from the original proof holds with $u\le b\le v$ in place of $b\in D_a$, where $u,v$ are the two endpoints.
* After the bounded-coding compactness step, all labels in the interval are bounded by $v$. Use expanded Replacement over the corresponding ordinal interval to form the family of graphs inside the active universe. The original internal forcing proof now applies verbatim to the extension order. It is important here that an order interval with retained endpoints is definable. An arbitrary externally selected subset of rows would not by itself supply this step.

Consequently the same draft arguments give, writing $T_m$ for ZFC plus $m$ virtually Woodin cardinals,
$$
 T_m\vdash Q_m,\qquad
 \mathrm{ZFC}\vdash Q_m\to\operatorname{Con}(T_{m-1}),\qquad
 \mathrm{ZFC}\vdash Q\leftrightarrow \operatorname{Con}\left(\bigcup_{m<\omega}T_m\right).
$$
The last equivalence uses the same uniform specialization and finite failed-search argument. This is a comparison of diagonals via the proposed calibrations over ZFC. It does not give a transformation of every finite witness, an equivalence at a single $m$, or a PA proof of those calibrations. Counting destinations among rows in $J$ gives the same cap comparison as in [destinations.md](destinations.md), since the upper allocation also works for finite parts of an actual increasing embedding and the lower proof again uses an internally available set of partial maps.

**Audit status.** These are paper arguments conditional on the underlying compilation and set interpretation. No Lean verification. The interval changes here address one part of the simplicity cost. They do not resolve the broader question of how much logic the greedy word operation itself can implement.
