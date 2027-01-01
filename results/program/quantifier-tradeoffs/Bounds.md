> **Provenance.** Imported 2026-12-31. Source: branch cardinals/quantifiers-and-simple-matrices, commit 027c76eb8746, path jobs/2026-12-30-quantifier-tradeoffs/Bounds.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# Replace exact exceptions with a uniform bound

The clearest arithmetic use of extra alternations in this search is
$$
 \forall\ \text{local parameters}\quad\exists p\quad\forall m\quad
 \exists\ \text{finite board with }m\text{ marks per side}.
$$
The board can grow indefinitely, but the number of exceptions stays bounded. This has a $\Pi^0_4$ presentation with finite tests. The following two equivalences are paper arguments over PA. They do not assert strictness in the arithmetic hierarchy.

## Exact and Cover

Keep the [original return-map problem, §1](../../supercompact/exact-and-cover/Return-maps.md#1-the-finite-question) with its ordinary score $s$, one input test and parameters $r,t$. Keep its copy and return rules exactly. Replace the entire regularity clause by
$$
 \left|\{s(u):u\in H^r,\ s(u)<\min(\{a\}\cup\operatorname{range}(u))\}\right|\le p .
$$
Here $p$ is chosen after $r,t$ and the test, before the number $m$ of marks on either side of $a$.

**Proof.** The original implies this with $p$ the number of possible order types of the $r$ positions and $a$. Conversely, record each low score by its index in this one palette, and every other case by a blank. For each fixed order type color tuples of the distinct marks used below and above $a$ by that record. Thin the two sides simultaneously by finite product Ramsey for these finitely many arities and colors. This just uses ordinary finite Ramsey, first on one side for the vector indexed by all choices on an already sufficiently large finite other side, then on the other side. Include arity zero.

Retain $a$ and the desired number of marks on each side. Each type now has one record, including when it is blank. Keep the entire scored board. If the new last mark is $b'$, restrict the old copy through $b'$ and trim the return through $x(b')$. Its required cuts were already present. In Exact this gives exactly the inverse of the restricted copy by monotonicity. In Cover the range condition and coverage persist. The old-letter and mixed-word requirements only weaken. This proves equivalence separately for both versions. Unlike a numerical bound on the *positions* of values, bounding their number is automatic from the original.

## Team Prices, both Private and Shared

Use [the original problem](../../supercompact/exact-and-cover/team-prices.md). Fix $n\ge2$ and let $q=2n+1$. Ask for a bound $p$ such that for every $m\ge n$ the board has $m$ low marks, $a$, and $m$ high marks. Cap the complex at $q$ **nonzero** vertices per face, and require every subset of the marks of size at most $q$ to be a face. As before the board precedes the universal quantifier over offer rules and the labels may depend on the rule.

Keep the players, offer rule, tokens, team feasibility and pair condition. Replace the last bullet about marked faces by the following two uniform bounds.

* Among marked faces containing $a$ the prices strictly below the minimum of the face take at most $p$ values altogether.
* At a marked face on or above $a$, for a cheaper marked threshold on or above $a$, each recorded team touches at most $p$ marks. Count a low mark when some team index is at least that mark. Count a high mark when it occurs as a first coordinate in the team.

There is no exception for the face or threshold in the second count. The middle mark is neither high nor low. These are per-rule bounds, with a common $p$.

**Forward.** Take the original board at $m$ and truncate by nonzero size. This preserves the cone at 0. Extend any rule on the truncation by rejecting records involving deleted faces and rejecting queries on deleted faces. Size and presence of 0 are visible. On retained faces the offers are unchanged using the original labels restricted to those faces. The required players can only decrease, and one may keep the previously listed players. The price bound is at most $\sum_{d=1}^{q+1}d$. No low mark is touched, and only high marks in the face or threshold can be touched, at most $q+2$.

**Reverse.** Because every face has at most $q+1$ vertices, only a bounded finite number of patterns and hence offer rules occur, independent of $m$. Choose one solution for each rule. For each rule index its price palette, reserving a blank for nonregressive prices. Within each team the touched low marks form an initial segment of length at most $p$. Drop the first $p$ low marks, also dropping 0 from the marks if needed.

Color tuples of low and high marks by the vectors of records for faces containing $a$ of size at most $q$, separately for each number of low and high arguments. On the high side also color every pattern of a marked high face (possibly containing $a$), a threshold on or above $a$, and one additional high mark outside both. Record whether the threshold is cheaper and the extra mark is touched, for every rule. Allow all roles, including coincident face and threshold positions. Omit patterns for faces too large to be needed on the final marks. Here the extra mark need not be part of any face.

Apply finite product Ramsey to obtain homogeneous low and high blocks, with enough slack to vary an extra high mark in any of its possible slots over $p+1$ choices while the face and threshold stay fixed. For example a high block of $(q+3)(p+2)$ suffices. A positive homogeneous touch record would give more than $p$ touched marks for that single team. Thus no such record is positive.

Keep $n$ low and $n$ high marks and $a$, a face of size $q$. On a $d$-face containing $a$ the regressive price or blank now depends only on the number of low marks, at most $d$ possibilities. Every relevant team has indices below the first retained mark, and may use a retained high mark only in its face or threshold. The remaining labels are unchanged. Any original rule on this board restricts to one of our finite tables. This recovers the original assertion.

**Why the cap matters.** If faces of arbitrary size are allowed, the input tables may distinguish unboundedly many patterns, so a Ramsey bound chosen before $m$ would lack justification.

## A shorter relative of common-source copies

Here the price is a loss of known structure. There is no claimed reversal to the copy or Team Prices principles.

For each $r,t$ and each test of order with ties, is there $p$ such that arbitrarily large finite $H\subseteq\mathbb N$ admit a finite $D\subseteq\mathbb N^r$ containing $H^r$ and closed under coordinate reselection, with
$$
 u\in H^r,\quad s(u)<\min u\quad\Longrightarrow\quad s(u)<p\ ?
$$
At $u$, each list $v_1,\ldots,v_t$ of words in $D$ of strictly lower maximum bids the **first coordinate** of $v_1$ if the test accepts the order pattern of the displayed entries and the lower scores. Take the least bid, defaulting to $\max u$. This is the plain part of [Every subset is a copy](../../supercompact/exact-and-cover/common-source.md). It uses no maps, marks in the middle, teams, or order types in the conclusion. Here $p$ bounds actual positions.

**Lower comparison.** This implies the plain regressive regularity problem by simultaneous finite Ramsey with $p$ colors and a blank. The test and board are unchanged. Conversely the proof above for counting values does not automatically bound their numerical positions.

**Upper sketch.** Assume the partition property that on an uncountable regular $\kappa$ every regressive finite-set code on increasing $r$-tuples is constant on a stationary homogeneous set (it suffices to work on a club closed under the coding). This is the regressive consequence used in the [project's finite-subtlety argument](../../supercompact/exact-and-cover/Strength.md). Compute the scores on all of $\kappa^r$ and fix one attaining list for every drop. Close each initial word under reselections and these choices. At one height first group all reselections of the same finite support, then descend to smaller heights. Finite branching and well-foundedness give finite closures.

For every support of size $d\le r$ collect all letters below its minimum occurring in the closures of the finitely many words with that support. On an increasing $r$-tuple code these finite sets for its initial segments of lengths 1 through $r$ into an ordinal below its minimum. Thin to a stationary homogeneous set, extending shorter tuples by tails. Let $A$ be the finite union of the fixed sets. Pick as many marks as desired above $A$ and close their words as above. Every regressive score on a marked word lies in $A$ and every retained letter below the first mark belongs to $A$. Restrict to the finite closed domain. The winning bids remain, and no new cheaper bid appears, by induction on height. Renumber just the used letters from 0. Now $p=|A|$ suffices, independently of mark count. This upper argument uses a partition hypothesis directly. It does not infer a $\Pi^0_4$ consequence from a $\Sigma^0_1$ reflection statement.
