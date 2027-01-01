> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/arrow-feedback.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: file renamed. Not peer reviewed.

# How much is it worth to see the next choice?

Research note · December 24, 2026

The original boundedness question has a negative answer. Four tokens with advance knowledge can force an online player to need asymptotically as many starting tokens as would suffice for **every** list. Restricting each vertex to two children changes the answer. The resulting uniform boundedness principle is equivalent over PA to ordinary Goodstein termination. A single bit of advance information at each fork already realizes the lower bound.

These are research deductions. The companion program tests finite instances. There is no claim of priority or machine-verified proof. None of the results here gives a Woodin-strength reversal.

## 1. The rule and the results

Start with n tokens in a line. Each except the first points to its immediate predecessor. For an insertion, choose a token Y whose arrow lands at a token P other than the first. Insert immediately before Y, pointing to the immediate predecessor of P. Old arrows keep their targets. No appending is allowed.

A request names a new root or a child of a particular earlier request. Answer by one insertion. Its token labels the new vertex. A child's label must lie strictly left of its parent's label. A vertex's parent in the request forest is independent of the arrow on its token.

C(n,t) is the least positive m for which one policy, starting with m tokens and seeing requests as they arrive, handles every list of at most t requests feasible from n tokens with the entire list known. The policy may know n and t. Define

- H(m) = (m−1)(m−2)/2, for m ≥ 1.
- M(t) = the least m with H(m) ≥ t. For t ≥ 1 this is the ceiling of (3 + √(1+8t))/2.

| Request restriction | Result |
|---|---|
| All requests, n ≥ 4 | C(n,t) / √(2t) tends to 1, uniformly in n ≥ 4 |
| All requests, n ≥ 5 | M(t)−2 ≤ C(n,t) ≤ M(t) |
| All requests, n = 3 | C(3,t) = 3 for t ≥ 1. Only roots are possible |
| All requests, n ≤ 2 | No nonempty list is feasible |
| Four tokens in hindsight, roots then a chain at the **latest** root only | With m ≥ 3 online tokens the exact maximum number of roots one can prepare for is 2·3^(m−3) − 2(m−2), when the whole feasible chain is allowed after any stop |
| At most two roots and two children per vertex | The assertion that for each n some m works for every horizon is equivalent over PA to Goodstein termination |

There are two different reasons for the high costs. In the first result the adversary can choose the worst of many old labels. In the last result the adversary makes one binary choice repeatedly along a path.

## 2. Three elementary facts

Number positions from 0. The **weight** of a token is the current position of its arrow target, with weight zero for the first token.

**Relaxation.** One can specify a target anywhere strictly to the left of the right neighbor's target and also start with arbitrary leftward arrows. Replay the chosen gaps using the original rule. Each target stays at least as far right as the relaxed one, by induction. Legality and all order comparisons survive. This replay works online. Extra starting tokens at the left cannot hurt.

**Capacity.** For a line and a token X, the maximum possible length of a chain of fresh insertions descending strictly left from X is exactly the sum of weights through X, including X. The same formula on the whole line gives the maximum with an unrestricted first insertion.

Indeed, call the current tokens old. Each fresh insertion has all earlier fresh tokens to its right. In the original gap before an old token of weight a, successive fresh tokens can therefore have only old targets with indices at most a−1, a−2, …, 0. Once the chain leaves a gap it cannot return. Conversely exhaust each available gap from right to left, inserting before the last token just made within that gap. This realizes all a insertions. Summing gives the formula. In particular the initial capacity is H(m), and following any such chain handles any request list of this length. Thus C(n,t) ≤ M(t).

**Selecting the leftmost.** After any setup of p tokens, insert a batch of fresh tokens. Designate the leftmost of the batch. The length of a descending chain **including** that token and continuing with fresh insertions is at most H(p). All other batch tokens are on its right. To see why they cannot improve the bound, in any original gap before token j the inserted tokens' arrows point strictly left of the target of j. Follow the successive right neighbors that existed at creation back to j to see this. In the designated chain all targets are setup tokens, because every other fresh token is farther right. In gap j there can be at most j−1 of them. This proof also works if the setup is a previously reached state.

## 3. Choosing any root gives the full asymptotic answer

The following attack uses just a row of roots followed by one chain. The adversary looks at the policy's answer to each root and chooses the leftmost of a specified batch. For a deterministic policy, this also identifies an ordinary fixed list witnessing its failure.

### Four tokens

Let s,k be positive. Request s preliminary roots and then k candidate roots. Every candidate can, in hindsight, support at least sk+2 **additional** chain vertices.

To verify this, call the initial tokens A,B,C,D. Insert the s preliminary roots before C. Put the designated candidate X before D. Put every earlier candidate before D as well, and each later candidate immediately before X. X points to the last preliminary token, of index s+1. The k−1 other candidates are to its left and have weight at least s. Token C contributes 1. The capacity through X is therefore at least 1 + (s+1) + s(k−1) = sk+2. The construction works irrespective of X's arrival time.

Online, designate the leftmost of the k candidates. There were m+s tokens just before the batch. If d further vertices are demanded with d ≤ sk+2 and s+k+d ≤ t, the preceding lemma requires

> H(m+s) ≥ d+1, hence C(4,t) ≥ M(d+1) − s.

For large t take s = ⌈t^(1/4)⌉, k = ⌈t/s⌉ and d = t−s−k. Thus d = t−O(t^(3/4)). Combining the bounds gives

> √(2t) − O(t^(1/4)) ≤ C(4,t) ≤ M(t).

The same lower bound works for every n ≥ 4 by monotonicity. This settles the original question including the leading constant. The error term at four tokens may be improvable.

### Five tokens

The preliminary roots can now be omitted. Use A,B,C,D,E. Among k candidate roots place the chosen X before E. Among the remaining k−1, place the first s before C and the last r before D. Here s+r = k−1. At the end C contributes 1, D contributes s+2, X points at least as far as C and contributes at least s+2, and the r tokens before D each contribute s+1. Thus X has capacity at least

> (s+1)(r+2)+3.

Balancing the factors gives ⌊(k+2)²/4⌋+3. If m tokens suffice online, take k = 2m and then ask for H(m) more vertices at the leftmost root. Five tokens can do this for any candidate. Online the selected root and chain have length H(m)+1, impossible. Thus t < 2m + H(m) = H(m+2)+1 for any successful m. This proves C(5,t) ≥ M(t)−2. More initial tokens in hindsight preserve this lower bound.

## 4. A contrast case with an exact exponential formula

Suppose the adversary can only choose the latest root, requesting k roots and then a single chain below root k. The policy must handle every stopping time through K, including the longest feasible continuation for each. This section uses K as a bound on roots, independently of the total request horizon.

With four tokens the exact maximum further chain length is

> D(k) = 1 + ⌊(k+1)²/4⌋, for k ≥ 1.

In a line A,B,C,D there are two usable original gaps, before C and D. With s tokens inserted before C, their weights are zero. Each of the k−s tokens in the final gap has weight at most s+1. Token C contributes 1. The maximum is attained by using the earlier gap first and inserting all others immediately before D. Optimize 1+(s+1)(k−s).

**Theorem.** With m = r+2 online tokens, r ≥ 1, the exact largest K is

> Kᵣ = 2·3^(r−1) − 2r.

For m = 3 through 9 this gives 0, 2, 12, 46, 152, 474, 1444. A chain may need quadratically many additional requests, so the threshold in the original time parameter should account for that.

**Proof.** Number the gaps from 1 to r, gap i lying before initial token i+1. Write bᵢ for their loads after k roots. The sum of weights excluding the last original token bounds the current root's capacity from above. In gap i, each new token has weight at most i−1 plus the total load of earlier gaps, by the right-neighbor argument in section 2. Adding contributions from old tokens gives

> Fᵣ(b) = r(r−1)/2 + (r−2)k + bᵣ + (k² − Σ bᵢ²)/2.

Equality for the last root holds when the loads are built from left to right, always inserting before the original right neighbor, and bᵣ is positive. The old token at the end of gap i contributes i plus all loads in earlier gaps. These contributions are counted for i < r.

For the lower bound use b₁ = 0 and bᵢ = 4·3^(i−2)−2 for i ≥ 2. Their partial sums are Kᵢ. At the end of batch r ≥ 2 the surplus Fᵣ − D(Kᵣ) is

> 3^(r−2) − (r²−5r+8)/2 ≥ 0.

Inside a batch the capacity is affine in the number of new roots, whereas D is discretely convex. At the left endpoint the capacity through the previous batch was already sufficient and the intervening old token adds nonnegative capacity. For the first nonempty batch use the two demands D(1)=2 and D(2)=3 directly. Thus every possible stopping time is covered.

For the upper bound induct on r. The first gap alone yields zero. In any successful history, the first i gaps together receive at most Kᵢ roots for i < r. To see this, project onto those gaps and the initial prefix ending at token i+1. Omitting all higher-gap moves changes no target or capacity in the prefix. The required demand can only decrease on renumbering the roots.

Suppose k = Kᵣ+1. Among loads with those prefix constraints, Fᵣ is maximized by the displayed batches through r−1 and all remaining load in the last gap, giving one extra token there. Indeed maximizing F is minimizing the sum of squares of the vector (b₁,…,bᵣ₋₁,bᵣ−1). The proposed vector is nondecreasing and has every prefix sum at least that of any competitor, with the same total. For completeness, subtract the proposed vector from a competitor. Its difference has nonpositive partial sums and zero total, so its dot product with the nondecreasing proposed vector is nonnegative by summation by parts. Expanding the squares proves the claim. At these maximizing loads the surplus is

> Fᵣ − D(Kᵣ+1) = −(r²−5r+8)/2 < 0.

This contradicts success and proves the formula. The restricted game therefore has a logarithmic starting cost, in marked contrast to the square-root cost when any earlier root can be selected.

## 5. One bit per fork

Here is a version with no large batch of roots and no numerical growth condition in its rules.

> Insert two tokens per round. One is designated to continue. Both tokens of the next round must be inserted strictly to the left of that designated token. The designation is either “first insertion” or “second insertion.”
>
> In the announced game Red designates before the two insertions. In the delayed game Red designates after seeing both.

Blue chooses the insertion positions, trying to last. The first pair is unrestricted. Write A(n,d) for the finite assertion that Blue can guarantee d announced rounds with n initial tokens. Write L(n,d) for the delayed version.

**Delayed.** L(n,d) holds exactly when d ≤ H(n). Red can select the leftmost new token at each round. All preceding pairs will then be strictly to the right of the next pair. Within each original gap the selected targets are original tokens and must move strictly left on successive visits. In particular if a second insertion is to the left of the first, its arrow target must respect the bound from the first or from an earlier right neighbor. The two insertions cannot break the gap bound from section 2. Thus there are at most H(n) rounds. Conversely use the ordinary descending chain of length H(n), duplicating each insertion immediately before the same right neighbor. If the first copy is selected, continue before that copy. If the second is selected, continuing before the first copy still works. In relaxed play the two copies can have identical targets. Replay canonically.

**Announced.** Consider the uniform assertion

> For every n there is a d with A(n,d) false.

I get an equivalence over PA with ordinary Goodstein termination. In particular the announced strategy only needs to hear which of the next two insertions counts. It need not know any future announcements.

### 5.1 Upper bound for the whole finite-branching family

The following stronger theorem is useful. Allow at most two roots. Give each new vertex a quota of children no larger than the total number of tokens present when that vertex is born. The quota can depend on play. Then ordinary Goodstein termination gives a uniform bound on the length of all feasible lists for each n. This includes both fork games, binary forests in arbitrary arrival order, and many restrictions on the players' information.

Use finite ordinal terms below ε₀. Concretely a term is a finite nonincreasing list of terms, ordered lexicographically with a proper prefix smaller. The empty list is zero. The list entries are exponents of successive powers of ω in a sum. Height counts nesting, and the maximum coefficient is the maximum run length of identical entries at any level.

Give the first token rank zero. Rank the other original tokens from left to right. At creation of any token X with immediate predecessor P and arrow target Q set

> rank(X) = rank(P) + ω raised to rank(Q).

On lists, drop the trailing entries smaller than rank(Q), then append rank(Q). Old ranks remain fixed. This strictly increases the rank from P while keeping it strictly below the right neighbor's rank, since the latter ends with an exponent strictly larger than rank(Q). Comparing the lists proves this even when addition drops terms. Heights and coefficients never exceed the current population. The line is strictly ranked.

For each remaining root place one copy of the last initial token's rank in a list of pending opportunities. For each remaining child slot place one copy of its parent's rank there. Sort in decreasing order, with ties allowed. This list is itself an ordinal term. Each request consumes one entry and replaces it with finitely many strictly smaller entries. Thus the term strictly decreases. Distinct tokens have distinct ranks, so the large multiplicities can only come from the quota of a single token, or from the two initial root slots. After i requests every coefficient is at most n+i+2.

For an explicit arithmetic comparison let T₀ = 1 and Tⱼ₊₁ be ω raised to Tⱼ. Prepend T₂ₙ₊₈ through Tₙ₊₅ in descending index order to the sequence of pending terms. These towers dominate the initial term by height, and have coefficients 1. At index j starting at zero all coefficients are now below j+2. Interpreting ω as the base gives exactly hereditary positional notation for terms with coefficients below the base. Each ordinary Goodstein step takes the largest strictly smaller term allowed at the next base, since it raises the base then subtracts one. By induction the Goodstein run from the base-2 value of the first tower bounds the number of positive terms in our descent. An empty final list needs no continuation. This proof uses finite comparisons in PA.

### 5.2 Lower bound with no future announcements

Here are the construction details so the timing issue can be checked independently. Start with the hereditary base-2 term for an arbitrary positive input m, of height h. At stage i put b = i+3. Given the nonzero current term a, leave all but its final summand alone.

- If its final exponent is zero, delete that summand.
- If the exponent is a successor γ+1, replace the summand by b copies of the power with exponent γ.
- If the exponent is a nonzero limit, apply this same step inside the final exponent.

Call the result S(a,b). It is smaller than a and at least every term below a with all coefficients less than b. When a is a limit this inequality is strict. For a successor the assertion follows by deleting one final unit. For a limit, a competitor below the retained prefix already loses. Otherwise compare the tail following that prefix. In the successor-exponent case the competitor has at most b−1 copies of the power with exponent γ, or starts lower. In the limit-exponent case its leading tail exponent is strictly below the new exponent by the strict part of the induction at smaller height. Consequently a₀, a₁, … defined by aᵢ₊₁ = S(aᵢ,i+3) lasts at least as long as the ordinary Goodstein run, by finite induction. Height never increases.

Use relaxed arrows. Begin with four tokens d₀,d₁,d₂,Z with neighbor arrows. Z represents zero. To the right maintain a sorted region of terms closed under prefixes and entries. A positive term points to its final exponent. Set up a₀ and its closure. To install a missing term x, first install its prefix dropping one entry and its final exponent. Insert x just before its next larger represented term y. During play the initial term is always an available upper bound. The immediate shorter prefix of y is already present and strictly below x. So x extends this prefix, and the next entry of x is smaller than the last entry of y. Its final entry is at most that next entry. This proves the target condition. The cost of installing S(a,b) is at most b+h new tokens. A successor needs none. The repeated-power case uses at most b new prefixes since γ is already a prefix of γ+1. Each recursive return adds at most one new term.

Initially put an anchor pointing to a₀ just after the term region, followed by h+6 spare tokens pointing to d₂. At stage i the current anchor points to aᵢ and has s = h+i+6 spares just to its right. They are all left of the last designated token if one exists.

Process spares from right to left. Each supplies two rounds. In the first round the designated insertion goes immediately before that spare pointing to d₁. In the second it goes immediately before the designated token just made, pointing to d₀. The other insertion in each round performs the next item of work listed below.

1. Install aᵢ₊₁ in the term region.
2. Immediately before the current anchor insert the next anchor pointing to aᵢ₊₁.
3. Again immediately before the current anchor insert s+1 spares pointing to d₂. They land between the next anchor and the current one.
4. Use surplus moves immediately before d₂ pointing to d₀.

This costs at most i+3+h+1+(s+1) = 2s−1 moves before padding. The next block is ready by the end of the stage.

**Why either timing works.** Every work insertion is strictly to the left of the current anchor, while the designated insertion is strictly to its right. Both are left of the previous designation. Their right neighbors and specified arrow targets already exist before that round. Neither insertion changes the right neighbor used for the other or the order of its target compared with the right neighbor's target. Thus the two relaxed insertions commute, including when the work is padding. Do the designated insertion first or second according to that round's announcement. Replay with the prescribed arrows by the online relaxation lemma.

The number n of setup tokens is primitive recursive in m. This gives, for every finite d, an announced strategy for d rounds whenever the original Goodstein run lasts at least d steps. Together with section 5.1 this proves the claimed equivalence by finite reasoning.

### 5.3 The cost of withholding the bit

The following uniform statements therefore have the same strength over PA as ordinary Goodstein termination.

1. For each n there exists an m such that for all d, A(n,d) implies L(m,d).
2. For each n there exists an m such that for every finite horizon t, an online policy from m tokens handles every forest of at most t requests feasible with n tokens in hindsight, restricted to at most two roots and at most two children per vertex.

For the first, substitute the exact delayed bound H(m). For the second, the upper bound follows from section 5.1 and the universal chain strategy. This even gives a single policy independent of t. In the reverse direction one only needs the policy for t = 2d. For the reverse, give the supposed policy pairs of siblings and continue from the leftmost. Each resulting list of d pairs is feasible with n tokens whenever A(n,d) holds. In hindsight one knows which sibling continues and can play the announced strategy. The policy would have to achieve d delayed rounds, so d ≤ H(m). In fact the same lower bound works for the wider quota rule of section 5.1, since it contains all binary examples for n ≥ 2.

Thus the question of whether **some finite starting allowance can replace the missing bit uniformly in the duration** has a sharp arithmetic calibration. It is possible to prove it by proving a length bound for all plays. Any stronger reversal would have to escape that upper bound.

## 6. What this tells us about the Woodin direction

The unrestricted game fails for a simple reason. Many potential continuation points are available at once, and one must be leftmost. The binary version cures that defect and retains an extreme cost for losing a single bit. But the ordinal ranking of pending opportunities already controls the whole process, regardless of who sees which move. It would be misleading to infer a determinacy lower bound from the magnitude of this separation.

I would retain the fork game as a small example for the program. For a stronger candidate I would require that the underlying rules permit infinite runs, and measure a property of compatible strategies that can remain difficult even after long runs are easy to produce. In particular, a fresh quota tied to the population at birth will not suffice by itself.

## Checks and context

The companion Python script checks the capacity formula on small states, the delayed formula through eight tokens, the offline root constructions for all candidate positions through 26 roots and several preparation sizes, the latest-root formula by direct search through five tokens and batch optimization through nine, and long prefixes of the announced construction under four timing patterns. It replays the prescribed gaps without the auxiliary ordinal annotations. These checks are independent of the asymptotic reasoning and do not replace a formal verification.

- [Rathjen, Goodstein revisited](https://arxiv.org/abs/1405.4484) gives the ordinary Goodstein background and unprovability in PA. [Fernández-Duque and Weiermann, A walk with Goodstein](https://www.cambridge.org/core/journals/bulletin-of-symbolic-logic/article/walk-with-goodstein/FA21BEB7DF1B04340FBD0E962A7327B4) discusses fundamental sequences and the comparison underlying fast lower bounds.
- [Beklemishev, Gödel incompleteness theorems and the limits of their applicability I, p. 892](https://www.mathnet.ru/links/1e9d12dec02ef94acdc8b1575b52b6d1/rm9378_eng.pdf#page=36) describes the standard calibration by 1-consistency, or uniform Σ₁ reflection, for PA.
- The preceding project note on arrow insertion derives the rule from decreasing-subsequence games and describes the larger analytic determinacy question. The comparisons in this note concern the specific finite insertion rule, not an established result of those external sources.
