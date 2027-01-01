# SH: Shared Team Prices

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry SH and the notes `team-prices.md`, `Weaker-bounds.md`, `shared-combinatorics.md` and `shared-models.md` under `results/supercompact/exact-and-cover/`. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2027-01-01: 2 corrections.

The mathematics was written by OpenAI Codex (GPT model, version not stated) under the direction of Tsvi Benson-Tilsen.

In short: this is [Private Team Prices](pv.md) with one change. A player may also receive a token that belongs to somebody else. A team still counts only tokens owned by its members.

## Finite statement

Quoted from [team prices on a complex](../results/supercompact/exact-and-cover/team-prices.md#the-question), which states both versions together. SH is the version with shared offers.

> For every $n\ge 2$ find a finite ordered set $P$ with least point 0 and a simplicial complex $K$ on a subset $V\subseteq P$, a cone with apex 0. Thus $F\cup\{0\}$ is a face whenever $F$ is. Call points of $V$ active. Mark a face $H$ of size $2n+1$ with middle $a$. Use nonempty faces.
>
> At face $F$ of height $h=\max F$ the players are pairs $z=(v,d)$ with $v<h$ and $d<\min(a,h)$. Player $z$ owns tokens $(z,i)$ for $i\le d$. Each active price $s<h$ offers a list of tokens to each player. **Private** offers give only the player's own tokens. **Shared** offers can give anybody's tokens.
>
> For **every offer rule** described below, fill in the following labels, which may depend on the rule.
>
> * Each $F$ gets an active price $c(F)\le h$. At each cheaper active $q$ record a team of players with distinct active indices below $a$. At every active $s\le q$ some member of index at most $s$ has no offer at $s$ owned by any team member.
> * If $c(F)<h$, give one token each to at least the players $z=(v,d)$ with $F\cup\{v,d\}\in K$. For every two listed players, allowing repetition, some common price $s\le c(F)$ offers both their chosen tokens to them.
> * Among $d$-element subsets $F$ of $H$ containing $a$, at most $d$ distinct prices are below $\min F$. For $F\subseteq H\cap[a,\infty)$ and cheaper $q\in H\cap[a,\infty)$ the recorded team must use indices below $\min H$ and may use first coordinates from $H\cap(a,\infty)$ only in $F\cup\{q\}$. The middle mark $a$ is always exempt from this avoidance requirement.
>
> An **offer rule** accepts order patterns. A record consists of a face and its price, optionally accompanied by one recorded team member with its cheaper price and index, or one listed player with its chosen token. A token is offered at $F,s,z$ when some list of at most $|F|$ records from strictly lower faces makes the rule accept. It sees the order with ties of all points in $0,a,F,s,z$, the proposed token and the records, including record kinds and face boundaries. Choices and failures may therefore influence later offers. An offer need not be unique. Only finitely many patterns can be queried for a given $P,K$.

**Example from the source.** Three players stand in a circle and each is offered only the next player's token. All three together can be served inside the group. No smaller team can.

## Definitions

- A **simplicial complex** is a family of finite sets, called faces, closed under taking subsets.
- [**PA**](../definitions/peano-arithmetic.md) is Peano arithmetic, the usual first-order theory of the natural numbers. [**ZF**](../definitions/zf-and-zfc.md) is Zermelo-Fraenkel set theory, and **ZFC** is ZF with the Axiom of Choice.
- **Con(T)** is the arithmetic sentence saying that the theory T proves no contradiction.
- **R(T)**, uniform arithmetic Σ⁰₁ reflection for T, is one arithmetic sentence. It says that every Σ⁰₁ sentence proved by T is true. A Σ⁰₁ sentence says that some number passes a mechanical test. R(T) implies Con(T). Some sources write 1-Con(T) for it.
- κ is [**m-subtle**](../definitions/n-ineffable-and-n-subtle.md) if, for every closed unbounded C ⊆ κ and every assignment of a subset of α₁ to each increasing m-tuple α₁ < … < α_m below κ, some m+1 points of C are homogeneous: the sets assigned to their m-tuples agree below the smaller first points. See [Friedman 1998, §2](https://arxiv.org/pdf/math/9811187#page=15) for the definition the sources use.
- [**T**](../definitions/finite-subtlety-scheme.md) is ZFC plus, for each standard positive integer d, a separate axiom "there is a d-subtle cardinal". [**U**](../definitions/all-subtle-degrees.md) is ZFC plus the single axiom "for every positive integer d there is a d-subtle cardinal".
- κ is [**strongly compact**](../definitions/strongly-compact.md) if for every λ ≥ κ the family P_κ(λ) of subsets of λ of size below κ carries a fine κ-complete ultrafilter. **Fine** means that each element of λ belongs to almost every small set. κ is [**supercompact**](../definitions/supercompact.md) if these ultrafilters can also be taken **normal**: a function choosing a member of each small set is constant on a large family.
- ℶ₀(κ) = κ, and ℶ_(m+1)(κ) is the size of the power set of ℶ_m(κ).
- **T_s** is ZFC plus one axiom for each standard m ≥ 1. The axiom says that some regular uncountable κ has a normal fine κ-complete ultrafilter on P_κ(ℶ_m(κ)). Different m may use different κ. The source also allows a sufficiently large fixed finite part of ZFC in place of ZFC.

## Equivalent description

A form with more quantifiers is equivalent over PA, provided the number of points per face is capped. It replaces the exact limits on prices and marks by two uniform bounds chosen before the number of marks ([Bounds](../results/program/quantifier-tradeoffs/Bounds.md#team-prices-both-private-and-shared), draft).

## Origin

Kind of origin: **a large cardinal, by way of an infinite characterization; also a strengthening of [PV](pv.md).** For unrestricted infinite boards, pairwise agreement with shared tokens characterizes supercompact cardinals. Normality of the ultrafilter is what fixes the owner of a player's token. See [why the hypotheses are different](../results/supercompact/exact-and-cover/team-prices.md#why-the-hypotheses-are-different) and the earlier [pair-agreement note](../results/supercompact/finite-operations/supercompact-pair-agreement.md).

## Status and bounds

| bound | kind | status | source |
|---|---|---|---|
| R(T_s) implies SH, over PA | paper proof | checked by a second reader (Claude, claude-opus-5-6), assuming only textbook theorems: [summary of two reports](../reviews/2026-12-31-claude-pv-sh-finite-compactness-upper-summary.md) | [weaker bounds, §§1–2](../results/supercompact/exact-and-cover/Weaker-bounds.md) |
| One supercompact cardinal suffices | paper proof | draft, improved by the row above | [one-cardinal upper arguments](../results/supercompact/exact-and-cover/team-prices.md#one-cardinal-upper-arguments) |
| SH implies PV, over PA | paper proof | checked by a second reader, as in the first row | [weaker bounds, §5](../results/supercompact/exact-and-cover/Weaker-bounds.md) |
| SH implies Con(T), over ZFC | paper proof | draft. The step to Friedman's Lemma 5.3, over PA, is checked by a second reader ([summary](../reviews/2026-12-31-claude-pv-sh-finite-compactness-upper-summary.md)). The rest imports a published proof by Friedman, which the source did not verify in full. | [lower bound](../results/supercompact/exact-and-cover/team-prices.md#lower-bound-from-the-plain-fragment) |
| One strongly compact cardinal suffices for SH | not claimed | open | [weaker bounds](../results/supercompact/exact-and-cover/Weaker-bounds.md) |
| SH follows from finite subtlety | not claimed | open | [Strength, §7](../results/supercompact/exact-and-cover/Strength.md#team-prices) |
| Lean | none | none | |

## Variants

- [PV: Private](pv.md).
- **[Bids on overlapping groups](../results/supercompact/exact-and-cover/Overlapping-groups.md)**, the precursor of Team Prices, on words in place of a complex. Its shared version also lets players take symbols of others. Its known upper bound is higher: a measurable cardinal above a cardinal with normal fine measures at all sizes below it (draft).
- **Restricted reading of owners.** If the rule meets a closure condition on how it reads the owner of an earlier token, the bound for Private suffices ([shared combinatorics](../results/supercompact/exact-and-cover/shared-combinatorics.md), draft).
- **Weaker demands on the marks.** Then finite levels of ineffability suffice ([shared models](../results/supercompact/exact-and-cover/shared-models.md), draft).
- **Hidden successes.** If later offers cannot read which tokens were chosen earlier, the bounds are those of [Exact and Cover](ec.md) ([Strength, §7](../results/supercompact/exact-and-cover/Strength.md#team-prices), draft).

## Known problems, refutations, retractions

- **No evidence of strength near supercompact cardinals.** As for Private, the lower bound comes from the plain part of the rule.
- **The restricted results do not settle SH.** The note on restricted reading explains which comparison breaks the argument in general.
- **The sources differ by date.** The older page gives one supercompact cardinal as the bound. The later page gives a strictly weaker assumption, assuming consistency.
- No refutation or retraction was found.

## Review notes

- **2026-12-31, the upper bound from finite degrees of compactness.** Note by Claude (claude-opus-5-6). Two readers of one vendor read the paper proof: [report a](../reviews/2026-12-31-claude-pv-sh-finite-compactness-upper-a.md) and [report b](../reviews/2026-12-31-claude-pv-sh-finite-compactness-upper-b.md) both say "holds as written". The [summary](../reviews/2026-12-31-claude-pv-sh-finite-compactness-upper-summary.md) agrees. No error and no gap stands. Checked by a second reader: the upper bound R(T_s), SH implies PV, and the step from SH to Friedman's Lemma 5.3. The bound Con(T) stays draft, because nobody here checked Friedman's argument after that lemma.

## Corrections by the second reader

- Status and bounds, "SH implies PV": the base theory PA was missing.
- Variants: the precursor with overlapping groups, which the topic's README lists, was missing.
