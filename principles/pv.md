# PV: Private Team Prices

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry PV and the notes `team-prices.md`, `Weaker-bounds.md` and `Strength.md` under `results/supercompact/exact-and-cover/`. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2027-01-01: 1 correction.

The mathematics was written by OpenAI Codex (GPT model, version not stated) under the direction of Tsvi Benson-Tilsen.

In short: players on a finite board are offered tokens at various prices. Each face of the board must settle on a price. Every cheaper price must be justified by a small team that cannot be served. At the chosen price any two players must be able to get their tokens together. In the **private** version players can receive only their own tokens. The [shared version](sh.md) has its own page.

## Finite statement

Quoted from [team prices on a complex](../results/supercompact/exact-and-cover/team-prices.md#the-question), which states both versions together. PV is the version with private offers.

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

## Definitions

- A **simplicial complex** is a family of finite sets, called faces, closed under taking subsets.
- [**PA**](../definitions/peano-arithmetic.md) is Peano arithmetic, the usual first-order theory of the natural numbers. [**ZF**](../definitions/zf-and-zfc.md) is Zermelo-Fraenkel set theory, and **ZFC** is ZF with the Axiom of Choice.
- **Con(T)** is the arithmetic sentence saying that the theory T proves no contradiction.
- **R(T)**, uniform arithmetic Σ⁰₁ reflection for T, is one arithmetic sentence. It says that every Σ⁰₁ sentence proved by T is true. A Σ⁰₁ sentence says that some number passes a mechanical test. R(T) implies Con(T). Some sources write 1-Con(T) for it.
- κ is [**m-subtle**](../definitions/n-ineffable-and-n-subtle.md) if, for every closed unbounded C ⊆ κ and every assignment of a subset of α₁ to each increasing m-tuple α₁ < … < α_m below κ, some m+1 points of C are homogeneous: the sets assigned to their m-tuples agree below the smaller first points. See [Friedman 1998, §2](https://arxiv.org/pdf/math/9811187#page=15) for the definition the sources use.
- [**T**](../definitions/finite-subtlety-scheme.md) is ZFC plus, for each standard positive integer d, a separate axiom "there is a d-subtle cardinal". [**U**](../definitions/all-subtle-degrees.md) is ZFC plus the single axiom "for every positive integer d there is a d-subtle cardinal".
- A cardinal κ is [**measurable**](../definitions/measurable.md) if it is uncountable and carries a nonprincipal κ-complete ultrafilter: a two-valued notion of "large subset of κ" in which fewer than κ large sets always have a large intersection.
- κ is [**strongly compact**](../definitions/strongly-compact.md) if for every λ ≥ κ the family P_κ(λ) of subsets of λ of size below κ carries a fine κ-complete ultrafilter. **Fine** means that each element of λ belongs to almost every small set. κ is [**supercompact**](../definitions/supercompact.md) if these ultrafilters can also be taken **normal**: a function choosing a member of each small set is constant on a large family.
- ℶ₀(κ) = κ, and ℶ_(m+1)(κ) is the size of the power set of ℶ_m(κ).
- **T_p** is a sufficiently large fixed finite part of ZFC plus one axiom for each standard m ≥ 1. The axiom says that some regular uncountable κ has a fine κ-complete ultrafilter on P_κ(ℶ_m(κ)). Different m may use different κ.

## Equivalent description

A form with more quantifiers is equivalent over PA, provided the number of points per face is capped. It replaces the exact limits on prices and marks by two uniform bounds chosen before the number of marks ([Bounds](../results/program/quantifier-tradeoffs/Bounds.md#team-prices-both-private-and-shared), draft).

## Origin

Kind of origin: **a large cardinal, by way of an infinite characterization.**

- For unrestricted infinite boards, being able to choose tokens that agree in pairs characterizes strongly compact cardinals when offers are private. See [why the hypotheses are different](../results/supercompact/exact-and-cover/team-prices.md#why-the-hypotheses-are-different) and the earlier [pair-agreement note](../results/supercompact/finite-operations/supercompact-pair-agreement.md).
- Within the project it replaces the copying map of [Exact and Cover](ec.md). Its direct precursor is [bids on overlapping groups](../results/supercompact/exact-and-cover/Overlapping-groups.md).

## Status and bounds

| bound | kind | status | source |
|---|---|---|---|
| R(T_p) implies PV, over PA | paper proof | checked by a second reader (Claude, claude-opus-5-6), assuming only textbook theorems: [summary of two reports](../reviews/2026-12-31-claude-pv-sh-finite-compactness-upper-summary.md) | [weaker bounds, §1](../results/supercompact/exact-and-cover/Weaker-bounds.md) |
| One strongly compact cardinal suffices | paper proof | draft, improved by the row above | [one-cardinal upper arguments](../results/supercompact/exact-and-cover/team-prices.md#one-cardinal-upper-arguments) |
| PV implies Con(T), over ZFC | paper proof | draft. The step to Friedman's Lemma 5.3, over PA, is checked by a second reader ([summary](../reviews/2026-12-31-claude-pv-sh-finite-compactness-upper-summary.md)). The rest imports a published proof by Friedman, which the source did not verify in full. | [lower bound](../results/supercompact/exact-and-cover/team-prices.md#lower-bound-from-the-plain-fragment) |
| PV follows from finite subtlety | not claimed | open when later offers can read both earlier successes and earlier failures | [Strength, §7](../results/supercompact/exact-and-cover/Strength.md#team-prices) |
| Lean | none | none | |

## Variants

- [SH: Shared](sh.md) lets players receive tokens of others. Shared implies Private.
- **Hidden successes.** If later offers cannot read which tokens were chosen earlier, both versions fall between the same bounds as [Exact and Cover](ec.md) ([Strength, §7](../results/supercompact/exact-and-cover/Strength.md#team-prices), draft).
- **Prices only.** If private offers see only earlier prices, one measurable cardinal suffices ([control](../results/supercompact/exact-and-cover/team-prices.md#new-control-when-later-offers-see-only-prices), draft). The case of hidden successes above gives a better bound for this version.
- **Hidden failures.** The proof with one measurable cardinal still works if private offers may also read earlier successes, as long as they cannot read which teams failed (same section, draft).

## Known problems, refutations, retractions

- **No evidence of strength near strongly compact cardinals.** The lower bound comes from the plain part of the rule, with no real decision by a team.
- **The infinite characterization does not transfer.** Recovering a strongly compact cardinal from the finite rules is open.
- No refutation or retraction was found.

## Review notes

- **2026-12-31, the upper bound from finite degrees of compactness.** Note by Claude (claude-opus-5-6). Two readers of one vendor read the paper proof: [report a](../reviews/2026-12-31-claude-pv-sh-finite-compactness-upper-a.md) and [report b](../reviews/2026-12-31-claude-pv-sh-finite-compactness-upper-b.md) both say "holds as written". The [summary](../reviews/2026-12-31-claude-pv-sh-finite-compactness-upper-summary.md) agrees. No error and no gap stands. Checked by a second reader: the upper bound R(T_p), and the step from PV to Friedman's Lemma 5.3. The bound Con(T) stays draft, because nobody here checked Friedman's argument after that lemma.

## Corrections by the second reader

- Variants: the version with visible successes and hidden failures was missing. The source states it at the end of the section on the control, and [Strength, §8](../results/supercompact/exact-and-cover/Strength.md#8-assessment) uses it. The sentence that compared the two controls is now clearer.
