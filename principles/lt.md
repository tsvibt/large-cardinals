# The Laver period statement (LT)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entries LT, LD, LF, ND and L2, the literature reviews in `literature/` and the early guide `results/program/early-guides/cardinals-summary.md`. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2027-01-01: 1 correction.

**In one sentence.** For each $n$ there is one multiplication table on $1,\ldots,2^n$ that obeys a simple law. Does the time its first row takes to repeat grow without bound as $n$ grows?

**This is not a principle of this project.** It comes from the literature. It has a page because it is the project's benchmark, and because [delayed deletion](dd.md), [filtering](laver-filtering.md), [square-root descent](root-descent.md) and the [period inequality](l2.md) are measured against it.

## Statement

In the words of the [atlas entry LT](../site/data/literature.js):

> Use the left-distributive table on 1,…,2ⁿ with x ∗ 1 the cyclic successor. For each k there is a level n ≥ 1 where the least period of row 1 is at least 2ᵏ.

## Definitions

- **Laver table.** The only operation ∗ on $1,\ldots,2^n$ with $a*1=a+1$ (and $2^n*1=1$) and $a*(b*c)=(a*b)*(a*c)$. The second law is **left distributivity**. The number $2^n$ is often written 0.
- **Row and period.** Row $a$ is the list $a*1,a*2,\ldots$. It repeats, and its period is a power of two. When $n$ goes up by one, the period stays the same or doubles. Background: [Dougherty and Jech, §3](https://arxiv.org/pdf/math/9209202#page=9).
- **Example.** In the table of size four, row 1 reads 2, 4, 2, 4, so its period is 2. At size eight it reads 2, 4, 6, 8 and repeats, so its period is 4.
- **[PA](../definitions/peano-arithmetic.md)** is Peano arithmetic. **Uniform $\Sigma_1$ reflection for $T$** says: whenever $T$ proves that a number with a checkable property exists, one really does.
- **$T_H$** ([definition page](../definitions/finite-hugeness-scheme.md)) is ZFC with a separate axiom "there is an $n$-huge cardinal" for each standard positive $n$. In terms of an elementary embedding $j:V\to M$ that first moves $\kappa$, "$n$-huge" says that $M$ contains all sequences of its elements of length $j^n(\kappa)$.
- **[I3](../definitions/rank-into-rank.md)** is the axiom that some rank $V_\lambda$ of the universe has a nontrivial elementary embedding into itself.
- **[WA₀](../definitions/wholeness-axiom.md)** is a weak form of the Wholeness Axiom: a nontrivial elementary $j:V\to V$ whose restriction to each set is a set. The replacement axioms are not extended to formulas that mention $j$.

**Logical form.** $\Pi^0_2$: for every $k$ there is a finite table, and a computer can check it.

## Equivalent descriptions

| Description | Kind | Source |
|---|---|---|
| **No vanishing word (LD).** For every fully bracketed word $w$ built from 1 and ∗, some $n$ has $w\ne2^n$ in the table of size $2^n$. It is enough to test $u_0=1$, $u_{i+1}=1*u_i$. | published equivalence, over primitive recursive arithmetic | [Dougherty and Jech, Theorem 4.4](https://arxiv.org/pdf/math/9209202#page=14) |
| **Reflection.** Uniform $\Sigma_1$ reflection for $T_H$, over PA. The same is claimed for ZF + WA₀ and for ZFC + WA₀. | preprint claim by Boyang Hu. See the next table | [Hu, Theorem A](https://hexagonmath.org/pdf/2612.03816v1#page=2) |
| **All table sizes.** For every $b$ there is $d\ge1$ such that every multiple of $2^d$ has first-row period at least $b$. Here tables of any size $N\ge2$ are allowed, as in Aguilera and Iannella. | short argument in a project note, draft | [Literature search](../literature/finitary-search.md) |
| **Left-edge tree colors.** The tree form of [delayed deletion](dd.md), with the rewrite tested along the left edge or everywhere. | paper proof, checked by a second reader ([report](../reviews/2026-12-31-claude-dd-equivalent-forms-summary.md)) | [Left edge](../results/delayed-deletion/forests-and-tree-colors/Left-edge.md) |
| **Superstrong and structural-reflection schemes.** Reflection for two other schemes of axioms, one for each finite length. | deduction in a project note. It rests on Hu's Theorem A. Draft | [Root descent, §1](../results/laver/root-descent/large-cardinals-and-root-descent.md) |

## Where it came from

From rank-into-rank embeddings. One elementary embedding of a rank can be applied to another, and this application is left-distributive. Its finite quotients are the Laver tables, so a question about embeddings becomes a question about how periods grow. The atlas calls this step "Embedding application". The project then took the statement as the model of what it looks for: a short question about finite objects with the strength of large cardinals.

## Status and bounds

These results belong to other authors. The status words describe what this project has checked, which is nothing beyond reading them.

| Bound | Kind | Status here | Where |
|---|---|---|---|
| **Upper.** I3 proves LT | published theorem of Laver | not re-checked here | [Biane, §7.2](https://www.mat.univie.ac.at/~slc/wpapers/s80biane.pdf#page=18) summarizes it |
| **Upper and lower.** Over PA, LT is equivalent to uniform $\Sigma_1$ reflection for $T_H$ | paper proof in a 2026 preprint | draft. The atlas says "No independent verification here" | [Hu, Theorem A](https://hexagonmath.org/pdf/2612.03816v1#page=2) |
| **Growth.** Bounds on the computations that the theory proves to halt, by way of the first level whose period reaches $2^k$ | paper proof in the same preprint | draft | [Hu, Theorem B](https://hexagonmath.org/pdf/2612.03816v1#page=2) |

**Lean.** Hu has published a [Lean development](https://github.com/Rogerhu12/laver-reflection). Project notes cite it and adapt ideas from it, for example [these notes on F](../lean/cardinals/SIGN-BOUNDS.md). The project's sources record no build or audit of it, and this repository contains no Lean theorem about LT. So LT is not marked Lean-checked here.

**A common slip.** The preprint ties LT to *reflection* for $T_H$. Mere consistency of $T_H$ is weaker in this comparison. And $T_H$ itself does not simply imply LT: if it proved LT, then by Hu's theorem it would prove its own consistency, which is impossible if it is consistent. The single axiom "for every $n$ there is an $n$-huge cardinal", added to ZFC, is stronger than the scheme, and it does prove LT ([Root descent, §1](../results/laver/root-descent/large-cardinals-and-root-descent.md), draft, citing Hu, §17).

## Variants

| Variant | Status | Where |
|---|---|---|
| [Delayed deletion](dd.md): keep the period-doubling positions as masks and drop the table | LT ⇒ DD is checked by a second reader ([report](../reviews/2026-12-31-claude-dd-laver-upper-pa-lower-summary.md)). The reverse is open | [dd.md](dd.md) |
| [Simultaneous filtering](laver-filtering.md): do the doubling records of rows filter each other exactly? | open | [laver-filtering.md](laver-filtering.md) |
| [Square-root descent](root-descent.md): step down to smaller tables through square roots | the upper bound from LT is checked by a second reader ([report](../reviews/2026-12-31-claude-root-descent-bounds-summary.md)). The reverse is open | [root-descent.md](root-descent.md) |
| [Periods of rows one and two (L2)](l2.md) | open | [l2.md](l2.md) |
| **Period mass (LF).** Is the limiting share of rows with a finite period equal to one? | open. A question of Biane | [Biane, §8](https://www.mat.univie.ac.at/~slc/wpapers/s80biane.pdf#page=19) |
| **Arbitrary sizes (ND).** First-row periods for tables of every size $N\ge2$ | see the next section | [Aguilera and Iannella, §5](https://arxiv.org/pdf/2610.06106#page=10) |
| **Multigenerator tables (ST, FM).** Two conjectures of Van Name on which letters are copied | open | [Van Name, §10](https://arxiv.org/pdf/1812.02761#page=131) |

## Known problems

- **ND, as printed.** Aguilera and Iannella's Conjecture 1 asks for a proof in PA that the first-row period tends to infinity over all sizes. Their Conjecture 2 includes that each value from 2 up occurs infinitely often. A project note observes that the two cannot both hold of the actual periods ([Literature search](../literature/finitary-search.md), draft). LT on powers of two is not affected.
- No refutation or retraction of LT or of Hu's theorem is recorded in the sources.

## Corrections by the second reader

- Status and bounds: the page said that the scheme $T_H$ does not simply imply LT. It did not say that the single axiom for all $n$ does. This upper bound is in the source on root descent. Added.
