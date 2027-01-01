# Q: Marked Quadruples

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry Q, the variants note and referee report under `results/f/full-domain-triples/`, and the Lean package `lean/cardinals/`. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2027-01-01: 2 corrections.

The mathematics was written by OpenAI Codex (GPT model, version not stated) under the direction of Tsvi Benson-Tilsen.

In short: Q is the four-step version of the triple principle. One row must visit any four marked levels in turn. It implies [F](f.md), and the first proof of F from a 2-huge cardinal goes through it.

## Finite statement

Quoted from [the upper referee report](../results/f/full-domain-triples/reports/F-upper-bound-audit.md#the-precise-finite-statements), which states Q and F together:

> For $r=3,4$, require a finite algebra with a constant $e$ and $e*x=x,\ x*e=e,\ x*(y*z)=(x*y)*(x*z)$. Put $L_x(y)=x*y$. Require $x\le y$ iff $L_x^r(y)=e$ to define a total preorder. The levels are its equivalence classes, denoted by $\delta(x)$, with $\infty=\delta(e)$. Mark $k$ distinct ordinary levels. A trajectory of length $m$ lists the levels of $x,L_x(x),\ldots,L_x^{m-1}(x)$.
>
> - $Q(k)$ uses $r=4$ and realizes every increasing quadruple of marks as a trajectory.
> - $F(k)$ uses $r=3$ and realizes every increasing triple. For each increasing marked $a<b<c<d$ some row realizing $a,b,c$ must also satisfy $\delta(x*y)<d$ for every label $y$ with $\delta(y)<c$. Unmarked levels count.

Q is the assertion that Q(k) holds for every k.

**Example.** In the classical Laver table of size 32, row 1 visits levels 0, 1, 2, 4.

## Definitions

- A **row** of a table is the function L_x(y) = x∗y. **Left distributive** means x∗(y∗z) = (x∗y)∗(x∗z), so each row respects the multiplication.
- A **total preorder** is a ranking that allows ties. Its **levels** are the classes of tied elements. The level of e is the top, written ∞. Each row acts on levels.
- [**PA**](../definitions/peano-arithmetic.md) is Peano arithmetic, the usual first-order theory of the natural numbers. [**ZF**](../definitions/zf-and-zfc.md) is Zermelo-Fraenkel set theory, and **ZFC** is ZF with the Axiom of Choice.
- **R(T)**, uniform arithmetic Σ⁰₁ reflection for T, is one arithmetic sentence. It says that every Σ⁰₁ sentence proved by T is true. A Σ⁰₁ sentence says that some number passes a mechanical test. R(T) implies Con(T). Some sources write 1-Con(T) for it.
- An **elementary embedding** j preserves the truth of every first-order formula. Its **critical point** κ is the first ordinal it moves. Write κ₁ = j(κ) and κ₂ = j(j(κ)).
- κ is [**huge**](../definitions/huge.md) if it is the critical point of some j from the universe V into a transitive class M that contains every κ₁-long sequence of its elements. It is [**2-huge**](../definitions/n-huge.md) if this holds with κ₂ in place of κ₁, and [**almost huge**](../definitions/almost-huge.md) or [**almost 2-huge**](../definitions/almost-2-huge.md) if it holds only for all lengths strictly below κ₁ or κ₂. See [Karagila, Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44).

## Equivalent descriptions

- The four marks are the levels of x, x∗x, x∗(x∗x) and x∗(x∗(x∗x)). The next step must give e. This restates the definition ([variants note, §1](../results/f/full-domain-triples/drafts/huge-P-variants.md#1-the-questions)).
- It is enough to ask for four **consecutive** marks. The remaining quadruples can be built in the same table ([variants note, §3](../results/f/full-domain-triples/drafts/huge-P-variants.md#3-basic-action-facts)). Lean-checked: `Table.five_points` in [Windows.lean](../lean/cardinals/Cardinals/Triples/Windows.lean) for the step on five points, and `Code.fill_in_isigma1` in [InternalWindows.lean](../lean/cardinals/Cardinals/Triples/InternalWindows.lean) for the whole reduction in weak arithmetic.

## Origin

Kind of origin: **a large cardinal, and a variant of an earlier principle.**

- It raises the exponent in [P](p.md) from three to four and prescribes one more point.
- It is modelled on the critical sequence κ → κ₁ → κ₂ → κ₃ of a 2-huge embedding.

## Status and bounds

| bound | kind | status | source |
|---|---|---|---|
| ZFC + one 2-huge cardinal proves Q | paper proof | checked by a second reader (two reports, both by Claude, claude-opus-5-6): [summary](../reviews/2026-12-31-claude-f-tree-algebra-summary.md) | [variants note, §6](../results/f/full-domain-triples/drafts/huge-P-variants.md#6-draft-upper-bound-from-one-2-huge-cardinal), [upper referee report](../results/f/full-domain-triples/reports/F-upper-bound-audit.md) |
| ZFC + H(2) proves Q, where H(2) asserts one normal measure of 2-huge type | Lean | Lean-checked: `twoHuge_proves_Q` | [TwoHuge.lean](../lean/cardinals/Cardinals/Triples/TwoHuge.lean) |
| Q implies F, already in the weak arithmetic IΣ₁ (induction for Σ₁ formulas only) | Lean | Lean-checked: `q_implies_f_isigma1`, and `q_implies_f` for PA | [Statements.lean](../lean/cardinals/Cardinals/Triples/Statements.lean) |
| PA + Q proves everything that PA + F proves, for example R(ZFC + an almost huge cardinal) | paper proof | draft, with all the dependencies of F | [the page on F](f.md#what-f-implies-paper) |
| The [Laver period principle](lt.md) implies Q over PA | paper proof | checked by a second reader (two reports, both by Claude, claude-opus-5-6), assuming Theorem A of a [preprint by Hu](https://hexagonmath.org/pdf/2612.03816v1), which is not checked here: [summary](../reviews/2026-12-31-claude-f-variants-and-growth-summary.md) | [variants note, end of §6](../results/f/full-domain-triples/drafts/huge-P-variants.md#what-this-would-calibrate) |
| Q does not imply the Laver period principle over PA, if the theory $T_H$ is consistent. $T_H$ is ZFC with a separate axiom for each finite order of hugeness | paper proof | checked by a second reader (two reports, both by Claude, claude-opus-5-6), with the same assumption: [summary](../reviews/2026-12-31-claude-f-variants-and-growth-summary.md) | [variants note, end of §6](../results/f/full-domain-triples/drafts/huge-P-variants.md#what-this-would-calibrate) |
| Q from an almost 2-huge cardinal | not claimed | open. The almost 2-huge proof of F avoids Q. | [upper argument for F](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md) |

"Lean-checked" repeats what [TRIPLES.md](../lean/cardinals/TRIPLES.md) reports. The build was not rerun for this page. Lean also proves that F implies strong reflection statements (see [F](f.md#what-f-implies-lean)). No single Lean theorem that starts from Q is listed for them.

No primitive recursive function bounds the size of the tables ([variants note, §5](../results/f/full-domain-triples/drafts/huge-P-variants.md#5-a-common-lower-bound-beyond-primitive-recursion)). Status: checked by a second reader (two reports, both by Claude, claude-opus-5-6): [summary](../reviews/2026-12-31-claude-f-variants-and-growth-summary.md).

## Variants

- [F](f.md): cut off the fourth point and keep the control over the interval.
- C, between Q and F, asks that a row can be continued and then recovered by cutting. See the [variants note](../results/f/full-domain-triples/drafts/huge-P-variants.md#c-continue-a-row).
- G, weaker than F, adds to [P](p.md) a second row for each four marks a < b < c < d. That row starts at a, sends a to b, and sends c to at most d. For the unbounded statements, Q ⇒ C ⇒ F ⇒ G ⇒ P ([variants note, §§1 and 4](../results/f/full-domain-triples/drafts/huge-P-variants.md#g-one-extra-input)). Lean checks Q ⇒ F (see the table). The steps through C and G are checked by a second reader (two reports, both by Claude, claude-opus-5-6): [summary](../reviews/2026-12-31-claude-f-variants-and-growth-summary.md).
- For each fixed r ≥ 3, the same question for r marks in a row. Here r = 3 is [P](p.md) and r = 4 is Q. See [relatives of different strengths](../results/f/full-domain-triples/README.md#4-find-relatives-of-different-strengths).

## Known problems, refutations, retractions

- No proof separates Q from C, F or G. Whether F implies Q is open.
- A 28-element table satisfies F on four marks but not C on the same marks. This is one table, not a separation of the principles ([variants note, §2](../results/f/full-domain-triples/drafts/huge-P-variants.md)).
- No refutation or retraction was found.

## Corrections by the second reader

- Status and bounds: the source also argues that Q does not give back the Laver period principle. That row was missing.
- Variants: G was used under "Known problems" but not explained, and the order of the variants was missing.
