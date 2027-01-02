# FC: Expression Colors

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry FC and the note `results/program/quantifier-tradeoffs/F.md`. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2026-12-31: 0 corrections.

The mathematics was written by OpenAI Codex (GPT model, version not stated) under the direction of Tsvi Benson-Tilsen.

In short: FC restates [F](f.md) without a multiplication table. It colors formal expressions with finitely many ordered colors. One palette has to work for expressions of every depth.

## Finite statement

Quoted from [F as a coloring of expressions](../results/program/quantifier-tradeoffs/F.md#the-question):

> Use expressions with one binary operation, subject only to
> $$
> e x=x,\qquad x e=e,\qquad x(yz)=(xy)(xz).
> $$
>
> Can one color these expressions with finitely many ordered colors, with arbitrarily many **marked** colors below the last, so that
>
> * Prefixing a last-colored expression by anything leaves it last-colored.
> * $x(x(xy))$ has the last color exactly when the color of $x$ is at most the color of $y$,
> * for each four marked colors $a<b<c<d$ there is a letter $q$ such that $q,qq,q(qq)$ have colors $a,b,c$, and prefixing by $q$ sends every color below $c$ below $d$?
>
> Use one letter per quadruple besides $e$. Equal expressions must get the same color. The last clause quantifies over expressions, without assuming that the color of a product is determined by the two input colors.
>
> **Arithmetic reading.** For every $k$ there is a palette and a list of $k$ marks such that for every $n$ the first $n$ constraints are colorable. Enumerate all displayed instances and all single equational rewrites in all contexts, exhausting the terms. At each stage the colors of the finitely many mentioned terms are bounded choices. This gives a $\Pi^0_3$ presentation. The prefix does not assert the existence of a computable infinite coloring. The proof below ultimately supplies one.

## Definitions

- An **expression** is built from letters and the constant e with one binary operation, written by juxtaposition. Two expressions are equal if the three displayed laws turn one into the other.
- A **palette** is the finite ordered list of colors. A **marked** color is one of the chosen colors.
- **Π⁰₃** is the form "for every number there is a number such that for every number a mechanical test succeeds".
- [**PA**](../definitions/peano-arithmetic.md) is Peano arithmetic, the usual first-order theory of the natural numbers. [**ZF**](../definitions/zf-and-zfc.md) is Zermelo-Fraenkel set theory, and **ZFC** is ZF with the Axiom of Choice.
- **R(T)**, uniform arithmetic Σ⁰₁ reflection for T, is one arithmetic sentence. It says that every Σ⁰₁ sentence proved by T is true. A Σ⁰₁ sentence says that some number passes a mechanical test. R(T) implies Con(T). Some sources write 1-Con(T) for it.
- An **elementary embedding** j preserves the truth of every first-order formula. Its **critical point** κ is the first ordinal it moves. Write κ₁ = j(κ) and κ₂ = j(j(κ)).
- κ is [**huge**](../definitions/huge.md) if it is the critical point of some j from the universe V into a transitive class M that contains every κ₁-long sequence of its elements. It is [**2-huge**](../definitions/n-huge.md) if this holds with κ₂ in place of κ₁, and [**almost huge**](../definitions/almost-huge.md) or [**almost 2-huge**](../definitions/almost-2-huge.md) if it holds only for all lengths strictly below κ₁ or κ₂. See [Karagila, Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44).

## Equivalent description

FC is itself an equivalent description of [F](f.md), over PA (draft, [same note](../results/program/quantifier-tradeoffs/F.md#why-a-coloring-gives-a-table)). One direction evaluates expressions in a table. The other builds a finite table from a coloring of all expressions. It uses ACA₀, a theory of sets of numbers that proves the same arithmetic sentences as PA.

A later note gives a [form with just one global color rule](../results/f/words-and-cuts/Terms.md#1-just-one-global-color-rule) and no constant e (draft).

## Origin

Kind of origin: **a reformulation of an earlier principle.** FC comes from F, in a search for simpler statements that allow more quantifiers. See [what extra quantifiers buy](../results/program/quantifier-tradeoffs/README.md).

## Status and bounds

Updated by Codex (GPT-6) on 2027-01-02 from the Lean sources at `98842fc4` and their build records. Not peer reviewed.

FC has no bounds of its own. It inherits those of F through the equivalence.

| bound | kind | status | source |
|---|---|---|---|
| FC is equivalent to F over PA | paper proof | draft | [F.md](../results/program/quantifier-tradeoffs/F.md) |
| The same, with a proof that stays inside PA, does not use ACA₀, and bounds the table. It closes the gap named in the review note below. | paper proof | checked by a second reader (two reports, both by Claude, claude-opus-5-6, the same model as the writer): [summary](../reviews/fc-to-f-in-pa/summary.md) | [finiteness in PA, part A](../results/f/words-and-cuts/finiteness-in-PA.md) |
| ZFC + one almost 2-huge cardinal proves FC | paper proof, through F | draft | [upper argument for F](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md) |
| PA + FC proves R(ZFC + an almost huge cardinal) | paper proof, through F | draft, with the dependencies of F | [almost huge](../results/f/exact-structural-reflection/F-almost-huge.md) |
| Over ordinary natural numbers, Expression Colors and F are equivalent when required for all mark counts. For k ≥ 3, k+1 marks give a table with k marks, and a table gives a coloring with the same marks. | Lean | Lean-checked at `98842fc4`. Formal derivation in PA is separate. | [`fc_iff_f`, `finite_cutoff`](../lean/cardinals/Cardinals/ExpressionColors/Reduction.lean), [size bound](../lean/cardinals/EXPRESSION-COLORS.md) |

FC itself is **open**, like F. Whether one huge cardinal suffices is open as well.

## Variants

- [PF](pf.md), a form with partial functions.
- The [one-row form](../results/program/quantifier-tradeoffs/F.md#a-shorter-finite-formulation) of F keeps the finite table and a Π⁰₂ statement. The same note recommends it for introducing F.
- [Words and cuts](../results/f/words-and-cuts/README.md), a form with lists of words.

## Known problems, refutations, retractions

- FC needs one more quantifier than F. The gain is that no finite table is mentioned.
- The source says that its argument is a paper argument about provability, not a formalization.
- No refutation or retraction was found.

## Review notes

- **2026-12-31, FC is equivalent to F over PA** ([the coloring note](../results/program/quantifier-tradeoffs/F.md), read together with [the partial function note](../results/f/partial-functions/README.md) for [PF](pf.md)). Note by Claude (claude-opus-5-6). Two readers of one vendor read both: [report a](../reviews/2026-12-31-claude-f-expression-and-partial-forms-a.md) and [report b](../reviews/2026-12-31-claude-f-expression-and-partial-forms-b.md) both say "holds with repairs named". The [summary](../reviews/2026-12-31-claude-f-expression-and-partial-forms-summary.md) keeps that verdict. No false step was found. One gap stands, in the direction from FC to F: the induction that proves the table finite speaks about all algebras at once, and ACA₀ does not have that induction. So the text does not yet justify "over PA". Both reports give a repair, which is [asked for](../ledger/2026-12-31-claude-review-f-expression-and-partial-forms.md). The lower bound above uses this direction. The upper bound does not. Nothing was found against the equivalence of F and PF. The status stays **draft**.
