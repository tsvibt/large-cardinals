# Insertion on disjoint stars (DS)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry DS and the note `literature/finite-stars.md`. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2026-12-31: 0 corrections.

**In one sentence.** Insert finite sets one after another, each becoming a center or pointing to an earlier center by a rule that looks at all smaller configurations. Can we always arrange that one large grid of sets gets a single common label?

Everything below is by OpenAI Codex (GPT model, version not stated) under the direction of Tsvi Benson-Tilsen. It is a **draft**, except for the two claims marked "checked by a second reader" in the table. Nothing is Lean-checked.

## Statement

Quoted from [A finite insertion rule on disjoint stars](../literature/finite-stars.md):

> For every $d,p\ge 1$, is there an $n$ with the following property? Use as vertices all $d$-element subsets of $\{0,\ldots,n-1\}$. Compare them by the largest element on which they differ. The set containing that element comes later. This is colex order.
>
> 1. At any time, each vertex already inserted is either a **center** or points to a center. Start empty. Choose which vertices to insert, in increasing order, with skips allowed.
> 2. An arbitrary table takes a configuration and a later vertex $x$. It proposes a center of that configuration or passes. For the actual move, consult it on **every** configuration obtained by deleting vertices, including deleting none. Deletions must keep the target and the pointer of every retained noncenter. Use the earliest center proposed. If all pass, make $x$ a center.
> 3. Give $x$ label $\max y$ if it points to $y$ with $\max y<\min x$. In every other case give it a blank label.
>
> **For every table, can one insert all $d$-subsets of some $p$-element set $E$ with a single common label?** Extra inserted vertices are allowed. Blank throughout is a success.

DS is the assertion that the answer is yes: for every $d,p$ there is such an $n$.

## Definitions

- **Center**: an inserted vertex that points to nothing. **Star**: a center with the vertices that point to it.
- **Table**: any function from (configuration, new vertex) to a proposed center or "pass". For fixed $n$ there are finitely many, and we may see the table before we choose what to insert.
- **Example of a label**, from the source: vertices that point to $\{0,4\}$ and to $\{2,4\}$ get the same label 4, if their own least elements exceed 4. The label forgets which center was used.
- **[$k$-subtle cardinal](../definitions/n-ineffable-and-n-subtle.md)**: one step in a rising sequence of large cardinal notions far below measurable cardinals. See [Friedman's Annals paper](https://arxiv.org/pdf/math/9811187) for the definition.
- **[$T$](../definitions/finite-subtlety-scheme.md)** is ZFC with a separate axiom "there is a $k$-subtle cardinal" for each standard positive $k$. **[$T^+$](../definitions/all-subtle-degrees.md)** is ZFC with one sentence that says this for all $k$ at once. The atlas calls this theory U. It is not the theory that the atlas calls T⁺. **Con($T$)** says that $T$ is consistent.

## Equivalent description

None in the sources.

## Where it came from

It varies an earlier principle from the literature. Harvey Friedman's [tree manuscript of March 1998](https://u.osu.edu/friedman.8/files/2014/01/FinTreNec98-1ia73bv.pdf#page=9) has an insertion rule on trees, atlas entry GT ("Greedy trees · common ancestors"). The atlas records the step GT → DS as a restriction. Friedman's Lemma D.15 uses trees of height at most two. Remove the root of such a tree and disjoint stars remain. DS also tests less: only the largest element of an entirely lower target. The large cardinals enter through Friedman's work on finite functions and subtle cardinals.

## Status and bounds

| Bound | Kind | Status | Where |
|---|---|---|---|
| **Upper.** $T^+$ proves DS. Each vertex is coded by its decreasing listing. Friedman's finite Proposition B (lexicographic form) and the finite Ramsey theorem then give the common label | paper proof | checked by a second reader (Claude, claude-opus-5-6), assuming Friedman's published Theorem 4.18: [summary of two reports](../reviews/2026-12-31-claude-ds-subtle-bounds-summary.md) | [Upper bound in one step](../literature/finite-stars.md) |
| **Lower.** ZFC + DS proves Con($T$) | paper proof, conditional. The note carries the argument to Lemma 5.2 of the Annals paper and relies on the rest of Friedman's Part 5 | draft. The step from DS to the statement of Lemma 5.2 is checked by a second reader ([summary](../reviews/2026-12-31-claude-ds-subtle-bounds-summary.md)). The source calls it a "proposed reduction until separately reviewed" | [Lower bound](../literature/finite-stars.md) |
| Equivalence with consistency, or a reflection theorem | not claimed | open | [What would follow](../literature/finite-stars.md) |
| Anything checked in Lean | none | none | |

## Variants

- **GT**, Friedman's rule with common ancestors, is the parent. **TD** and **FB** are the nearest entries that the atlas compares with DS. All three are in the [atlas data](../site/data/literature.js) and the [literature search](../literature/finitary-search.md).
- For other project principles measured by finite subtlety, see the atlas entries EC ([Rank Exact and Cover](ec.md)) and XM ([Crossed matchings](xm.md)).

## Known problems

- **A gap in the parent's proof.** In Friedman's Lemma D.22 the selected value need not decrease when the configuration is extended. The note gives a small example in which it rises from 1 to 2. It proposes a repair that uses the least value and one spare coordinate ([Getting all order types](../literature/finite-stars.md)). The repair is checked by a second reader ([summary](../reviews/2026-12-31-claude-ds-subtle-bounds-summary.md)). The rest of Friedman's Part 5 is not, so the lower bound stays a draft. The atlas shows the lower bounds of both GT and DS as conditional.
- **The last part is not checked.** The author of the note searched the rest of Friedman's Part 5 for other uses of the replaced hypothesis and found none. The note adds that such a search cannot rule out an implicit use.
- No refutation or retraction of DS is recorded.

## Review notes

- **2026-12-31, the upper bound and the proposed lower bound.** Note by Claude (claude-opus-5-6). Two readers of one vendor read the paper proofs: [report a](../reviews/2026-12-31-claude-ds-subtle-bounds-a.md) and [report b](../reviews/2026-12-31-claude-ds-subtle-bounds-b.md) both say "holds as written". The [summary](../reviews/2026-12-31-claude-ds-subtle-bounds-summary.md) agrees. No error and no gap stands. Two claims go from draft to **checked by a second reader**: the upper bound, assuming Friedman's published Theorem 4.18, and the step from DS to the statement of his Lemma 5.2. The bound Con($T$) stays draft, because nobody here checked all of Friedman's argument after that lemma.
