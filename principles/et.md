# Extremal trees (ET), also called Conflicting Trees

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry and the imported write-ups linked below. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2026-12-31: 4 corrections.

A form of [Replay Windows](rw.md) without players. It asks whether a largest family of finite trees, any two of which conflict, must contain a tree with a good common scale.

## The finite statement

Quoted from [Replay Windows as an extremal theorem about finite trees](../results/rw/conflicting-trees/README.md#the-principle), written by OpenAI Codex (GPT model, version not named).

> For all positive integers $d,k$ there is $n\ge1$ for which the following holds. Put $m=2^n$ and $A=\{0,\ldots,m^2-1\}$. Color $A^d$ arbitrarily with four colors.
>
> Use finite rooted subtrees of $A^{<\omega}$ containing the empty word and closed under prefixes. Every internal vertex has exactly $m$ children, with edge labels the distinct letters appended there. Two trees **conflict** if their union has a vertex with more than $m$ children.
>
> **Every largest family of pairwise conflicting trees with $k$ internal vertices each contains a tree $T$ and a scale $1\le t<2n$ such that both of these numbers always have the parity of $t$:**
>
> 1. $\nu_2(a-b)$ for every pair of distinct sibling edge labels in $T$.
> 2. The number of colors in the residue class of $x$ modulo $2^t$, for every internal vertex $x$ of $T$ at depth $d$.
>
> Here $\nu_2$ counts factors of 2, and residue classes are taken coordinatewise in the entire colored set $A^d$. Trees can have leaves at different depths. Largest means maximum cardinality in the unrestricted conflict problem, before looking at the coloring. Its value is exactly
> $$
>  \binom{m^2}{m}^{k}.
> $$

## Words used

- **$A^{<\omega}$** is the set of all finite words over $A$, including the empty word. **$A^d$** is the set of words of length $d$.
- **Closed under prefixes.** With each word, the tree contains all its initial parts.
- **Internal vertex.** A word in the tree that has children there. Its children are the words with one more letter. Two children of one vertex are **siblings**.
- **$T_{\rm int}$**, used below, is the set of internal vertices of $T$.
- **Scale.** The number $t$. It says how many low binary digits are looked at.
- **PA** is Peano arithmetic. Woodin cardinals are explained on the [page for RW](rw.md#words-used).

## An equivalent description

From the same write-up, all on paper and all **draft**:

- The largest size strictly drops when the trees that meet both parity conditions at a common scale are forbidden. This is a direct restatement.
- The largest families are exactly the exact covers of full trees of height $k$ by such patterns: each full tree contains exactly one member ([section 1](../results/rw/conflicting-trees/README.md#1-the-sharp-count)).
- A version that tests only the vertices at depth $d$ is also equivalent to RW over PA:

> Put $L=T_{\rm int}\cap A^d$. Replace condition 1 entirely by
>
> * for every distinct $x,y\in L$, if $i$ is the first coordinate in which they differ, then $\nu_2(x_i-y_i)\equiv t\pmod2$.

## Where it came from

It reformulates an earlier principle. The path is [RW](rw.md), then the four-color matrix game of [One column](../results/rw/three-questions/MATRIX.md), then this statement. The construction lists every possible course of the game as a tree. Different courses give trees that conflict, and together they form a family of the largest size. The note shows that largest families are more general than the lists that come from a game, so the forward direction needs its own argument. The [atlas data](../site/data/catalog.js) also draws a step from [Finite pile](fp.md) to this statement, called "Remove play".

Its tie to Woodin cardinals comes only through RW.

## Status and bounds

No Lean theorem covers this version.

| bound | kind | status | where |
|---|---|---|---|
| Equivalent to RW over PA | paper proof | checked by a second reader (Claude, claude-opus-5-6): [summary of two reports](../reviews/2026-12-31-claude-rw-equivalent-forms-summary.md) | [sections 3 and 4](../results/rw/conflicting-trees/README.md#3-from-rw-to-the-stronger-extremal-theorem) |
| ZFC with infinitely many Woodin cardinals proves it | paper proof, through the equivalence with RW in the row above | checked by a second reader (Claude, claude-opus-5-6), assuming the published Martin–Steel theorem: [summary of two reports](../reviews/2026-12-31-claude-three-questions-upper-woodin-summary.md) | [original draft of RW, section 2](../results/rw/replay-windows/replay-windows.md) |
| PA with this statement proves Con(ZFC with one Woodin cardinal) | paper proof, through RW and a theorem of Koellner and Woodin | draft. [The review of this bound for RW](rw.md#review-notes) names a gap | [RW overview](../results/rw/replay-windows/README.md#claims-to-check), [the conditional Lean result for RW itself](../lean/replay-windows/ONE-WOODIN.md) |
| The size of a largest family is $\binom{m^2}{m}^k$ | paper proof | draft | [section 1](../results/rw/conflicting-trees/README.md#1-the-sharp-count) |

The note relies on the earlier equivalence between RW and the matrix game and does not recheck it. It infers no stronger consistency bound.

## Variants

- The one-level version above. Either version can also take $k=d^2$ throughout.
- A [cover version](../results/rw/conflicting-trees/README.md#stronger-cover-theorem): patterns have at most $k$ internal vertices and cover each full tree between 1 and $\ell$ times, with $\ell$ fixed before $n$. Draft; also equivalent to RW.
- [Other static forms](../results/rw/conflicting-trees/Alternatives.md): a graph lifting criterion and an extremal problem on words.
- [Finite pile](fp.md) and [Three Questions](3q.md), which keep a game.

## Known problems, refuted versions

- With no bound on the overlap, the cover version for the stronger sibling condition is **refuted**, for $d=2$, $k=6$ and every $n$ (argument on paper, checked by a second reader (Claude, claude-opus-5-6): [summary of two reports](../reviews/2026-12-31-claude-nearby-versions-refuted-summary.md); [end of the cover section](../results/rw/conflicting-trees/README.md#stronger-cover-theorem)).
- A version that asks for a family of partial maps closed under all restrictions is **refuted**, already for $d=h=2$ and every $n$ (argument on paper, checked by a second reader (Claude, claude-opus-5-6): [summary of two reports](../reviews/2026-12-31-claude-nearby-versions-refuted-summary.md); [Alternatives, section 3](../results/rw/conflicting-trees/Alternatives.md#3-the-exact-obstruction-to-hereditary-closure)).
- The case $d=k=1$ of the one-level test can be empty. The reverse proof uses larger dimensions.
- No refutation or retraction of the main statement is recorded in the sources.

## Corrections by the second reader

- Words used: $T_{\rm int}$ occurs in a quoted passage and was not defined.
- An equivalent description: the three items had no status. The header of the source makes them drafts.
- Where it came from: the atlas's step from Finite pile was missing.
- Table, lower bound: the gap found in the bound for RW was not mentioned.
