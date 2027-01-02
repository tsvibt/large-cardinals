# Unique normal forms (UNF)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry and the imported write-ups linked below. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2027-01-01: 6 corrections.

The full name is "copying jumps with unique normal forms". A jump moves points up a finite chain. Undoing jumps should lead from each point to the same final point, whatever path is taken.

## The finite statement

Quoted from [Copying jumps with unique normal forms](../results/unf/copying-jumps/Normal-forms.md#1-complete-statement), written by OpenAI Codex (GPT model, version not named).

> Take a finite chain. A jump $f$ is a labeled strictly increasing map on a prefix ending at $A_f$, with $B_f=f(A_f)$. Its first moved point $c_f$ must exist and satisfy $f(c_f)>A_f$. Labels may carry identical maps.
>
> For each $f,g$ with $B_g<A_f$ there is a product $h=f*g$, also a jump, satisfying
>
> $$
> (c_h,A_h,B_h)=(f(c_g),f(A_g),f(B_g)),\qquad h(f(x))=f(g(x))\quad(x\le A_g).
> $$
>
> Use exactly these products. For fixed $f$ they are injective in $g$, with $f*g=g$ when $B_g<c_f$. Require
>
> $$
> f*(g*r)=(f*g)*(f*r)\qquad(B_r<A_g,\ B_g<A_f).
> $$
>
> An **undo step** takes $f(x)$ to $x$ whenever $f(x)>x$. A point admitting no undo step is a **root**.
>
> **For every positive integer $n$, is there such a finite system satisfying all three conditions?**
>
> 1. Every point reduces to a unique root.
> 2. There are at least $n$ roots.
> 3. For consecutive roots $b<d$, every point $a<b$ is $c_f$ for some $f$ with $A_f=b$ and $B_f<d$.

## Words used

- **Finite chain.** Finitely many points in a fixed order.
- **Strictly increasing map.** If $x<y$ then $f(x)<f(y)$.
- **$A_f$, $B_f$, $c_f$.** The last point where $f$ is defined, its image, and the first point that $f$ moves.
- **Label.** A name for a map. Two labels can carry the same map.
- **Injective in $g$.** Different $g$ give different products $f*g$.
- **Left distributive.** The displayed law $f*(g*r)=(f*g)*(f*r)$: copying a copy is the copy of the copies.
- **Root.** A point from which no undo step is possible. It is also called a normal form.
- **$\Pi^0_2$.** A statement of the form "for every number there is a number that passes a finite check".
- **Uniform $\Pi^0_2$ reflection for a theory $T$.** Every $\Pi^0_2$ statement of arithmetic that $T$ proves is true.
- **PA** is Peano arithmetic, **ZFC** the usual set theory, **ZF** the same without the Axiom of Choice.
- **Vopěnka cardinal.** An inaccessible cardinal $\kappa$ such that in every collection of $\kappa$ structures from $V_\kappa$, in one fixed small language, some member embeds elementarily into a different member.
- **Strong cardinal.** A cardinal $\kappa$ such that for every height $\lambda$ there is an elementary embedding of the universe into a transitive class $M$ that first moves $\kappa$, sends it above $\lambda$, and has $V_\lambda\subseteq M$.
- **Woodin cardinal.** See the [page for RW](rw.md#words-used).

## Equivalent descriptions

**Of condition 1.** From [section 2](../results/unf/copying-jumps/Normal-forms.md#2-how-a-fixed-outside-point-led-to-this) of the source:

> * Every point reduces to a unique root.
> * Every two-coloring of the roots extends to a coloring of the chain constant on all jump edges.
> * Every relation of any fixed positive arity on the roots has an extension invariant under applying a jump to any one coordinate in its domain.

**Of the whole principle.** The following are drafts on paper, over PA.

- A single finite multiplication table, from [Many square roots in a finite magma](../results/unf/increasing-lists/squares.md#the-question). A magma is a set with one binary operation. An idempotent is an element with $xx=x$.

> Let the idempotents $P$ of a finite magma multiply as minimum on a chain. For each element $x$ require
> $$
> l_x=(xx)x,\qquad s_x=xx,\qquad r_x=x(xx)
> $$
> to belong to $P$, with $l_x<s_x<r_x$ if $x\notin P$. Grade $x$ by $r_x$. The parts strictly below each grade are closed under multiplication.
>
> For each $x\notin P$, left multiplication by $x$ must **embed the part below its square into the part below its right cube**, fixing the part below its left cube and sending the rest strictly above its square. An embedding is an injective map preserving multiplication. Empty parts are allowed.
>
> On $P$ join $p$ to $xp$ whenever $xp\in P$ and $p<xp$.
>
> **Can there be arbitrarily many connected components if for every two component minima $b<t$ and every $p<b$ in $P$ one can solve**
> $$
> xx=b,\qquad bx=p,\qquad xb<t\ ?
> $$

- A [table on a total preorder](../results/unf/table-variants/README.md#where-to-start) in place of the system of jumps.
- The original statement [without injectivity](../results/unf/increasing-lists/injectivity.md).

## Where it came from

The source notion is the Vopěnka cardinal. Below such a cardinal there are many elementary embeddings between rank segments, and one such embedding can be applied to another. Recording only the last point of the domain, its image and the first moved point gives the jumps and their copying law. The write-up then asks which information a jump can be made to preserve. It colors the roots freely and extends the coloring to all points by undoing jumps. Asking that this always works leads to unique roots. See [section 2](../results/unf/copying-jumps/Normal-forms.md#2-how-a-fixed-outside-point-led-to-this), and [Comparisons](../results/unf/copying-jumps/Comparisons.md) for the earlier copying question without the condition on roots.

## Status and bounds

Updated by Codex (GPT-6) on 2027-01-02 from the Lean sources at `98842fc4` and their build records. Not peer reviewed.

The import header of the main note gives the principle the status **open**. The notes as imported record no independent review. Five claims have since been read here by second readers, as the table and the paragraph below it say.

| bound | kind | status | where |
|---|---|---|---|
| [Deletion](deletion.md) gives UNF over ordinary natural numbers, with exactly the requested number of roots. | Lean | Lean-checked at `98842fc4` | [`D_to_UNF`, `D_to_strong`](../lean/cardinals/Cardinals/Deletion/Reduction.lean), [guide and hypotheses](../lean/cardinals/DELETION.md) |
| One Vopěnka cardinal suffices | paper proof | checked by a second reader (Claude, claude-opus-5-6), assuming a published theorem of Hamkins: [summary of two reports](../reviews/2026-12-31-claude-unf-upper-vopenka-summary.md) | [Normal forms, section 4](../results/unf/copying-jumps/Normal-forms.md#4-upper-bound-from-a-vopěnka-cardinal) |
| PA with UNF proves uniform $\Pi^0_2$ reflection for ZFC with a proper class of strong cardinals and a proper class of Woodin cardinals, and for ZFC with infinitely many Woodin cardinals | paper proof | checked by a second reader (Claude, claude-opus-5-6), assuming a published theorem of Jensen, Schimmerling, Schindler and Steel: [summary of two reports](../reviews/2026-12-31-claude-unf-lower-strong-woodin-summary.md) | [two successive collapses](../results/unf/copying-jumps/UNF-squares.md#1-proposed-result) |
| The same for two theories that contain the scheme "the ordinals are essentially subtle": ZF with at least $k$ weakly supercompact cardinals for each standard $k$, and ZFC with at least $k$ measurable cardinals for each standard $k$ | paper proof | checked by a second reader (Claude, claude-opus-5-6): [summary of two reports](../reviews/2026-12-31-claude-unf-lower-small-embeddings-summary.md) | [small embeddings](../results/unf/copying-jumps/UNF-embeddings.md) |
| The same for the first of these two theories together with the graph form of the weak Vopěnka principle for definable classes | paper proof | checked by a second reader (Claude, claude-opus-5-6): [summary of two reports](../reviews/2026-12-31-claude-unf-weak-vopenka-and-rw-summary.md) | [unbounded images](../results/unf/copying-jumps/UNF-higher.md#1-statements) |
| The same for ZFC with one Woodin cardinal | paper proof by core models | draft | [core model argument](../results/unf/copying-jumps/UNF-core.md) |
| The same for a proper class of cardinals $\kappa$ of Mitchell order $(2^\kappa)^+$ | paper proof | draft | [extender argument](../results/unf/copying-jumps/UNF-extenders.md) |
| The same for ZFC with the scheme "the ordinals are essentially subtle" | paper proof | draft | [from copying jumps to set theory](../results/unf/copying-jumps/UNF-sets.md) |
| The same for PA | paper proof | draft | [first lower bound](../results/unf/copying-jumps/UNF-reflection.md) |
| A lower bound at a supercompact cardinal | not claimed. A paper reduction gets it from a covering hypothesis that is not derived from UNF | the bound: open. The reduction: draft | [supercompact reduction](../results/unf/copying-jumps/UNF-supercompact.md) |
| A lower bound that matches the Vopěnka cardinal | not claimed | open | [Normal forms, section 5](../results/unf/copying-jumps/Normal-forms.md#5-strength-audit) |

PA also proves that UNF implies [RW](rw.md), and RW does not give UNF back over PA if PA with RW is consistent (paper proof: [two successive collapses, section 7](../results/unf/copying-jumps/UNF-squares.md#7-transfer-and-scope)). This is checked by a second reader (Claude, claude-opus-5-6; [summary of two reports](../reviews/2026-12-31-claude-unf-weak-vopenka-and-rw-summary.md)), assuming the published theorem of Jensen, Schimmerling, Schindler and Steel and the published Martin–Steel theorem. This uses the bound for infinitely many Woodin cardinals and the upper bound for RW.

"A proper class" means that such cardinals occur above every ordinal. "Weakly supercompact" is a property of small elementary embeddings between rank segments. With the Axiom of Choice it characterizes supercompact cardinals. The bounds above "essentially subtle" rest on one earlier step, the [small embeddings](../results/unf/copying-jumps/UNF-embeddings.md) read off from UNF. A mistake there would affect them all. That step itself is checked by a second reader (Claude, claude-opus-5-6; [summary of two reports](../reviews/2026-12-31-claude-unf-lower-small-embeddings-summary.md)). Of the bounds built on it, two are checked by a second reader: the one for strong and Woodin cardinals, and the one with the weak Vopěnka principle. The others stay drafts. The two-collapse argument does not use the core model argument.

## Variants

- [One infinite jump system](ji.md): a stronger statement about one countable system.
- [Blocks of copying jumps](bj.md): selected jumps only, with no condition on roots. No implication to or from UNF is claimed.
- [Deletion of indices](../results/unf/increasing-lists/README.md), called D in the notes: a shorter question about finite sets. Drafts argue that D implies UNF and that one Vopěnka cardinal gives D. Whether UNF implies D is **open**. A [separate note](../results/supercompact/increasing-lists-lower-bound/README.md) gives a lower bound for D at supercompact cardinals, checked by a second reader, assuming earlier drafts. That bound is not claimed for UNF.
- [Tables on a linear order, and other tables](../results/unf/table-variants/README.md).
- [Arbitrary marks](../results/unf/copying-jumps/Comparisons.md#1-the-finite-problem): the same copying laws with no condition on roots. Several lower-bound drafts already work for it.
- Greedy Words, studied in [the same series of notes](../results/unf/copying-jumps/Vopenka-greedy-words.md), is a different principle from the same source.

## Known problems and corrections

- **What uniqueness adds is not known.** The proposed lower bound uses the copying laws even with arbitrary marks. The extra strength of unique roots is unresolved ([section 5](../results/unf/copying-jumps/Normal-forms.md#5-strength-audit)).
- **Parts that are easy alone** (draft). Without products, a direct finite construction gives unique roots and the supply of jumps.
- **Only conditional or either-or results at supercompactness.** See [supercompact](../results/unf/copying-jumps/UNF-supercompact.md), [definably Jónsson](../results/unf/copying-jumps/UNF-definable-jonsson.md), [stationary](../results/unf/copying-jumps/UNF-stationary.md), [sequence atoms](../results/unf/copying-jumps/UNF-sequence-atoms.md) and [eventual equality](../results/unf/copying-jumps/UNF-eventual-equality.md).
- **Smallest example.** With four roots, the last root is at least 13, and the source gives an example that reaches 13. For tables on a linear order the [variants note](../results/unf/table-variants/README.md) gives 18.
- No refutation or retraction of UNF is recorded in the sources.

## Corrections by the second reader

- Status and bounds, opening: it said that no independent review is recorded. Three claims in the table have been read here.
- Table: the bounds stated in the note on small embeddings were missing. They are checked by a second reader.
- Table: the bound with the weak Vopěnka principle was missing.
- Table, supercompact row: the page called the bound conjectured. The source gives only a conditional reduction.
- Table, last row: the page called a matching bound conjectured. The source says that the gap is open.
- Status and bounds: the comparison with RW was missing.
