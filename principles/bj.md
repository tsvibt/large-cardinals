# BJ: Blocks of Copying Jumps

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry BJ and the note `results/supercompact/exact-and-cover/Block-jumps.md`. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2026-12-31: 0 corrections.

The mathematics was written by OpenAI Codex (GPT model, version not stated) under the direction of Tsvi Benson-Tilsen. The source calls the principle "Blocks".

In short: a jump is an increasing map that throws its first moved point beyond its own domain. Jumps can copy one another. The question is whether a list of points can be pushed through arbitrarily many blocks of jumps, where each block starts at a point set by the block before.

## Finite statement

Quoted from [copying jumps in blocks, §1](../results/supercompact/exact-and-cover/Block-jumps.md#1-the-rule):

> Use the following finite partial algebra on a finite chain. Each label $f$ carries a strictly increasing map from the prefix ending at $A_f$ into the chain. Put $B_f=f(A_f)$. There is a first moved point $c_f$, and $f(c_f)>A_f$. Maps may have several labels.
>
> Exactly when $B_g<A_f$ there is a product $f*g$. Require
> $$
> (c,A,B)_{f*g}=f((c,A,B)_g),\qquad
> (f*g)(f(p))=f(g(p))\quad(p\le A_g).
> $$
> Use coordinatewise action on triples. Left multiplication is injective on its domain and fixes $g$ if $B_g<c_f$. Require left distributivity
> $$
> f*(g*l)=(f*g)*(f*l)
> \qquad(B_l<A_g,\ B_g<A_f).
> $$
>
> **Play a block.** Begin with an increasing list $S[0],\ldots,S[h]$ starting at the least point. Use a succession of designated jumps whose domains end strictly above the current list and all earlier designated endpoints. Each jump acts on the entire current list, replacing it by its image.
>
> 1. The first jump of block one starts moving at $S[0]$. For each subsequent block its first jump starts moving at **the domain endpoint of the preceding block's first jump**.
> 2. Complete a block with $h$ further jumps. For $r=1,\ldots,h$ start moving at entry $r$ of the then current list.
>
> **Question.** Can one play $h$ blocks for every $h\ge1$? Call this Blocks. There is an optional stronger rule, Cuts, in §3. The check is primitive recursive. For $h=1$ take $S=(0,1)$ on the chain through 9. Use the designated maps $(3,4,5)$ and $(0,1,2,3,7,8,9)$, both listed from input 0. The product of the second with the first has domain endpoint 2 and list $(3,7,8)$. No other products are required. The successive lists are $(3,4)$ and $(3,7)$.

## Definitions

- A **chain** is a finite ordered set. A **partial algebra** is a set with a product that is defined for some pairs only.
- **Coordinatewise action on triples** means that f is applied to each of the three numbers.
- [**UNF**](unf.md) is the project's principle of copying jumps with unique normal forms. See [its source note](../results/unf/copying-jumps/Normal-forms.md).
- κ is [**strongly compact**](../definitions/strongly-compact.md) if for every λ ≥ κ the family P_κ(λ) of subsets of λ of size below κ carries a fine κ-complete ultrafilter. **Fine** means that each element of λ belongs to almost every small set. κ is [**supercompact**](../definitions/supercompact.md) if these ultrafilters can also be taken **normal**: a function choosing a member of each small set is constant on a large family.
- A [**Vopěnka cardinal**](../definitions/vopenka.md), in the set-sized sense used here, is an inaccessible κ such that among any κ structures in V_κ in one fixed small language, some member embeds elementarily into a different member. See [Brooke-Taylor, Proposition 7](https://arxiv.org/pdf/1003.4707#page=4).
- **H₁(κ)** means that κ is supercompact. **H_(n+1)(κ)** asks for normal fine ultrafilters at κ, as large as desired, each sending the set of smaller cardinals with H_n to a set that has a member above the given bound. The exact form is in [§2 of the source](../results/supercompact/exact-and-cover/Block-jumps.md#2-a-sufficient-hypothesis-stated-in-terms-of-supercompactness-measures).

## Equivalent description

None in the sources.

## Origin

Kind of origin: **a variant of an earlier principle, for comparison.** BJ uses the copying jumps of UNF. It drops the demand for unique roots and asks only for selected jumps in a fixed order. It was written as an algebraic alternative to [Exact and Cover](ec.md), because it allows no arbitrary test. The model is a run of supercompactness embeddings, each taken inside the target of the one before.

## Status and bounds

| bound | kind | status | source |
|---|---|---|---|
| ZFC + "for every n there is a κ with H_n(κ)" suffices | paper proof | checked by a second reader (Claude, claude-opus-5-6): [summary of two reports](../reviews/2026-12-31-claude-bj-upper-vopenka-summary.md) | [source, §2](../results/supercompact/exact-and-cover/Block-jumps.md#2-a-sufficient-hypothesis-stated-in-terms-of-supercompactness-measures) |
| One Vopěnka cardinal suffices | paper proof, through the row above | checked by a second reader (Claude, claude-opus-5-6), assuming a published theorem of Hamkins: same summary | [source, end of §2](../results/supercompact/exact-and-cover/Block-jumps.md#2-a-sufficient-hypothesis-stated-in-terms-of-supercompactness-measures) |
| One supercompact cardinal suffices | not claimed | open | [source, decision in §3](../results/supercompact/exact-and-cover/Block-jumps.md#3-cuts-and-the-link-to-the-lower-bound-project) |
| Any lower bound | none | open. A route through the lower-bound proof for UNF is proposed for the variant Cuts, and not carried out. | [source, §3](../results/supercompact/exact-and-cover/Block-jumps.md#3-cuts-and-the-link-to-the-lower-bound-project) |
| Lean | none | none | |

## Variants

- **Cuts** is stronger. It also asks for shortened copies of certain jumps. The same upper bounds apply (draft, [§3](../results/supercompact/exact-and-cover/Block-jumps.md#3-cuts-and-the-link-to-the-lower-bound-project)).
- **Without products** the question has a direct finite construction (same source, §1).
- UNF: neither Blocks nor Cuts is claimed to imply it.

## Known problems, refutations, retractions

- **The strength is unknown from below.** [Strength, §7](../results/supercompact/exact-and-cover/Strength.md#other-comparisons) warns against giving BJ the lower bound of the Exact and Cover family.
- **The upper bound is higher than hoped.** A supercompact embedding puts its own critical image on the wrong side of the domain. The source names this as the main obstacle.
- The source asks for a review of its paper argument. Two readers of one vendor have now read the upper bounds for BJ and found no error and no gap ([summary of two reports](../reviews/2026-12-31-claude-bj-upper-vopenka-summary.md)). Nobody here has read the part on Cuts.
- No refutation or retraction was found.
