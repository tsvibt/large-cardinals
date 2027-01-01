# Report: Inner Moves, a finite principle at virtual rank-into-rank embeddings (reader c, the revised text)

Superseded in part by [Codex on local words](../2027-01-01-codex-local-words.md) on 2027-01-01. The compactness argument fails if preserved formulas may name the record being moved.

Superseded in one point by [report e on Inner Moves](review-e.md) on 2027-01-01: the coding leaves out a condition on recursive calls.

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [the note](../../results/laver/inner-moves/README.md) at commit b03643d36859 (git blob 50c01391b535). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6), for the first text and for the changes after reports a and b, in separate instances
reader: Anthropic Claude (claude-opus-5-6), a separate instance that wrote no part of the note and neither of the earlier reports. It formed its own view before it opened them
other vendor: no. The writer and all three readers are the same model, so they can share blind spots
claim: Over ZFC, Inner Moves (I), with or without its size bound, is equivalent to the consistency of T_ch, the theory of chains of every standard length of generic upward self-maps of initial segments of L (Theorem 3). With it Lemmas 1 to 3, the remark after Lemma 1, Propositions 1 and 2, and Theorems 1, 2, 4 and 5, which place I strictly above one virtually rank-into-rank cardinal and strictly below one ω-Erdős cardinal, if the theories are consistent.
verdict: holds as written

## Verdict for each part

| part | verdict |
|---|---|
| Lemma 1 and the remark after it, with its new proof | holds as written |
| Lemma 2, with the two changes | holds as written |
| Lemma 3, with the added reason in (a) | holds as written |
| Proposition 1 | holds as written |
| Theorem 1 | holds as written |
| Theorem 2, assuming the coding and facts 1 to 5 of "One request at a time" (OR) | holds as written |
| Theorem 3, on the same assumption | holds as written |
| Theorem 4, parts 1 and 2, on the same assumption | holds as written |
| Theorem 4, part 3, with the new display, assuming also Theorem 4.5(iii) of Dimopoulos, Gitman and Nielsen, the calibration of Partial Swaps, and for R Proposition C of OR | holds as written |
| Proposition 2 | holds as written |
| Theorem 5, assuming that ω-Erdős cardinals are inaccessible (Wilson), and for I the assumption of Theorem 2 | holds as written |
| Section 8 on weaker forms, and the remarks on prior work | not judged. The note marks them as expectations or as the result of one search |

## Checked: the changed passages

**The remark after Lemma 1.** A map from L_λ to L_λ in L[G] is the value of a name {(x,y,p) : p forces j(x) = y}. This is a constructible subset of L_λ, since λ is an infinite cardinal and the conditions are finite. So it is an element of L_ρ, and both extensions have the same maps. Elementarity of a map between sets and being upward are absolute. Each dense set that L_ρ knows is in L, so the same G serves for both. I tried λ = ω, singular λ, and ρ that is regular in L but not in V, and found no exception. For a limit cardinal μ of L, L_μ computes the successor of λ correctly, because a collapse of an ordinal α below μ appears before the successor cardinal of α. So "sees" means what the note says, also where L_μ fails Replacement.

Each use fits one of the two cases: L_(κ_(m+1)) in Theorem 4, part 1 (a limit cardinal by Lemma 2, perhaps singular); L_(κ_m) there and L_δ in Theorem 5 (regular in L); and L_(δ⁺) in Step 1 of Theorem 5, with δ⁺ computed in V.

**Lemma 2.** For λ ≤ ω every element of L_λ is definable, also when λ is finite, so nothing can move. For λ > ω the map fixes ω and everything below it, so κ > ω and κ is infinite. That is used in the next step. The function q has its pairs in L_(κ+ω), a set of size |κ|, so q is in L_(|κ|⁺), and |κ|⁺ ≤ λ because λ is a cardinal above κ. For a successor ordinal κ = ν+1 the argument runs with μ = 1 and the value ν, and it gives j(κ) = κ, as it should. The cases κ = μ⁺ and λ = μ⁺ are right. In the second, μ ≥ κ holds because κ is already known to be a cardinal.

**Lemma 3(a).** κ is a cardinal of V, hence of L_θ. Elementarity of j carries this to each κ_k, and a collapse in L of an ordinal below the cardinal θ would already lie in L_θ. So each κ_k is a cardinal of L. The case λ = θ and the case of singular θ do no harm. In (b), λ may be singular. The published definition allows it: I looked at it again, in an automated extract.

**Theorem 4, part 3.**

* *The map.* A_2 ∩ L_θ = A_1 ∩ L_θ because θ < κ_1. Its image under j is A_2 ∩ L_(j(θ)). The critical point is κ, κ goes to κ_1 > θ, and j(θ) < κ_2.
* *The collapse is enough.* The source L_θ becomes countable, and the targets lie in L_μ. So the tree of attempts is a set of L_(μ⁺)[G] and has a rank function there if it has no branch. As in Lemma 1, G is taken generic over the universe that holds j. All parameters are in the ground model, so homogeneity applies.
* *L_(μ⁺) decides.* A name is a subset of L_θ × L_μ × Col(ω,θ), hence of L_μ. And L_(μ⁺) is an element of L_λ because λ is a limit cardinal. L_λ needs no Replacement.
* *The pullbacks.* The first uses the parameters κ_1, κ_2, A_2, which are j(κ), j(κ_1), j(A_1). The second uses κ_1 and A_1, which are j(κ) and j(A), and the fixed points κ' and θ. The number μ stays regular at both steps.
* *The published condition.* Theorem 4.5(iii) asks, for every A ⊆ H_δ, for one κ' below δ that works for all regular θ between κ' and δ, with target H_μ of the ground model and κ' sent above θ. This is what the proof gives, with the extra information μ < κ.

## Checked: the rest

**Theorem 1.** I recomputed the places of the names (a_i < b_(i+2), also for i = n−3), the count of new letters, and the effect of the restriction to X_n. An index of (C, p, γ) is at least γ, because an ordinal β first appears in L_(β+1) and the enumeration lists L_β before it. So every member gets a letter that carries its map, and exactly one.

**Theorem 2.** I read sections 5, 6.2 and 6.3 of OR and asked at each use of D what it needs. The equality test needs that an input is earlier than the letter that names the map. The gadget for D-atoms needs D(x,y,y). The symmetry D(x,y,z) → D(x,z,y) is not used in the coding or in facts 1 to 5. In fact 6, the map belongs to the block of y and is the identity below that block, so it fixes all members of y at once. In 5.5, the regularity argument works for y on either side of β_(i+1). The family lies below β_(m+3), inside N. The relations are read at a level u that one further request adds. The step from L_η to L_λ uses g(η) > η and Collection in L_λ, which satisfies ZFC in N. None of this needs N to be well-founded.

**Theorem 3.** The step from a failed instance to an inconsistency uses only that a finite search with outcome "no" is provable. No soundness is assumed.

**Theorem 5.** The color of an even-sized set is below its first point because that point is closed under the coding. Three pairwise different truth values cannot exist. The map on the hull fixes δ because δ is a constant of the structure, and every ordinal of the hull from i_0 up to δ moves. Lemma 1 is applied to a set L_ρ in V, which is one of the two cases it covers. The next point of the chain is taken in W ∩ E_k, so the chain can go on.

**By program.** I read `check.py` and ran it. It gave the lines quoted in section 9, in 0.4 seconds. I wrote no program of my own.

## The remarks of reports a and b

I read them after the above.

| remark | closed by the present text? |
|---|---|
| a1: λ ≤ ω in Lemma 2 | yes |
| a2: q and L_κ in Lemma 2 | yes |
| a3, b3: "some forcing", and what μ is | yes |
| a4: why the κ_k are cardinals | yes |
| a5, b2: θ need not be regular | yes |
| b1: the remark after Lemma 1 had no proof | yes, for both of its uses |
| b4: infinite maps in Proposition 1 | yes |
| b5: the gadget for D-atoms was not tested by the script | yes. The test compares both directions |

## Not checked

* The proofs of the published results. I looked at the definition of a virtually rank-into-rank cardinal, at Definitions 4.1 to 4.3 and at Theorem 4.5 of Dimopoulos, Gitman and Nielsen in an automated extract of the web version, which paraphrased them. Wilson's definition and the inaccessibility of ω-Erdős cardinals I took from the definition page of this repository.
* The finite compilation behind section 6.2 of OR. I read it as stated there, for the change from swaps to upward maps.
* The calibration of Partial Swaps and Proposition C of OR.
* Whether the principle or the chains are known in the literature.

## Findings

Both are optional, and the verdict does not need them.

1. Place: section 3, Lemma 3(a), "Let j = π↾L_θ, which is elementary" and "j is the identity on L_κ".
   Problem: no reason is given for either.
   Repair: for an uncountable cardinal θ, L_θ is the constructible part of H_θ and is definable in it. And κ is an uncountable cardinal, so each element of L_κ is e(ξ) for some ξ < κ, and it is fixed because ξ is.
2. Place: section 9, item 1, first sentence.
   Problem: it says that nobody has read the revised text. This report is such a reading.
   Repair: a dated note in the note (added as section 11). A reading by the other vendor is still missing.

## What the result depends on

* [One request at a time](../../results/supercompact/one-request-deletion/README.md), sections 5, 6.2, 6.3 and the parts of 6.4 that are not proved again, and Proposition C: checked by a second reader, the same model. Proposition C has further assumptions, named there.
* [Partial swaps and virtually Woodin cardinals](../../results/woodin/partial-swaps/virtual.md), section 6: checked by a second reader, assuming published results. Used only in Theorem 4, part 3, and for "I implies Partial Swaps and R".
* Published: [Dimopoulos, Gitman and Nielsen](https://ar5iv.labs.arxiv.org/html/2109.06079) and [Wilson](https://arxiv.org/pdf/1807.02207).
