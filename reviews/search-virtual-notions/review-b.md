# Report: Inner Moves, a finite principle at virtual rank-into-rank embeddings (reader b)

Superseded in part by [Codex on local words](../2027-01-01-codex-local-words.md) on 2027-01-01. The compactness argument fails if preserved formulas may name the record being moved.

Superseded in one point by [report e on Inner Moves](review-e.md) on 2027-01-01: the coding leaves out a condition on recursive calls.

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from [the note](../../results/laver/inner-moves/README.md). The note was not yet committed. The text read has SHA-256 beginning `4466f8a9d4da`, the script `a76246b9028b`, in a working copy at commit b7fa58444321. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b, a separate job that took no part in the work
other vendor: no; writer and reader are the same model, so this is not an independent reading
claim: Over ZFC, Inner Moves (I), with or without its size bound, is equivalent to Con(T_ch), the consistency of chains of every standard length m of generic upward self-maps of L-ranks. A chain of length 1 is equiconsistent with one virtually rank-into-rank cardinal. T_(m+1) proves Con(T_m). One virtually rank-into-rank cardinal proves Con(ZFC + Partial Swaps). I implies Partial Swaps and R. ZFC with one ω-Erdős cardinal proves Con(ZFC + I).
verdict: holds as written

I tried to break each lemma and did not succeed. The findings below are small clarifications. No statement or proof has to change. The verdict assumes the parts of other notes and the published results listed at the end. Another report in this folder existed when I wrote this one. I did not open it.

## Checked

**The principle (section 1).** I tested the edges of the index ranges. A name for block i lies in X_(i+2), and i+2 ≤ n−1, so it is among the tested letters. For i = n−3 the one-request rule is empty. This agrees with the example, where letter 20 receives no request. f_q^+ is increasing, because the outputs of f_q are at least b_i. The bounded search is correctly stated, so I is Π⁰₁.

**The example.** I ran check.py. It printed the lines quoted in the note. I also wrote a separate checker from the text of the rules, without using the code of check.py. It confirms the example with n = 4, d = 2, the named letters 16 and 20, and the greedy set exactly as described, 232 words. With F = {(1,2,3)} the word (2,1) is kept and (5,3) is rejected, as stated.

**Proposition 1.** Both constructions are right. I also ran them in my own code. For "no requests": 60 random choices of F with d = 2 or 3 and n = 3, 4, 5. For "no preservation": 25 random choices with d = 2, with blocks of 9 letters in place of ω. All remaining rules held each time. In the second construction the size rule held too.

**Lemma 1.** The tree lies in L_ρ[G]. A rank function for it would exist there, by Replacement, and would exclude a branch in any outer universe. Homogeneity gives the statement for all conditions. The case ρ = Ord and the case of a set L_ρ are both covered.

**Lemma 2.** I looked for small exceptions. λ = ω is impossible, because finite ordinals are fixed. A successor ordinal κ is excluded by the cofinal map from 1. The sequence q is in L_λ because λ is a cardinal above κ. The case λ = μ⁺ gives a definable fixed point μ ≥ κ.

**Lemma 3.** In (a), every κ_k is below θ, and it is a cardinal of L because θ is one. The case λ = θ causes no trouble. In (b), only an uncountable cardinal λ with L_λ = H_λ is needed. The definition in the cited paper asks for a cardinal θ > κ and a generic elementary map H_θ → H_θ with critical point κ. I looked at it through a tool that extracts passages.

**Theorem 1.**

* *Labels.* The index of (C, p, γ) is at least γ, and this is at least every letter of p. So the label carries p. The map of a name is increasing and upward, and it has exactly one input for each member.
* *Places of the names.* a_i < λ⁺ ≤ b_(i+2) holds when b_(i+2) is the next limit cardinal of the chain, and also in the last case, b_(n−1) = b_(n−2)⁺.
* *Sizes.* I recounted the five items. They add at most q_l² + d·q_l^d + 2 + (n−2)·q_l² + 1 letters, which is within q_(l+1) − q_l for every n and d.
* *Restriction.* Every test concerns letters of X_(n−1), and the values of their maps are in A. So restriction changes no tested fact.

**Section 5.1.** The passage to standard stages is right. Rule 2 for nonstandard n gives each property for a fixed standard i, and answers to requests from a standard stage come one standard stage later.

**Section 5.2, the coding with upward maps.** I read section 6.2 of the earlier note again with this D.

* The equality test uses only that an input is earlier than the letter naming the map. I checked it for all triples in 12 random systems of 15 letters.
* The atom gadget uses only that D(x,y,y) is true. check.py does not test this gadget. I tested it in full, with all five tag pairs: "D(x,y,z) or g = h" was expressed correctly in 19,200 random cases, in both directions.
* The symmetry D(x,y,z) → D(x,z,y), which held for matchings and fails here, is listed among the basic facts of the earlier note. I searched its coding and facts 1 to 5 for a use of it and found none.

**Section 5.3.** Facts 1, 3, 4 and 5 use no map except through fact 2. In fact 2 the letters x and y are below b_i, so they are fixed, and the letter b_i gets a second copy. In fact 6 the formula is read at level y, and y may lie in any later block. The k-map is the identity on all letters below b_k, so all x < v can be used at once. The axioms of "One structure" have only bounded inner quantifiers and survive the cut. They mention facts about E and not its clause, so a growing list of instructions does no harm in the compactness step.

**Section 5.4.** I redid Replacement and Power Set. In both, a letter at or above β_i appears below f(β_i), and uniqueness or fact 6 excludes it. Separation uses fact 5 at i+1 and then fact 6.

**Section 5.5.**

* *λ is inaccessible.* The values of the cofinal function, and the pairs that code it, lie below β_(i+1). So they are fixed, and the image function has the same values. This contradicts cofinality in o(f(c)).
* *True meaning.* One further request covers a letter u with G(u). Then both N_(<u) and its copy are transitive sets that satisfy χ. Such u are cofinal in the block by reflection.
* *The forcing.* The family is named below β_(i+3), and i+3 ≤ m+3, so the collection of maps is a set of N. Density is the one-request rule.
* *From L_η to L_λ.* The induction on k is right. Σ_k-Collection in L_λ is available because λ is inaccessible in N. The step g(η) > η is used exactly where the note says.

**Theorem 3.** Compactness of proofs and the provability of a failed bounded search are used correctly. No soundness is assumed.

**Theorem 4.** Part 1: κ_(m+1) is a limit cardinal of L, so L_(κ_(m+1)) sees Λ(κ_(m−1), κ_m), and the reflected chain has length m and lies in the ZFC model L_(κ_m). Part 2 is a correct use of the second incompleteness theorem. Part 3: I checked that j carries A_2 ∩ L_θ to A_2 ∩ L_(j(θ)), and that the two pullbacks have the right parameters. The first lowers κ' below κ. The second lowers μ below κ. The result is stronger than item (iii) of the cited Theorem 4.5, which puts no bound on μ.

**Proposition 2 and Theorem 5.** The closure set in Proposition 2 is closed and unbounded in L, and so also in V. In Step 1, three pairwise different truth values are impossible, so the color is 0. Parameters below the first point of both sets are allowed, which is what the map on the hull needs. The hull below i_(k+1) contains all of the earlier values, so every ordinal of the hull from i_0 on moves up. The chain in Step 2 never leaves W. The definition and the inaccessibility of ω-Erdős cardinals agree with Wilson's paper, seen through the same kind of extract.

## Not checked

* The proofs of the published results: Theorem 4.5 of Dimopoulos, Gitman and Nielsen, and Wilson's statement that ω-Erdős cardinals are inaccessible. I saw the statements only as extracts.
* The equivalence of Partial Swaps with virtually Woodin cardinals, and Proposition C of the earlier note. I took both from the repository.
* The remarks marked in the note as expectations (blocks with gaps, fixed letters allowed) and its remark on prior work.
* No program tests I itself beyond the one example.

## Findings

None of these is a gap. They are optional. I did not edit the note, so its status line is unchanged.

1. Place: section 3, the remark after Lemma 1.
   Problem: it is used in Theorem 4, parts 1 and 3, and in the conclusion of Theorem 5, and it has no proof. Step 1 of Theorem 5 uses a slightly different fact: truth of Λ(i_0, δ) in L_(δ⁺), with δ⁺ computed in V, implies its truth.
   Repair: add one line. If G is generic over L for the collapse of λ, every subset of L_λ in L[G] has a name in L_(λ⁺). Being elementary and upward is absolute. So L_ρ and L agree on Λ(κ, λ) for every L-cardinal ρ > λ for which L_ρ satisfies ZF without Power Set.
2. Place: Lemma 3(b).
   Problem: λ may be singular in L. The cited definition asks only for a cardinal θ, so the proof is right. The same paper has a convention that θ is regular for some other notions.
   Repair: say in the note that θ is not required to be regular. If it were, (b) would need another argument.
3. Place: Theorem 4, part 3, the displayed statement.
   Problem: "there is μ < κ_2" does not say what μ is.
   Repair: write "a regular cardinal μ". This is true of j(θ).
4. Place: Proposition 1, second part, and the definition of upward maps in section 1.
   Problem: an upward map is defined as finite, but the maps x ↦ x+1 on a whole block are infinite before the restriction.
   Repair: say "infinite for now", as in section 4.
5. Place: section 9, item 7, and check.py, part 2.
   Problem: the script tests the gadget for two equalities and not the gadget for D-atoms, which is the one place where the change from swaps to upward maps matters.
   Repair: add that test. My own test found no error.

## What the result depends on

* [One request at a time](../../results/supercompact/one-request-deletion/README.md): sections 5, 6.2 and 6.3 (facts 1 to 5), section 6.4 for the axioms not proved again, and Proposition C. Status there: checked by a second reader, the same model. Proposition C has further assumptions named there.
* [Partial swaps and virtually Woodin cardinals](../../results/woodin/partial-swaps/virtual.md), section 6, for Theorem 4, part 3, and for "I implies Partial Swaps". Status there: checked by a second reader, assuming published results.
* Published: [Dimopoulos, Gitman and Nielsen](https://ar5iv.labs.arxiv.org/html/2109.06079) and [Wilson](https://arxiv.org/pdf/1807.02207).
