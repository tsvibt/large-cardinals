# Report: Inner Moves, a finite principle at virtual rank-into-rank embeddings

Superseded in part by [Codex on local words](../2027-01-01-codex-local-words.md) on 2027-01-01. The compactness argument fails if preserved formulas may name the record being moved.

Superseded in one point by [report e on Inner Moves](review-e.md) on 2027-01-01: the coding leaves out a condition on recursive calls.

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/laver/inner-moves/README.md`, read before its first commit (git blob 8768c9c3078b; the repository was at commit b7fa58444321). Not peer reviewed.

writer: Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), in a separate job that took no part in the writing and did not see the other report
other vendor: no; the reader is the same model as the writer, so the two are not independent
claim: Over ZFC, Inner Moves (I) is equivalent to the consistency of T_ch, the theory of arbitrarily long finite chains of upward virtual embeddings of initial segments of L. With it: Lemmas 1 to 3, Propositions 1 and 2, and Theorems 1 to 5 (the comparison with one virtually rank-into-rank cardinal, with Partial Swaps and R, and with one ω-Erdős cardinal).
verdict: holds as written

The verdict assumes what the note assumes: the bounded coding and facts 1 to 5 of "One request at a time" (OR), and, for Theorem 4 part 3 only, the calibration of Partial Swaps, OR's Proposition C and a published theorem on virtually Woodin cardinals. The five findings below are small additions. None of them is needed for the verdict.

## Checked

**The principle.** The neighbor relation, the greedy rule and rule 2 were read with attention to stage indices. Every tested word lies over X_{n-1}, and its image lies in X_n by rule 1. All searches have bounded size, so I is Π⁰₁. The example was recomputed with separate code: the greedy set has the stated form and 232 words, and with the other F the word (2,1) is kept while (5,3) is not.

**Proposition 1.** Both constructions satisfy all remaining rules, also after restriction to a finite set. In the second one, a request is answered by the member itself, whose value at the requested letter enters one stage later.

**Lemma 1.** The tree lies in L_ρ[G]. Without Power Set but with Collection it still has a rank function when it has no branch. A branch is exactly a κ-upward elementary map. Homogeneity applies because the statement has only ground-model parameters.

**Lemma 2.** All three cases were checked, and also λ finite, λ = ω and λ = ω₁ of L (finding 1).

**Lemma 3.** The published definition asks only that θ be a cardinal above κ, not a regular one. This matters in part (b), since λ may be singular in L. Part (b) is right for that definition. In part (a) the critical sequence stays below θ, and its supremum is closed under the map.

**Theorem 1.** Checked: the index arithmetic for names (one letter per member, all below μ⁺); that the last block [b_{n-3}, b_{n-2}) is covered by a chain of length n−2; that a_i < b_{i+2}, also for i = n−3, where b_{n-1} is the successor cardinal of b_{n-2}; that each new letter at stage l+1 is below b_{l+1}; the size count; and that restriction to X_n changes nothing that is tested. Preservation needs only that one condition forces the finite map into the generic embedding.

**Theorem 2, the coding.** I went through section 6.2 of OR and asked what it uses about D. It uses the equality test U, the truth of D(x,y,y), and the order of words. It does not use that a swap is symmetric, nor that a letter has one partner. So the coding carries over to upward maps. A separate brute-force test of the gadget "D(x,y,z) or the link" on 25 random systems of upward maps on 14 letters gave no mismatch in 1875 cases.

**Theorem 2, the set theory.** Fact 2 and fact 6 were rechecked with i-maps. In fact 6 the map is taken for the block that contains y, which may be far above b_i. It fixes everything below that block, hence all members of y, and it moves y. This works because consecutive blocks cover the order from b_0 on and the records are cofinal. Facts 1, 3, 4 and 5 use maps only through fact 2. The axioms used in the compactness step are bounded, so they survive the cut to letters below some β_k, and one list of formulas can serve finitely many demands at once. Each axiom of ZFC in N_i was checked, and the identification of N_i with a rank of N_k.

**Theorem 2, the forcing.** Regularity of λ holds in both cases, y below β_{i+1} and y at or above it. The level u with G(u) can be added to any member by one request, so the relations are read correctly on both sides. The family is a set of N, since its name is below β_{m+3}. The generic map is total, upward and well defined on L_λ. The induction from Δ₀ formulas to all formulas is the usual argument for a cofinal map. It is cofinal here because g(η) > η. It uses Collection in L_λ, which holds because λ is inaccessible in N. It stays correct when N has nonstandard natural numbers, because the induction is done inside N[g].

**Theorem 3.** The two directions do not become circular. A failure of I at one (n,d,F) is provable in arithmetic, and the theory T_{n-2} proves I(n).

**Theorem 4.** Part 1: the reflection replaces κ_{m+1} and κ_m by κ_m and some λ below it, and the other links of the chain are kept. Part 2 is the second incompleteness theorem. Part 3: both pullbacks along j were written out with their parameters (κ₁, κ₂, A₂ and then κ₁, A₁), which are images under j of (κ, κ₁, A₁) and (κ, A).

**Proposition 2.** The closure points form a closed unbounded set because δ is regular and a strong limit in L. Each finite part of the new generic map is a member of the old family, so truth in L_δ is preserved.

**Theorem 5.** The coloring is regressive. Three pairwise different truth values are impossible, so the color is 0 for even sizes. The shift map is well defined, fixes δ, and moves every ordinal of the hull in [i_0, δ). The collapse keeps i_0. Step 2 needs the set W to meet every closed unbounded set, and Step 1 proves this.

**Script.** `check.py` was read and rerun. It took 0.4 seconds and printed the lines quoted in the note. As the note says, it does not test the principle.

**Citations.** Looked up in automated extracts of the web versions: the definition of a virtually rank-into-rank cardinal, Theorem 4.5(iii) and Theorem 5.2 of Dimopoulos, Gitman and Nielsen, and Wilson's definition of an ω-Erdős cardinal with the sentence that it is inaccessible. They say what the note uses.

## Not checked

* The proofs of the cited published theorems.
* The full finite compilation behind OR's section 6.2. I read it as stated there and checked the change from swaps to upward maps. It is checked by a second reader, the same model.
* The calibration of Partial Swaps and OR's Proposition C, used in Theorem 4 part 3 and for "I implies R". Taken from this repository with their status.
* The remarks marked in the note as expectations: section 8 on blocks with gaps and on fixed letters, and the claims on prior work.

## Findings

All are optional.

1. Place: section 3, Lemma 2, first lines.
   Problem: "j fixes ω" assumes λ > ω, which is not said.
   Repair: add that for λ ≤ ω every set in L_λ is definable in it, or L_λ is finite, so an elementary map is the identity and no κ < λ can move.
2. Place: section 3, Lemma 2, "q is a subset of L_κ".
   Problem: this needs κ to be a limit ordinal. The case of a successor ordinal is not excluded at that point.
   Repair: say "q is a subset of L_{κ+ω}", which gives the same conclusion, or note that a successor κ = ν+1 is fixed because ν is.
3. Place: section 6, Theorem 4 part 3, "some forcing adds", read in L_λ.
   Problem: λ may be a singular limit cardinal, so L_λ need not satisfy Replacement. A general quantifier over forcings is heavier than needed.
   Repair: say "Col(ω,θ) adds". The tree of Lemma 1 then decides the statement in L_{μ⁺}, or in L_{θ⁺} if that is larger, and L_λ contains both.
4. Place: section 3, Lemma 3(a), "All κ_k are cardinals in L_θ".
   Problem: no reason is given.
   Repair: κ is a cardinal by the definition, and the others are its images under elementary maps.
5. Place: section 3, Lemma 3(b).
   Problem: the reader may wonder whether the definition wants θ regular, since λ may be singular.
   Repair: say that the published definition asks only for a cardinal θ > κ.

## What the result depends on

* [One request at a time](../../results/supercompact/one-request-deletion/README.md), sections 5, 6.2 and 6.3, and Proposition C: checked by a second reader, under the assumptions named there.
* [Partial swaps and virtually Woodin cardinals](../../results/woodin/partial-swaps/virtual.md), section 6: checked by a second reader, assuming published results. Used only in Theorem 4 part 3.
* Published: Dimopoulos, Gitman and Nielsen (definition and Theorem 4.5(iii)); Wilson (definition and inaccessibility of ω-Erdős cardinals).
