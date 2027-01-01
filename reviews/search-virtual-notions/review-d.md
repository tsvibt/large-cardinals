# Report: Inner Moves, a finite principle at virtual rank-into-rank embeddings (adversarial reading)

Superseded in part by [Codex on local words](../2027-01-01-codex-local-words.md) on 2027-01-01. The compactness argument fails if preserved formulas may name the record being moved.

Superseded in one point by [report e on Inner Moves](review-e.md) on 2027-01-01: the coding leaves out a condition on recursive calls.

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/laver/inner-moves/README.md](../../results/laver/inner-moves/README.md) at commit f3f83c37e7f5. Not peer reviewed. This is an adversarial reading in limited time (minutes, not hours): its only aim was to break the claim.

writer: Anthropic Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), a fresh instance that wrote neither the note nor the earlier reports
other vendor: no. The reader is the same model as the writer, so this is not an independent reading
claim: Over ZFC, Inner Moves (I) is equivalent to the consistency of all T_m together, where T_m is ZFC with a chain of m generic upward elementary maps of initial segments of L. T_1 is equiconsistent with one virtually rank-into-rank cardinal, T_(m+1) proves Con(T_m), I implies Partial Swaps and R, ZFC with Partial Swaps (if consistent) does not prove I, and ZFC with one ω-Erdős cardinal proves Con(ZFC + I).
verdict: holds as written

I read the whole note, and sections 4 to 7 of [One request at a time](../../results/supercompact/one-request-deletion/README.md), whose coding and facts 1 to 5 it uses. The published theorems were taken as the notes quote them.

**I could not break it.** I tried the coding with one-sided maps, the facts about sets that now rest on upward maps, the step from a family of finite maps to one elementary map of L_λ, the quantifier over m in the equivalence, the indices of blocks and stages, and the two reflection arguments. Before that I had seen the summary of the earlier reports and the note's own list of changes, so this view was not formed blind. Of the reports themselves I read only the findings of report c, at the end.

## Checked

Weakest steps first.

1. **Coding with upward maps (5.2).** The older coding used swaps, where D(x,y,z) is symmetric in y and z. Here it is not. The equality test survives: for distinct letters D(x,y,z) gives y < x and D(y,x,z) gives x < y. In "D(x,y,z') and (z' = z or the link)" the choice z' = y works because D(x,y,y) is true by the equality clause, so symmetry is never used. A false atom cannot pass when the link fails, since then z' = z. All auxiliary letters are tags or target letters, so the target is still a word with its first letter largest. Transitions between heads and lowered first letters do not mention the kind of map.
2. **Domain of formula (1).** The word for a formula at level u uses u, the arguments and tags only. Auxiliary letters belong to possible neighbors and not to the tested word, so they need not be covered. The tags are below the block and fixed.
3. **Facts 2 and 6 (5.3).** In fact 6 the escaping letter y may lie in a later block k ≥ i. The map of block k is the identity on everything below b_k, so it fixes all possible members of y at once and moves y. This needs the blocks to cover every letter from b_i on, which cofinal records give. I found no use of a map that sends a block past its end.
4. **ZFC in N_i (5.4).** Replacement and Power Set need f(β_i) > β_i for a map of block i, and that is supplied. Uniqueness of values is a bounded statement and moves with (1). Infinity needs i ≥ 1, as stated.
5. **Regularity of λ (5.5).** The cofinal function y is below β_(i+2), so one map of block i+1 covers both β_(i+1) and y. If y is below β_(i+1) it is fixed, and the contradiction is the same. The pairs in y have letters below β_(i+1), so they are fixed and remain in f(y).
6. **True meaning of the relations.** The levels u with G(u) are cofinal in the block by reflection for a finite χ. The member is extended to cover u first, and f(u) stays below β_(i+1). Both levels are transitive sets of N that satisfy χ, so absoluteness is used inside N and N may be ill-founded.
7. **From L_η → L_g(η) to L_λ → L_λ.** In the induction the witness x lies in h(L_η) because g(η) > η. Collection in L_λ turns the bounded quantifier over a Π_k formula into a Σ_k formula with the same parameters, uniformly, so the equivalence also holds at the images. L_λ satisfies ZFC because λ is inaccessible in N. The induction takes place inside the extension of N, where L_λ is a set, so nonstandard formulas do no harm.
8. **The family is a set of N.** The name is below β_(i+3) ≤ β_(m+3), and N is N_(m+4). Density needs only the one-request axiom, and a finite set of inputs is covered by one member of the filter.
9. **Count.** The ordinals o(β_1), ..., o(β_(m+1)) give m links with 1 ≤ i ≤ m. In Theorem 1 the blocks i = 0, ..., n-3 need κ_0, ..., κ_(n-2), a chain of length n-2. The name a_i is below b_(i+2), also for i = n-3, where b_(n-1) is the successor cardinal. Requests begin at stage i+2 in both the rule and the construction.
10. **Theorem 3, soundness or consistency.** From the failure of I(n) only the provability of a true bounded statement is used, with n and m ranging over the natural numbers of the ambient universe. No soundness of T_m is needed. Compactness gives one model for each m, and a proof from the union uses one T_m.
11. **Theorem 1.** Names exist at the stated places, members of the family are upward and finite, K is computed correctly in L_λ, preservation holds for finite parts forced by one condition, and the restriction to X_n changes no tested value. The size bound has room for each of the five items.
12. **Lemmas 1 to 3.** Checked with λ ≤ ω, κ a successor, λ a successor cardinal and θ singular. The remark after Lemma 1 is enough for each place that reads Λ in a smaller L_ρ.
13. **Theorem 4.** Part 1: κ_m itself witnesses the statement below j(κ_m), and the pullback has all parameters fixed or in the range of j. Part 2 uses only Lemma 3(b) and the second incompleteness theorem. Part 3: A_1 ∩ L_κ = A and A_2 ∩ L_(κ_1) = A_1, so the two pullbacks carry the right predicates, and the quoted condition asks for exactly what is obtained.
14. **Proposition 2 and Theorem 5.** The homogeneous color for even sizes must be 0, since one formula with fixed parameters cannot take three pairwise different truth values. The shift map is well defined, moves every ordinal of the hull in [i_0, δ), and survives the collapse. Step 1 gives a point of W in every closed unbounded set, so Step 2 can go on.
15. **Proposition 1 and the example.** Both constructions were followed by hand. I ran the note's script, with the printed output as stated, and checked the example with a short separate program: 232 kept words, K as described, no rule on greed, images or preservation violated. With F = {(1,2,3)} members 10 and 11 both fail to preserve (2,1). The separate program did not recheck requests or sizes. It also confirmed the equality gadget by a full search on 7 letters with one pair of tags.

## Not checked

- The published theorems: Theorem 4.5(iii) and Proposition 4.4 of Dimopoulos, Gitman and Nielsen, the published definition of a virtually rank-into-rank cardinal, and the inaccessibility of ω-Erdős cardinals. I compared what is supplied with the statements as quoted in this repository. I did not open the papers.
- The equivalence of Partial Swaps with virtually Woodin cardinals. I read only section 6 of [its note](../../results/woodin/partial-swaps/virtual.md), not the proof.
- The coding was read as prose. No full graph F was compiled and run for a real formula, here or in the note. This is where an undetected slip would be most likely, but I have no specific suspicion.
- The two companion notes on fixed letters and on fixed n, remarks marked as expectations, and priority.

## Findings

No error, gap or needed repair. No step is left under suspicion. One optional remark:

1. Place: section 9, item 1, and section 10, first paragraph.
   Problem: these sentences still say that the revised text has had no reading. Section 11 already says that they are out of date.
   Repair: none needed for the mathematics.

## What the result depends on

- [One request at a time](../../results/supercompact/one-request-deletion/README.md), section 6.2, facts 1 to 5 of section 6.3, and Proposition C: checked by a second reader, the last one assuming published results.
- [Partial swaps and virtually Woodin cardinals](../../results/woodin/partial-swaps/virtual.md), section 6: checked by a second reader, assuming published results. Used only for the comparison with Partial Swaps and R.
- The published results listed under "Not checked". The equivalence of I with the consistency of all T_m uses none of them.
