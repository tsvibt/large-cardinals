# Report: One request at a time: Deletion loses its strength, local greedy sets reach remarkable cardinals (reader a)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [results/supercompact/one-request-deletion/README.md](../../results/supercompact/one-request-deletion/README.md). The note was not yet committed when it was read. The branch stood at commit 32234a0a8ff2, and the SHA-256 of the note began with 03f245a310b6. Nothing here is peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate run that took no part in the note and did not see the report of reader b
other vendor: no. Writer and reader are the same model, so they can share blind spots.
claim: (1) One-Request Deletion holds for every n by a finite construction with primitive recursive bounds. (2) ZFC proves that Local Partial Swaps (R), R without its size bound, and the consistency of ZFC with at least r remarkable cardinals (one axiom for each standard r) are equivalent. For each n ≥ 3, ZFC with at least n−2 remarkable cardinals proves R for that n. (3) Over ZFC, Partial Swaps implies R. If ZFC + R is consistent, it does not prove Partial Swaps. ZFC + 0♯ proves R.
verdict: holds with repairs named

All three claims hold by the arguments given. I found no error in the proof of a theorem, proposition or lemma. The repairs concern one worked example that breaks the size bound, one sentence of the summary that says more than is proved, and a few missing side conditions.

## What was read

- The whole note and its script. I ran the script: it took 0.1 seconds and printed what section 10 of the note says.
- All of `virtual.md` and the 0♯ part of `destinations.md` in the Partial Swaps folder, the statement on the Partial Swaps page, the start of the Deletion page, and the definition page on virtually Woodin cardinals.
- An earlier report on `virtual.md` (reader a of 2026-12-31). I opened it before my own verdict was final. The coding was rebuilt from the note and not from that report.
- On the web: Lemma 2.1 and Theorem 3.4 of Dimopoulos, Gitman and Nielsen, *The virtual large cardinal hierarchy* (2021, arXiv 2109.06079), and Definition 1.1 and the remarks on Σ₂-reflecting cardinals in T. M. Wilson, *Weakly remarkable cardinals, Erdős cardinals, and the generic Vopěnka principle* (2018, arXiv 1807.02207). Both were read as extracts of the web version, not as full papers.

## Checked

**Theorem 1.** The recursion on x ends, because new letters are inserted only above k and the letters of a row are earlier than its name. The insertion place exists since the row is increasing. I checked the row law at the new letter, at the extended row and at all old letters. Later insertions keep the relative order, so answered requests stay answered.

**Propositions A and B.** In A, both constructions work on the natural numbers and survive the sampling. In B, the hull meets the next cardinal in an ordinal above the previous record, its collapse has height below b_i, and the finite parts of the inverse collapse have names below b_(j+1). The family is a set in L of the right size.

**Section 4.** In remark (i), a large L-regular level of the generic extension satisfies the hypotheses of the published lemma. In remark (ii), the collapse of the hull fixes all ordinals up to λ, so κ still goes above λ. In Lemma 1, the least failure is definable in V_μ because μ is a limit cardinal, and the smaller model computes E correctly. In Lemma 2, j(κ) lies below θ, so η is an allowed witness for the sentence that is pulled back. Neither proof is circular. Lemma 1 works in V and speaks about L, and only Lemma 2 needs V = L.

**Theorem 2.**

- The labels exist below every uncountable cardinal that holds the family, and a name swaps exactly two labels for each member.
- K on words with first letter u depends only on letters up to u. So a generic elementary map from L_λ to L_θ preserves K, with no named predicate.
- The family is defined in L from a forcing name, so it is in L. Two members may come from incompatible conditions, and the statement allows this.
- The families, which depend on both end points, are chosen after the records. This is harmless, because the alphabet already contains a name for every family.
- I checked the indices in rule 2 against the stages, the count q_(l+1), and that restriction to the last stage changes no tested item.
- The count of cardinals is right: i runs from 0 to n−3.

**The coding (section 6.2).** This is the step the note calls riskiest. I checked the gadgets by hand and then built one complete graph, which the note had not done.

- The graph codes C(x) ⇔ φ(x) and no y < x with C(y). Here φ(x) is the conjunction of a D-test and the order test x < y₀. It has eight transitions, one recursive call, and one call that lowers the first letter.
- On 12 random systems of matchings on 14 letters, I computed the greedy bit of 792 heads through the transitions. None was wrong.
- On 3000 pairs of heads, 933 of them allowed transitions, I compared the transition rule with the actual word tests. Suffix letters were bounded by the first letter of the earlier word. There was no mismatch.
- So the two new points, auxiliary letters taken from the target and calls to a smaller first letter, work in this case. I know of no reason why larger lists differ.

**Section 6.3.** Facts 1 to 6 follow as written, with least letters only for bounded formulas. Fact 6 uses one map that fixes all letters below b_i at the same time, which is right. Facts 5 and 6 do not depend on each other. The compactness step is sound: the coding instructions are fixed first, then one graph for the whole finite list, then the witnesses. The record constants do not occur in the preserved formulas.

**Section 6.4.** I checked every axiom. Replacement and Power Set compare level β_i with level f(β_i), and both use only equation (1) for a bounded formula. N_i is a rank of N_k.

**Section 6.5.** The collection of maps is a set of N, because its labels and values lie below one letter and N has Separation and Replacement for formulas with < and D. Requests give density. Each preserved relation has finitely many arguments, so one member covers them, also when a sequence has nonstandard finite length. The target-side relations are true, because the letters below f(β_m) form a transitive set of N that satisfies the finite theory χ. The remarks of section 4 are then used inside N. This gives r remarkable cardinals for m = r+1.

**Section 7.** A failed instance is refuted by a bounded computation, so consistency is enough and no soundness is assumed. The proof of Theorem 2 is uniform in n, as needed for a possibly nonstandard failing n. In Proposition C, the second incompleteness theorem is applied to ZFC + R correctly.

**Base theory.** ZFC suffices for every implication. Nothing is claimed over a weaker base.

## Not checked

- The proofs of the published results. I did not open the 0♯ proof beyond the repository's text. That proof and the calibration of Partial Swaps are used as earlier reports found them.
- The remark that one map for all requests gives 0♯. The note marks it as not used and not sourced.
- The literature search and the comparison with the Laver period statement.

## Findings

1. Place: section 2, "Example", and part 1 of `check.py`.
   Problem: the example is not a witness for R as stated. It has X₀ = {0,1}, while the paragraph "Size" demands |X₀| ≤ q₀ = 1. It is a witness only for the version without the size bound. The script does not test sizes.
   Repair: take X₀ = {1}. I ran the script's own test with this change, and it accepts, with the same 92 kept words. The bounds q₀ = 1, q₁ = 29 and q₂ = 16017 then hold. Add a size test to the script.
2. Place: Summary, last paragraph ("The new ingredient is locality. It lowers the strength from virtually Woodin to remarkable"), and the phrase on "the role of locality" in section 8.
   Problem: this is not proved. R differs from Partial Swaps in the number of intervals as well as in the words. The virtually Woodin calibration belongs to all interval counts together. For one interval with full words, `virtual.md` gives only the upper bound by one virtually Woodin cardinal and the lower bound Con(ZFC). So the drop cannot be credited to locality alone.
   Repair: say that one interval and local words together give remarkable cardinals, and that the exact strength of one interval with full words is open here.
3. Place: section 6.2, "Calls" and "Local recursions".
   Problem: a call that lowers the first letter to u′ has a target only if u′ is at least every tag and every copied data letter. If not, no such word exists, and the calling gate gets bit 1 for a wrong reason. The note states the condition for u but not for u′.
   Repair: guard each such call with the tests "u′ is at least all tags and all copied arguments". Compare levels only for u′ above the tags. Formulas with a smaller bound, such as φ^{<u} in the clause for active letters, are written with explicit bounds on the quantifiers and keep the large first letter. Nothing later changes.
4. Place: section 6.3, "One structure".
   Problem: the list of axiom schemes leaves out some facts that section 6.5 and the definition of f_q use: each letter swaps any letter with at most one other, and moved letters are earlier than the letter that moves them.
   Repair: add them. They are bounded statements and hold in every limit order.
5. Place: section 4, "Absoluteness".
   Problem: the cited lemma takes ZF without Power Set to include Collection, not only Replacement. The note does not say so.
   Repair: add the word. All models to which the note applies the lemma satisfy Collection.
6. Place: section 1, first paragraph.
   Problem: the description of a Deletion row fails in one case. For a = k the row y = k with S_k = {0,…,k−1} is allowed, and it sends k to k, not above k.
   Repair: except this case, or say "for a < k". The theorem speaks only of the new form, so it is not affected.

## What the result depends on

- [virtual.md](../../results/woodin/partial-swaps/virtual.md), for section 7: its three main claims are checked by a second reader, assuming published results.
- [destinations.md](../../results/woodin/partial-swaps/destinations.md), for the 0♯ bound: that claim is checked by a second reader, assuming published results. The rest of the file is draft.
- Theorems 1 to 4 need no other result of this repository. The coding is repeated in the note.

## Confidence

About 90 percent that Theorems 2 to 4 are proved by these arguments, and 99 percent for Theorem 1. The main remaining risk is the compressed coding of a long list of formulas in one graph. I tested one small graph and not a real list. This report changes no status line.
