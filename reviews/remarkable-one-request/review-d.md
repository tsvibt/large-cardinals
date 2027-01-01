# Report: One request at a time, the lower bound of Local Partial Swaps (reader d, the repaired paragraph)

Superseded in part by [Codex on local words](../2027-01-01-codex-local-words.md) on 2027-01-01. The compactness argument fails if preserved formulas may name the record being moved.

Superseded in one point by [report e on Inner Moves](../search-virtual-notions/review-e.md) on 2027-01-01: the coding leaves out a condition on recursive calls.

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [the note](../../results/supercompact/one-request-deletion/README.md) at commit be9a0c8f9da8 (SHA-256 beginning aa7143329cd9). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6), for the first text and for both sets of repairs, in separate jobs
reader: Anthropic Claude (claude-opus-5-6), a separate job that wrote no part of the note and no earlier report. It formed its own view before it opened the earlier reports
other vendor: no. The writer and all four readers are the same model, so they can share blind spots
claim: (1) Theorem 3: ZFC proves that Local Partial Swaps without its size bound (R⁻) implies, for every r, the consistency of ZFC with at least r remarkable cardinals. (2) Theorem 4: ZFC proves that R, R⁻ and the consistency of ZFC with at least r remarkable cardinals (one axiom for each standard r) are equivalent.
verdict: holds as written

## Verdict for each part

| part | verdict |
|---|---|
| The paragraph "One structure" of section 6.3, with both repairs of section 12 | holds as written |
| Theorem 3, the whole of section 6, assuming the absoluteness lemma cited in section 4 | holds as written |
| Theorem 4, assuming also the published results used for Theorem 2 | holds as written |
| The other parts of the note | not judged again. Report c stands |

There are three remarks on wording under "Findings". Each is a consequence of what the text already says. None adds an axiom, changes a step, or is needed to repair one.

## Checked

**"One structure", the axioms.** I went through every scheme with three questions.

- *Does it hold in some limit order of 6.1?* Yes. For a finite set of axioms one first collects the instructions that occur in its instances of fact 5. These define activity and membership. Then one takes one graph for all formulas that occur, and then the witnesses. The clause that defines activity depends on the list of instructions. It is rightly not an axiom, and nothing later uses it. The index shift h depends only on the number of records not above the tags.
- *Does it survive the cut to the letters below some β_k?* Yes. Each scheme can be written as a universal statement whose inner quantifiers are bounded by its variables or by some β_k. For extensionality this uses that members are earlier. For fact 6 the inner quantifier runs over letters below y. For the families everything lies below the letter a < β_{j+2}, because a moved letter is earlier than the letter that moves it, and a partner is a moved letter. Each β_k is itself kept.
- *Is a needed fact missing?* I listed every fact that sections 6.4 and 6.5 use and matched it with an axiom. I found none missing. The axiom added in section 12, that members are active, is what makes N_i transitive in N_k and gives Extensionality. The facts on D make s_q a well-defined exchange of pairs, with values below q.

**6.1 and 6.2.** The greedy equation holds for all words over the limit order, in both directions. The bit of a head does not depend on the suffix. This needs no induction along the order, so an order that is not well-founded does no harm. I derived the disjunction gadget and the chain of links again in both directions. I also checked that all auxiliary letters can be taken at most the first letter of the target. The proof that local recursions agree at all levels uses a least bad stage of a bounded formula and one guarded call whose guard is true.

**6.3, facts 1 to 6.** All follow. I looked for a hidden use of unbounded quantifiers and for a circle between facts 2, 3 and 4, and found neither. In the definition of activity every reference is to an earlier stage, since u < α is required and the comparison is with earlier active letters. Distinct active letters have distinct members in all three cases (both reserved, one reserved, none reserved).

**6.4.** I checked each axiom of ZFC for N_i. Separation uses fact 5 at i+1 and then fact 6. This is available for every i, since there are infinitely many β_k. Replacement and Power Set apply (1) at u = β_i with a map that covers β_i, and only to bounded formulas with parameters below β_i, which are fixed.

**6.5.** The maps form a set of N, because all labels and values lie below a < β_{m+2}. The restriction to maps that cover β_m and the letter of λ is closed under answers to requests, and it is not empty. Different maps may send β_m to different places. The target relations are absolute between transitive sets of N that satisfy χ, so this does no harm. I checked elementarity, the critical point, κ going above λ, and the count m = r+1. Remark (i) and Lemma 2 of section 4 are applied inside N and inside its constructible part. I read both again and they hold. The absoluteness lemma has a short proof, which I also went through: a tree of finite attempts that is well-founded in P would have a rank function in P. Here Collection is used.

**Theorem 4.** Theorem 3 is uniform in r, so compactness of proofs gives the consistency of the whole theory. In the other direction a failing instance is a finished finite search. It is provable, and Theorem 2 is one theorem about all n, so a nonstandard n does no harm. R implies R⁻ because R only adds a demand.

**By program.** The script of the note ran in 0.1 seconds with the output stated in section 10. I also wrote a small program of my own for the definitions of 6.3, on the natural numbers with random matchings on the letters below 130 and seven instructions, one of them using D. In eight runs the pair code was the stated order isomorphism on the pairs tested. Members were always active and earlier, distinct active letters had distinct members, and all 58,695 instances of fact 5 tried in each run held. About 110 active letters in each run were not reserved. This is a weak test. In this range no set that is not reserved occurs as a member of another, and the natural numbers have no moved blocks. The program is not in the repository.

## The gaps named in reports a, b and c

| gap | closed by the present text? |
|---|---|
| a3, b4: guard for calls that lower the first letter | yes |
| b3: auxiliary letters of the gadget | yes |
| a4: axioms on D | yes |
| b5: which letters are kept | yes |
| a5: Collection in the absoluteness lemma | yes |
| c1: members are active | yes. The axiom is in the list, and it is enough |
| c2: the description of the axioms | yes. The two kinds cover every scheme in the list |
| a1, a2, a6, b1, b2: example, summary, Deletion row | they do not concern Theorems 3 and 4. Report c found them closed |

## Findings

1. Place: section 6.3, "One structure", "the properties of 6.1".
   Problem: wording. One property listed in 6.1 is preservation of K, and K is not in the language.
   Repair: none needed in the proof. Equation (1) is in the axiom in its place, and only (1) is used. Said in section 13 of the note.
2. Place: section 6.2, equation (1).
   Problem: wording. The condition that the arguments are at most u is stated in the Claim before it and not repeated.
   Repair: none needed. Every use satisfies it. Said in section 13.
3. Place: section 6.4, Infinity, for i = 1.
   Problem: it uses that β₀ is not the least letter and has no predecessor. The argument for β_i is given there under "i ≥ 1".
   Repair: none needed. The same argument with (1) works for i = 0. Written out in section 13.

## Not checked

- The proofs of the published results, except the absoluteness lemma as said above. I did not open the papers. Report c compared the quoted statements with them.
- Theorem 1, Theorem 2, Propositions A, B and C, and the corollary, beyond the statements used here.
- A graph for the whole list of formulas of 6.3 and 6.5. I checked the coding on paper only. Three earlier readers tested small graphs by program.

## What the result depends on

- Theorem 3 depends on Lemma 2 and the remarks of section 4, and so on the published absoluteness lemma. It uses no other result of this repository.
- Theorem 4 depends on Theorem 3 and on Theorem 2, which is checked by a second reader, assuming published results.

## Status set by this report

Theorems 3 and 4: from draft to checked by a second reader, with the assumptions above. This reader also wrote section 13 of the note, which holds only the three remarks. The steps of the proofs are the ones that were read.
