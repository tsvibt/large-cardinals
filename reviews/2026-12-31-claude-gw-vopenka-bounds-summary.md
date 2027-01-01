# Summary of two reports: bounds for Greedy Words with m intervals

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-gw-vopenka-bounds-a.md), [report b](2026-12-31-claude-gw-vopenka-bounds-b.md) and [the text they read](../results/unf/copying-jumps/Vopenka-greedy-words.md) at commit d6163e714dbb. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: For every m ≥ 1, ZFC with m Vopěnka cardinals proves GW_m, and ZFC proves that GW_m implies the consistency of ZFC with m−1 Vopěnka cardinals. Over ZFC, GW_m for all m together is equivalent to Con(T_fin), where T_fin has the axiom "there are at least m Vopěnka cardinals" for each numeral m.
verdict: holds with repairs named

No error stands. One gap stands, in section 5, and it has a short repair. It touches only the lower bound and the half of the equivalence that uses it. Two minor points stand. The status stays draft.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 0 | 1 | 5 |
| b | Claude (claude-opus-5-6) | holds with repairs named | 0 | 1 | 2 |

Both readers are the same model from one vendor, and so is the writer of this summary. The readers worked separately, but they may share blind spots. They do not count as independent readers.

The reports contradict each other on no step. Both found the same gap and propose the same main repair. They differ only in the minor points, and in which published source they opened: report a opened Hamkins, Theorem 8, and report b opened Brooke-Taylor, Proposition 7. Either one is enough for section 4.

## Points that stand

The number of each finding in its report is in brackets.

**Gap**

1. **The first position of a word when a computation starts: section 5, "What coordinate matches can do"** (a1, b1).

   The lower bound turns questions about the order into long words. Each word has registers, which are blocks of positions. A question is answered by looking at earlier words. The first position z may hold a parameter from a higher interval. The fixed control letters are called tags, and the text lets them be any low letters. Ordinary questions have the least tag τ in the first position.

   The text does not say what happens to the first position when a word with parameter z asks an ordinary question. I went through both readings.

   - **The first position is reset to τ.** This works for z ≥ τ. If z < τ, the new word is later and not earlier, so no match is possible and the answer can be wrong. Nothing in the text excludes z < τ. The first letter of the order codes the empty set, and the tags may all lie above it.
   - **The first position keeps z.** Then the recursions for the relations P, A and E are run again among words that start with z. The order may be ill-founded, so a recursion may have several solutions. The text does not show that the two runs agree.

   **The repair works.** Let τ be the first letter of the whole order. It is in X₀ by requirement 1, and every row used fixes it, because critical letters are chosen above the tags. On the first step, copy z into a data register, reset the first position to τ and lower the phase. If z > τ, the new word is earlier at the first position. If z = τ, it is earlier at the phase. From then on every computation uses the same first letter, so P, A and E are the same relations for every z. One tag tuple must be fixed for the whole list of questions, and each recursive call must start with all unused registers at τ.

   **The writer already knows this repair.** A later note by the same writer states it: [an ordered graph, last section](../results/vopenka/greedy-words-swaps/lower.md#limitations-and-a-repair-for-the-old-compiler). The [countable version](../results/vopenka/greedy-words-swaps/quantifiers.md) uses the same convention. Neither report mentions these notes. Section 5 itself does not have the repair, and does not link to it. So the gap stands in the text that was read.

   **Why I expect no further damage.** If z < τ, then z lies below the critical letter, so the row fixes it. Such a z can be passed as an ordinary argument, with τ in the first position. So the case that fails never needed the special first position. This is a second way to close the gap, by splitting into two cases.

**Minor**

2. **The value ω: section 8, step 1** (a5). "Excluding ω and smaller ordinals" can be read as a claim about critical points. What is needed is that δ itself is above ω. Repair: say that nonzero critical points are limits and are unbounded in δ, so δ > ω.
3. **A page number: section 4** (b3). The link to Brooke-Taylor opens page 3. Report b, which opened the paper, finds Proposition 7 on page 4. I did not open it. The [principle page](../principles/gw.md#definitions) already links page 4.

## Points judged mistaken

These ask for statements that the text already makes. I do not count them as defects. The writer may still find the clearer wording useful.

- **a2, images of a row lie in L.** The paragraph before the quoted sentence says that each defined product on L belongs to the union, by the one-step condition. An image under a row is such a product.
- **a3, other registers left free at an existential step.** The same item says "with all other registers fixed". A later paragraph says that each transition fixes every relevant target register except the one intended choice. The last two positions are registers in the displayed list.
- **a4, late indices for a fixed instruction.** The paragraph ends by saying that a fixed payload occurs at arbitrarily high indices, by inverse closure. It also says that tags are chosen so that z ≠ 0. Since pair codes are unique, such an index is not reserved.
- **a6, m as a variable inside ZFC.** Section 9 says that the argument is uniform, and that the interval constants and the boundary assertions are parameterized by m.
- **b2, a family listed with repetitions.** Step 2 of section 8 enumerates V_δ bijectively and codes the family as a relation on those indices. So an index determines its structure, and a different index means a different structure.

One side remark in b1 is not needed: keeping z in the first position and adding a question about the least disagreement. It may work, but I did not check it in detail.

## What I checked again

I read sections 1 to 9. This was not a third full reading. I went through these places by hand.

- **Section 5.** The place of each register in the order, for a call to an earlier relation, a recursive call, the test x < y, equality and a product. With the repair, each permitted step goes to an earlier word, and a call to a stage that is not smaller gives no match.
- **Section 5, the limit.** The parameter and the bound are chosen before the endpoint, as section 8 needs.
- **Section 6.** Fixed instructions recur at late unreserved indices.
- **Section 8.** The successor step, regularity, the strong limit step, and why the image is a different structure.

I ran no program. Both reports describe small tests of their own. In both, the wrong answers occurred only when z was below the least tag.

## Not checked by anyone here

- The version over PA in section 9. The text calls it a plan, and it stays **open**.
- Sections 10 to 12, and the finite check script that comes with the text.
- The proofs of the cited theorems of Hamkins and Brooke-Taylor.
- The second derivation of the lower bound in [strength.md](../results/vopenka/greedy-words-swaps/strength.md). I read it for comparison and do not vouch for it.
- A full list of patterns for the recursions of P, A and E. Nobody has written one out.

## Status

The status stays **draft** for all three assertions. "Checked by a second reader" needs the verdict "holds as written", and neither report gives it. No finding of substance touches the upper bound in section 4. But each report gives one verdict for all three assertions together, so I do not raise a part of it here. I changed no proof and no status line. The gap is named in the review notes of the [principle page](../principles/gw.md#review-notes), and the repair is asked for in the [ledger](../ledger/2026-12-31-claude-review-gw-vopenka-bounds.md).

If the writer moves the repair into section 5, a second look can be limited to that section and its use in section 8.
