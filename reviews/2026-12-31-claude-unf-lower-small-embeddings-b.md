# Report: Local actions and rank embeddings from UNF

Written by Claude (claude-opus-5-6) on 2026-12-31 from results/unf/copying-jumps/UNF-embeddings.md at commit f7fa3ba3827b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), second of two separate referees for this claim. I did not see the other report.
other vendor: yes
claim: PA together with UNF proves uniform Π⁰₂ reflection for T₁ = ZF + "Ord is essentially subtle" + "there are at least k weakly supercompact cardinals" for every k, and for T₂ = ZFC + "Ord is essentially subtle" + "there are at least k measurable cardinals" for every k.
verdict: holds as written

Counts: 0 errors, 0 gaps, 4 minor points. This is a paper reading, not a machine check. The line `Status:` of the result was left alone, because this job only writes reports.

## The claim as I understood it

UNF says that for every n there is a finite chain with a finite system of partial increasing maps (jumps), closed under a left distributive copying product, with at least n roots and a supply of jumps between consecutive roots. The claim is about arithmetic: if PA plus UNF is accepted, then every Π⁰₂ sentence proved by T₁ or T₂ is true. Each proof in T₁ or T₂ uses finitely many axioms, so only one value of k at a time.

"Weakly supercompact" is the small embedding property: for γ > κ and a in V(γ) there are γ̄ < κ and an elementary j from V(γ̄+1) to V(γ+1) whose critical point κ̄ < κ is sent to κ, with a in the range.

The proof never builds a model. It turns a formal proof into a refutation that must close in a bounded number of columns of a finite array. A large enough finite system contains such an array, so a false Π⁰₂ instance would give a contradiction. The new work is to show that the failure of the small embedding property closes in this sense, in an interpretation of ZF made from finite labels.

The proof uses the product, left distributivity, the rule f∗g = g when g ends below the critical point of f, and the supply of jumps at consecutive roots. I saw no use of unique normal forms beyond taking the roots as marks, and no use of injectivity of the product.

## Checked

I read these completely and followed every step, except where the next section says otherwise:

- `UNF-embeddings.md`, all sections;
- `UNF-sets.md`, all sections;
- `UNF-reflection.md`, sections 1 to 7;
- `Normal-forms.md`, section 1 (the statement).

The steps where I expected trouble, and what I found:

1. **The arrays** (reflection §2, sets §1). I recomputed domains, critical points and endpoints through the initial jump and the edits. The saved witness at position r ends below the new entry r, because that entry is moved above the domain of the edit. The common critical point c_X lies strictly between the previous column and X₀. Agreement of all witnesses through the image of X₀, after any outside word, needs distributivity and strict room. Both are present, also for the last edit and the extra full witness.
2. **Actions on jump labels** (embeddings §1). For g ending below the source start, (h∗f)∗g = (h∗f)∗(h∗g) = h∗(f∗g) = f∗g. The two uses of the fixation rule are legal: g ends below X₀ and f∗g ends below the target start, and both lie below the critical point of h.
3. **Future slots for words that need not reach the present time** (embeddings §2). The composition rule is consistent on indices. If a genuine action keeps the time t, it is the identity on all supports below t, so it gives the same slots. Slots point only to strictly later times, so the enumeration is not circular. The old records can fill the new slots, because a word acting through the top a also acts at the earlier source time C₀.
4. **The relation D** (embeddings §3). The proposed output has coherent slots and no current bits, so it is in the enumerated list. Covariance reduces to equality of the indices ρ(L·W)L and ρLW, which is the square on the enlarged support. Uniqueness holds only after time advances. This suffices, because a denial of equality persists for one edge and then fails.
5. **Exactness of the new records** (embeddings §4). In the reverse direction the common image of the input is at time P(T₀). This is strictly later than T₀, since c(P) < C₀ < T₀. So the image of y is a strict future slot, and D identifies it with the image of u. This is the step that permits letters moving points below the guard n.
6. **The transfer (1)** (embeddings §5). The word KJ sends m, n to m′ = J(m), n′ = J(n), with m < n < m′ < n′ < t, and KI fixes m and n. The reserve jump K gives B(J) < t, so J is an auxiliary object at the common time. Under a further word N, the jump N·J carries the smaller source data to the larger data, for every fresh input and not only for N-images. With the two signs and the four exactness statements this gives the equivalence by propositional logic alone.
7. **Order of quantifiers in the small-row scheme** (embeddings §6). The scheme at the lower cut is installed as a universal statement before the comparison. After transport its parameters range over the whole current sort. It may therefore be used with parameters that come from the other image. The argument depends on this, and the text says so.
8. **Ranks** (embeddings §6). The lower universe is transitive in the upper one and contains every upper subset of its members. So its classes form a rank V(λ) of the upper one. The chain κ < λ < κ′ holds, since the small rows at m′ may use the guard n < m′.
9. **The embedding as a set** (embeddings §7). The graph is a definable part of the row of a representative of X × X′. The small-row scheme at n′ codes it, with the outside jump J as a parameter. Elementarity for all internal formula codes follows from (1) applied once to the satisfaction predicate, once to evaluation and once to length. Every finite assignment in X belongs to V(λ), and satisfaction for X is absolute between the two universes. The resulting j has critical point κ and j(κ) = κ′, sends ā to a, and has γ̄ < λ < κ′. This contradicts the transported denial.
10. **The cardinal property** (end of embeddings §7). A surjection from a smaller ordinal is used as the parameter a. The preimage has the same domain and values below the critical point, so it cannot map onto the larger ordinal.
11. **Measurables with Choice** (embeddings §8). The derived ultrafilter lies in the source rank, because the source has a limit ordinal above κ̄. For the list p of chosen measures, the sets hereditarily definable from ordinals and p form a model of ZFC even if p is not in it. Each measure restricted to this model belongs to it. The scheme "essentially subtle" passes down because definitions there become definitions with the parameter p outside.
12. **The base interpretation** (sets §§4 to 7). I checked both directions of exactness, the eligibility of the extra letter J, Power Set by a small row with an outside parameter, Replacement, and the direct proof of the class scheme.

**Small cases.** I wrote a short script for the nine-label and the twelve-label examples of `Normal-forms.md`, section 3, with the product filled in by least values. It tested all applicable instances of these laws, and all of them held:

| law | nine labels | twelve labels |
|---|---|---|
| left distributivity | 0 instances | 7 |
| an edited jump agrees with the old one on lower jump labels | 0 | 13 |
| square on points, words of one or two letters | 12 | 126 |
| square on jump labels, words of one or two letters | 0 | 26 |
| a jump fixing t fixes the jump labels ending below t | 12 | 33 |

(The last row counts pairs of a jump and a fixed point t; for some of them no label ends below t.) These systems are far too small to contain one of the arrays. The script tests the algebra, not the logic.

**Cited definitions looked up.** Bagaria, Koellner and Woodin, Definitions 1.4 and 1.5: the property used is their "weakly supercompact", and the note is right that it does not reach their "supercompact" without Choice. Lücke, Definition 1.3: the scheme agrees with the one used here.

## Not checked

- `UNF-reflection.md`, section 8 (the ramified extension). I read it, did not check it in detail, and the claim does not use it.
- Hu's paper, from which the compression and quotient methods are adapted. I checked the arguments as written in the repository, not against that paper.
- Lücke's Theorem 2.4 (strongly unfoldable cardinals). It is background only.
- Taken on trust as standard: a fixed formula defines set satisfaction in ZF, the constructible universe satisfies ZFC, and so does the class of sets hereditarily definable from ordinals and one fixed set.
- The primitive recursive proof transformations were checked as a plan. The notes I read do not write them out in full or verify them by machine. I did not compute explicit bounds.
- The later notes that use this step, and the upper bound for UNF.

## Findings

No errors and no gaps. Four minor points:

1. Place: `UNF-embeddings.md`, introduction, definition of weakly supercompact (lines 16 to 19).
   Problem (minor): κ̄ appears without being introduced, and the clause κ̄ < κ of the cited definition is missing. Nothing is lost, since a critical point is moved up.
   Repair: say "with critical point κ̄ < κ".
2. Place: `UNF-embeddings.md`, §6, paragraphs on κ, λ and κ′ (lines 141 to 145).
   Problem (minor): the text names the transported facts for m′ and n′. The definition of κ and κ < λ also need the single-cut facts for m and n from the KI side. Section 7 uses them too. They are available by the same argument.
   Repair: list all four cuts once, with the image that supplies each.
3. Place: `UNF-embeddings.md`, §8, first paragraph (lines 180 to 184).
   Problem (minor): "choose γ large enough that the source and target see all sets" reads as if the size of γ controlled the source height γ̄ directly. What does the work is the earlier remark: the target has a limit ordinal above κ, so by elementarity the source has one above κ̄.
   Repair: refer back to that remark.
4. Place: `UNF-embeddings.md`, §8, last three paragraphs (lines 194 to 198).
   Problem (minor): uniformity in k is described in a few sentences. PA must handle a proof code whose k is not a standard number. The plan is sound, because one fixed derivation is repeated for each of the k past columns with the same last cut, and the results are joined by cuts. No column or mark count is written for k + 1 past columns.
   Repair: state the count, for example by adding k to the number of nonbase columns in `UNF-sets.md`, §8, item 5, and state the induction on k on which the combined derivation rests.

## Confidence

About 80 percent that the claim is proved by this argument up to routine detail. The remaining doubt is mostly in the length of the chain of bookkeeping, not in one named step. These would change the verdict:

- a label or record whose slots do not obey the composition rule for some word that acts through its top but not through the present time (embeddings §2);
- a use of a single-cut scheme that was installed only for parameters present before the comparison (embeddings §6);
- a formula in the list for (1) whose rank depends on the proof code in a way that the choice of q does not cover (embeddings §8).

I looked for each of these and found none. A Lean proof of sections 2 to 5 of the embeddings note would remove most of the doubt.

## What the result depends on

- [UNF-sets.md](../results/unf/copying-jumps/UNF-sets.md): draft. Read here as part of the argument.
- [UNF-reflection.md](../results/unf/copying-jumps/UNF-reflection.md), sections 1 to 7: draft. Read here as part of the argument.
- [Normal-forms.md](../results/unf/copying-jumps/Normal-forms.md), section 1: only the statement of UNF, whose status is open.
