# Report: Greedy words and Vopěnka cardinals, sections 1 to 9 (bounds for GW_m)

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/unf/copying-jumps/Vopenka-greedy-words.md` at commit d6163e714dbb. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: For every m ≥ 1, ZFC with m Vopěnka cardinals proves GW_m, and ZFC proves that GW_m implies the consistency of ZFC with m−1 Vopěnka cardinals. Over ZFC, GW_m for all m together is equivalent to Con(T_fin).
verdict: holds with repairs named

Errors: 0. Gaps: 1. Minor remarks: 5.

The one gap is small and I give a one-line repair. The statement and the structure of the proof are not affected.

## The claim as I understood it

Fix m, a word length d and a finite list of coordinate patterns. For each n we look for a finite chain with a partial product, cut into m intervals, and a dictionary of words of length d. A single greedy scan keeps a word if it matches no earlier kept word. There are stages X_0 ⊆ ... ⊆ X_n, each closed in one step under products and first blockers of the stage before. In each interval the stage maxima b_i increase. For i < j < n some letter a of stage j+1 acts as a row on all of X_{n−1} up to b_j. It fixes what is below b_i, sends b_i past b_j, stays in the interval, and keeps the kept/not kept status of words. The same holds if the first position is any one letter of X_{i−1} that does not move.

- **Upper bound.** For each m, the theory T_m (ZFC and m Vopěnka cardinals, set-sized definition) proves GW_m, for all d, lists and n.
- **Lower bound.** ZFC proves GW_m ⇒ Con(T_{m−1}), with T_0 = ZFC. This is consistency only.
- **Diagonal.** ZFC proves that (∀m ≥ 1) GW_m is equivalent to Con(T_fin), where T_fin has one axiom for each numeral m.

The proposed refinement to PA is called a plan by the source. I do not count it as part of the claim.

## Checked

I read sections 1 to 9 line by line.

**Thinning and size bound (§3).** Correct. At step i+1 the rows needed with second index j = i number at most i in each interval. Images under designated rows are needed only at the last step, and lie in X_n. A word kept in the old scan stays kept. A word that was blocked keeps its first blocker. Keeping the comparison letters preserves every match. The row law tests only triples, so it passes to a subset. The bound makes each GW_m, and GW_all, a Π⁰₁ statement.

**Upper proof (§4).** Correct.
- I looked up Hamkins, arXiv 1606.03778, Theorem 8. For inaccessible δ, being Vopěnka is equivalent to: every A ⊆ V_δ has a stationary set of (<δ,A)-extendible cardinals. The definition there includes λ < j(κ). One κ serves every height λ. This is exactly what the proof uses.
- The table recursion is well founded, because the law for row a mentions only rows with names below a. Acceptance of a row is never revised. The restricted embedding preserves all product triples on its domain, so its row was accepted.
- The order of choices is right: products, blockers and row names first, then the new maxima. So all earlier letters below δ are under b_i and fixed. Earlier letters at or above δ are handled by the finitely many named sections of K. Letters added later below b_j are covered because the row acts on the whole ordinal prefix.
- Only one predicate is needed for each b_i, and it is known when b_i is chosen.

**Ultraproduct (§5).** Correct. The fixed list is given first and n is unbounded. Every word over L is in the dictionary. A blocked word has its first blocker in L, and it is the least matching kept word. The index i is chosen from the parameter z and the bound before t is given, as §8 needs.

**Circuits (§5).** The NOR reading, the existential step, and the gates for equality, products and order are correct. So is the guarded call to a smaller stage. The sign corrections are right. An edge to a word that is not lexicographically earlier is simply absent, which gives the value "false" for a call that is not allowed. The point about the first slot is finding 1.

**Compactness (§5, §6).** The coding relations A and E depend on the finite list of requested formulas. This is harmless, because compactness needs each finite fragment separately and the symbols A and E are the same.

**Pairing (§6).** Correct. I redid the local induction on stages, totality at a top mark, uniqueness of the index, inverse closure and cofinality of o. All use least-element queries of the kind supplied by first blockers, so well-foundedness of L is not used.

**Activation (§6).** Correct. A skipped candidate always has a code: either it is a bounded initial segment of reserved indices, which some o(r) codes, possibly later, or it equals an earlier row. So active rows are extensional and no bounded class is lost. Reflection at late marks uses the least-witness formulas as preserved tests. Those tests are evaluated after A and E are built, so there is no circle.

**ZFC in M (§7).** Correct. I checked each axiom. In the power set step, members of both subsets lie below x, hence below the mark, and are fixed. Foundation comes from least members. Collection and Replacement hold for formulas of the full letter structure, which is needed for the coded rows. The codes o(r) are exactly the ordinals of M.

**Boundaries (§8).** Correct. The letter z codes an arbitrary relation R and may lie above the boundary. The quantifier order matches: γ depends on z and the bound, and the map on β. The row becomes a set of M by bounded coding with parameters a and t. The criterion gives a limit critical point, then regularity, then strong limit, then the Vopěnka property. The index of the image structure is greater than β, so the two structures differ. This gives m−1 distinct Vopěnka cardinals.

**Diagonal (§9).** Correct over ZFC. Forward: a proof in T_fin uses finitely many axioms. Backward: if GW_m fails, this is a true Σ⁰₁ statement by the size bound, so T_fin proves it. T_fin also proves GW_m. That contradicts Con(T_fin), and no soundness is used.

## Verified independently

Scripts of my own, each a few seconds to a minute:

- The example of §2, with its letters and rows rebuilt from the text. All requirements hold and 1,553 of 1,600 words are kept, as stated.
- The thinning of §3 applied to that example. The stages have sizes 4, 6, 10 and 32. All requirements hold again and every assignment is unchanged.
- A small compiler from formulas to actual coordinate patterns, run through the plain greedy rule on random partial products with 31 and 34 letters. The test formula combines a guarded recursion, a product, an order test, an existential quantifier and the parameter in slot one. With the least tag equal to the first letter, all 556 sampled words had the right status. With the least tag three letters higher and slot one reset on calls, 8 of 861 were wrong, all with the parameter below the least tag. This is finding 1.
- The pairing recursion on a chain of 12 letters.

## Not checked

- The PA refinement in §9, which the source itself leaves as a plan.
- Sections 10 to 12 (variants, comparisons, a fixed pattern list, the algebraic questions). I read them but checked nothing in them.
- Brooke-Taylor, Proposition 7. It is offered as an alternative to the theorem of Hamkins, which I did look up. I relied on the statement of Theorem 8 and did not recheck its proof.
- The second derivation in `results/vopenka/greedy-words-swaps/strength.md`. I did not read it, and the argument does not depend on it.

## Findings

1. **Gap.** Place: §5, "What coordinate matches can do", the paragraph after the register list, with the later sentence "At the root it need occur only in position one".
   Problem: the text allows any increasing tuple of low letters as tags, sets slot one to the least tag in all ordinary tests, and puts an arbitrary parameter z there at the root. It does not say what happens to slot one when a root with parameter z calls an ordinary relation such as P, A or E. There are two readings.
   - Slot one is reset to the least tag τ. If z < τ, the called word is lexicographically later. The edge is absent and the test returns a wrong value. My small test shows this.
   - Slot one keeps z. Then the recursions for P, A and E are run again in the section of words starting with z. The order L may be ill-founded, and there a recursion need not have only one solution. So the relations computed in section z must be shown to agree with the ones in section τ. No query for a least difference is listed.

   §8 uses exactly such a test, with the code of R in slot one.
   Repair: take τ to be the first letter of the whole alphabet. It lies in X_0 and is fixed by every row used, and no z is below it. At the first step copy z into a data register and reset slot one to τ. If z = τ, the later registers decide the order as in an ordinary call. Fix one tag tuple for good, since the instruction labels make A and E depend on it. Say also that each call to a recursive relation puts every unused register at τ, for the same reason. Labels of instructions must be nonzero, so take them from the other tags. Nothing else changes.

2. **Minor.** Place: §5, "Its row acts on all letters of L through t".
   Problem: requirement 3 puts the images only in X_n, not in L.
   Repair: each image is a product of two letters of standard stages, so requirement 2 puts it in a standard stage.

3. **Minor.** Place: §5, existential step.
   Problem: "copying all required old data" could leave another register free. Then the first blocker need not give the least witness.
   Repair: say that every position except the one chosen is constrained, including the last two.

4. **Minor.** Place: §6, "Apart from the padding t, require the data used by the instruction below α".
   Problem: it is not said why this holds at late indices for a fixed payload, or why such α are unreserved.
   Repair: by inverse closure p(t,z) lies above any given mark once t does. And z ≠ 0 makes α different from every p(r,0).

5. **Minor.** Place: §8, step 1, the limit claim.
   Problem: the remark about excluding ω is not explained, and the uncountability of δ rests on it.
   Repair: nonzero critical points are limits and are unbounded in δ, so δ > ω. The value ω itself does no harm.

6. **Minor.** Place: §9, forward direction.
   Problem: inside ZFC the number m ranges over all natural numbers of the universe, so the family of proofs for each numeral is not enough.
   Repair: state §§5 to 8 as one ZFC theorem with m as a variable. The argument allows this as written, since m enters only through the number of interval constants.

## What the result depends on

No other result of this repository is used in sections 1 to 9. The upper proof uses one published theorem, Hamkins, Theorem 8.

## Confidence

About 93 percent that the three statements over ZFC are true and that this proof, with finding 1 repaired, proves them. What would lower it: a test needed in §§6 to 8 that cannot be compiled with strictly smaller recursive calls, or a use of an induction not covered by a least-element query. I looked for both and found none. A fully written pattern list for one fragment, or a formal proof of the circuit lemma, would raise it.
