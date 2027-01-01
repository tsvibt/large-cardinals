# Report: Greedy words and Vopěnka cardinals (bounds for GW_m)

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/unf/copying-jumps/Vopenka-greedy-words.md` at commit d6163e714dbb. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work and did not see the other reader's report
other vendor: yes
claim: for each m ≥ 1, ZFC with m Vopěnka cardinals proves GW_m, and ZFC proves that GW_m implies Con(ZFC + m−1 Vopěnka cardinals). Over ZFC, GW_m for all m is equivalent to the consistency of the scheme T_fin (sections 1 to 9).
verdict: holds with repairs named

Count: 0 errors, 1 gap, 2 minor points. The gap has a short repair, given below.

## The claim as I understood it

An instance of GW_m is a word length d, a finite list of patterns and a number n of steps. A witness is a finite ordered alphabet with a partial product, cut into m intervals, with a dictionary and growing sets of letters X_0, …, X_n.

- The sets must be closed, one step at a time, under products and under "first earlier kept word that matches".
- In each interval, for each pair i < j < n, one row of the product must fix the letters below the i-th maximum and send that maximum past the j-th. It stays inside the interval and keeps the kept/not-kept status of every word it moves.
- The status must also survive when one older letter, possibly from a higher interval, stands unmoved in position one.

There are three assertions.

1. T_m proves GW_m.
2. In ZFC, GW_m gives a set model of T_(m−1). The model need not be well-founded.
3. In ZFC, GW_m for all m holds exactly when T_fin is consistent.

The patterns are fixed before the alphabet is chosen. The lower bound may therefore use one chosen list for each finite set of requests, with all n.

## What I read and what I did not

- **Read in full:** the result file, and the principle page `principles/gw.md`. Sections 1 to 9 were checked line by line, except the PA part of section 9.
- **Looked up:** Brooke-Taylor, *Indestructibility of Vopěnka's Principle*, Definitions 1, 2 and 6 and Proposition 7. Its proof there refers to Kanamori, Exercise 24.19. I took that proof on trust.
- **Not read:** Hamkins's Theorem 8. I could not extract its text. It is not needed, because Proposition 7 is enough.
- **Not checked:** the PA refinement in section 9 (the source itself calls it a plan), and sections 10 to 12. I did not read or run `Vopenka-checks.py`. No claim in sections 3 to 9 rests on it.
- **Not relied on:** the second derivation of the lower bound in `results/vopenka/greedy-words-swaps/strength.md`. I did not read it.

## Checked

**Section 2, example.** I rebuilt the 40-letter example with my own script. The row laws, the closure conditions and all six jumps hold. There are 1,553 kept pairs, as stated.

**Section 3, thinning.**
- The count of retained letters is right. This includes the last step, which keeps the images of the letters in Y_(n−1).
- By induction along the scan, the shortened dictionary gives the same assignment. A retained representative was kept originally, and a retained non-representative keeps its first blocker.
- The maxima do not change, so each designated row still does its job. The copying law passes to subsets because it speaks of triples.
- So each instance has a primitive recursive bound, and GW_all is Π⁰₁.

**Section 4, upper proof.**
- Proposition 7 gives exactly what is used: one critical point for all source heights below δ, with its image above the source height. Critical points are unbounded: put a given ordinal into the predicate as a named point. A critical point at or below it would have to move it.
- The table is well defined, because the test for a row only uses rows with smaller names.
- The restricted embedding preserves the table below δ in both directions. So its row passed the test and is present, even when its name lies above δ.
- The order of choices is sound. The predicate for b_i uses only the finite set X_(i−1). Row names and products enter before the next maxima are chosen. Each b_i is above all letters of X_(i−1) in lower positions, so a front letter below δ is fixed by the row. A front letter at or above δ is covered by its section.
- Each row acts on the whole prefix, so letters added later cause no trouble.

**Section 5, the limit structure.**
- The one-step closure makes the union L closed under products and first blockers. So the kept relation on L satisfies its defining rule inside L, and every word that is not kept has a least kept match in L. No well-foundedness is used.
- Row values stay in L by one more closure step. The quantifier order in the jump statement (parameter and bound, then critical letter, then endpoint) is the one that the finite statement gives.

**Section 5, computing with patterns.**
- I checked each gate against the order of the registers: negation, existential choice, equality, product, "less than", and calls to a smaller stage.
- I also wrote a small compiler. It turns a recursion over stages, a query with a front parameter, a "less than" test and an equality test into patterns, and runs the literal greedy rule on random partial tables with 26 or 30 letters. This was done for 4 random seeds. With the repair in finding 1, the results agreed with direct evaluation in every case.

**Section 6.**
- The induction on pair indices is made legitimate by the query for a least failure. Totality, inverse closure and cofinality of the reserved indices each follow from one jump and uniqueness, as stated.
- In the recursion for A and E every reference goes to an earlier stage, and the formulas are bounded below the stage.
- Skipping duplicates and initial segments of the reserved indices loses nothing and gives extensionality.
- There is no circle. The finite list of coding instructions is fixed first. The least-witness queries about the finished A and E come in later phases.

**Section 7.** I went through each ZFC axiom. Power Set is the critical one. A subset code at or above the mark would move to a different code with the same members. Every ordinal is a reserved code, by the least counterexample argument. Each row restricted to a prefix is a set of the model, because the row has a name and bounded coding applies.

**Section 8.**
- The five-place criterion follows from the lower-interval jump scheme with the code of R in position one.
- Inside ZFC, the criterion gives a regular, uncountable, strong limit δ. It then gives an elementary map between two different members of any δ-sized family. I checked the arities, the handling of tuples, and why the image index differs.
- The m−1 interior interval starts give m−1 such cardinals.

**Section 9, over ZFC.** Both directions hold. The forward direction uses GW_(m+1) for T_m, and compactness of proofs. The converse uses one uniform proof of "if there are m Vopěnka cardinals then GW_m", and the fact that a failing instance is refutable by a finite computation. No soundness beyond consistency is used.

## Findings

1. Place: section 5, the register list ("The first slot z is available as a parameter. All ordinary tests set it to the least tag") and "Atoms using z can copy it into data"; used in section 8 ("The root needs only z, low tags and the five arguments").
   Grade: gap.
   Problem: the root test of section 8 starts with z in position one and calls the relations P, A and E. These were defined by words whose first letter is the least tag. The text does not say what a transition does with position one in such a call.
   - If the call resets position one to the least tag, the new word is earlier only when z is at least the least tag. For smaller z the edge is missing and the test gives a wrong value. This can happen: the code of the empty relation is the first letter, while the tags are only said to be "low letters". In my compiled test with the least tag above the first letter, every wrong answer had z below the least tag, and there were such answers in all 4 runs.
   - If the call keeps z in position one, it computes a second solution of the same recursion. In an order that is not well-founded, two solutions need not agree without an argument.

   Repair: take the first letter of the whole order as the least tag, and reset position one to it at each call to an earlier relation. If z is larger, the word drops in position one. If z is that first letter, it drops in the phase. The critical letters are above the tags, so the tag is fixed by every row used. With this choice the compiled test had no wrong answers. (Keeping z also works if one adds a query for the least disagreement of the two solutions.)

2. Place: section 8, verification step 3, "Pick a family member with index at least γ".
   Grade: minor.
   Problem: the index must determine the member. If the family were listed with repetitions, a larger index could name the same structure, and "its image is a different family member" would fail.
   Repair: say that a structure's index is its own index in the enumeration of V_δ, and that the family is a set of δ distinct structures. This is how the cited definition reads.

3. Place: section 4, the link to Brooke-Taylor's Proposition 7.
   Grade: minor.
   Problem: the link points to page 3. The proposition is on page 4.
   Repair: change the page number.

## Confidence and what would change it

I am about 90% confident that the three assertions over ZFC are correct as stated, and a little less, about 85%, that no further detail of sections 5 and 6 needs a repair. The compilation to patterns is described in words and not written out as a list. My own compiler tested the gates and one recursion. It did not test the full recursions for P, A and E.

My view would change if an explicit list for the recursion of A and E needed a reference to the same or a later stage, or if some step in section 6 or 7 needed one row to preserve infinitely many formulas at once. I looked for both and found neither.

The reading says nothing about the claim over PA, which stays open.

## What the result depends on

- No other result in this repository, for sections 1 to 9.
- Published: the characterization of Vopěnka cardinals by extendibility for a predicate (Brooke-Taylor, Proposition 7, after Kanamori). Also standard facts: the theorem on ultraproducts, first-order compactness and completeness.
