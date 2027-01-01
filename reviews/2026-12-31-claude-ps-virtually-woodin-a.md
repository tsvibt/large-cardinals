# Report: Partial swaps and virtually Woodin cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/woodin/partial-swaps/virtual.md` and the section on 0♯ in `results/woodin/partial-swaps/destinations.md`, both at commit dfd1651ef794. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work and did not see the other reader's report
other vendor: yes
claim: for each m ≥ 1, ZFC with m virtually Woodin cardinals proves P_m, and ZFC proves that P_m implies Con(ZFC + m−1 virtually Woodin cardinals). Over ZFC, P (all P_m together) is equivalent to the consistency of the scheme T_fin. Separately, ZFC + 0♯ proves P.
verdict: holds as written

Count: 0 errors, 0 gaps, 5 minor points. None of the minor points affects a step of the proof.

## The claim as I understood it

An instance of P_m is a word length d, a finite set F of position triples and a number n of stages. A witness is a finite chain A cut into m intervals, a matching on earlier letters for every letter, growing sets X_0, …, X_n = A, and a set K of words of length d.

- K must be the greedy set of the graph given by F. This is tested one stage ahead.
- Each interval has a new largest letter b_i at each stage. For i < j < n−1, some letter a must point to a family of matchings. The members of the family are the matchings of the letters that a moves.
- Each member sends letters of the block [b_i, b_j] above b_j inside the interval. It preserves membership in K, also when older letters from X_(i−1) stand unmoved in the word.
- Each member can be enlarged, one stage later, to cover any requested letter of the block. Two enlargements may disagree.

There are four assertions.

1. T_m proves P_m.
2. ZFC proves that P_m gives a set model of T_(m−1). The model need not be well-founded.
3. ZFC proves that P holds exactly when T_fin is consistent.
4. ZFC + 0♯ proves P.

F is fixed before the witness is chosen. So the lower bound may choose F from a finite list of requests, and then use witnesses for all n.

## What I read and what I did not

- **Read in full:** `virtual.md`, `destinations.md`, and the principle page `principles/partial-swaps.md`. The statement quoted there agrees with section 1 of the source.
- **Also read:** `results/unf/copying-jumps/Vopenka-greedy-words.md`, `results/vopenka/greedy-words-swaps/swaps.md` and `strength.md` in that folder. I used them only for comparison. `virtual.md` repeats every step that it takes from them, so the verdict does not rest on them.
- **Looked up:** Dimopoulos, Gitman and Nielsen, arXiv 2109.06079, Definitions 4.1 to 4.3, Proposition 4.4, Theorem 4.5 and Proposition 5.3, with the printed proofs.
- **Taken on trust:** the direction (i) ⇒ (iii) of their Theorem 4.5. The upper proof needs it. The lower proof needs only (iii) ⇒ (i), which follows from the definitions.
- **Taken on trust:** Silver's theorem on indiscernibles for L. The server with the cited chapter did not answer, so I used the theorem as I know it.
- **Not checked, outside the claim:** the statements about a bounded number of destinations (B and B₁) and the separation section in `destinations.md`, the strengthening, comparison and priority remarks in section 6 of `virtual.md`, and the Moving words files. I read the "Controls" paragraph and saw no problem in it, but the claim does not use it.
- **Not run:** the source's script `virtual_check.py`. I wrote my own check instead.

## Checked

**Size bound (section 2).** I went through the thinning rule by rule. A retained member b of a retained family a has its partner retained one stage later. The same holds for a requested letter x and the label that covers it. Both labels are present by stage n−1, so the partner is present by stage n. Restricted matchings act as before on every tested word. The count q_(l+1) covers all the letters added. So P is a Π⁰₁ statement.

**Upper proof (section 3).**

- The use of Theorem 4.5(iii) is correct. The theorem lets the target height exceed δ. The source handles this with a tag for the ordinals below δ, and that works: every image of an ordinal below δ carries the tag.
- The argument for unboundedly many critical points is correct. If κ were at most the named bound, the bound would be moved above the source height, but it is the only element with its tag.
- The alphabet and all families are fixed before K is computed. There are only λ bounded collections, because λ is inaccessible.
- The sets X_(i−1) are finite and already chosen when b_i is chosen. So only finitely many sections of K go into the predicate.
- The family of all finite parts forced by some stronger condition is a set in the ground universe. One condition witnesses a whole finite part, so the part preserves K. Strengthening that condition gives the required enlargement. Two enlargements may come from incompatible conditions, and the statement allows this.
- The order of choices within a stage is consistent: closure, then family labels and enlargements, then the new records.

**The limit structure (section 4).** The union of the standard stages is closed under swaps. It satisfies the exact greedy equation. All its letters lie below stage n−1, so preservation holds for all its words. The critical letter c = b_i is fixed before the endpoint t is given, and it serves every t.

**One graph for finitely many queries (section 4).**

- I proved the tests for repeated letters, for equality, for "either of two equalities" and for the switchable test, and also checked them by program.
- I checked the chain that combines alternatives.
- I checked that every permitted transition changes the head of the word. This makes the kept bit independent of the suffix.
- I checked the order of the slots (tags, phase, stage, gate, comparison, flag, data). A lower gate is earlier. A call to an older relation is earlier. A recursive call to a higher gate is earlier exactly when its stage is strictly smaller. The test x < y works, ties included.
- The trick for least elements is correct and uses no well-foundedness.

**Pairing and coding (section 4).**

- The graph Q is an order isomorphism between initial segments. This follows from its defining rule alone, without induction. The argument that no pair is missing is correct.
- The reserved rows and the instruction rows do not collide. Every bounded set of letters that an instruction proposes is represented. The recursion uses only earlier rows.
- The reflection step is correct. A least witness at or above c would be moved by a member that covers it, while its arguments stay fixed.
- The preserved formulas do not mention the chosen records, so compactness applies to a list of first-order schemes. There is no circle between the coding instructions and the auxiliary queries.

**The model of ZFC and the forcing (section 5).**

- I checked each axiom. In Power Set, one single partial map moves the subset and fixes every possible member. So the lack of a total map does no harm.
- The family is a set of the model. Its labels lie below a, and its inputs and outputs lie below h. A later critical letter bounds the codes of all triples.
- Coverage of each input is dense. Any five inputs in the generic union are covered by one member, so the union preserves R. The family need not be finite inside the model, and no outer well-foundedness is used.
- The ordinal statement gives inaccessibility. It also gives an elementary map from H_θ to H_μ that respects A, has critical point κ and sends κ above θ, for every regular θ between κ and δ, with one κ. This is Theorem 4.5(iii).

**The full principle (section 6).** P_(m+1) gives Con(T_m), and a proof in T_fin uses finitely many axioms. In the other direction, a failed instance has a bounded check that ZFC verifies. So consistency is enough, and no soundness assumption is hidden.

**The route from 0♯.**

- The shift of the indiscernibles is well defined. Both intervals have order type δ, because δ is a cardinal and has δ indiscernibles below it.
- The predicate R is fixed by the choice of κ, and κ is chosen before the endpoint β.
- The tree argument that brings the map into a forcing extension of L is correct.
- L then satisfies every P_m by the uniform upper proof. P is arithmetic, so it holds in the universe.

## What I verified independently

My own script ran in a few seconds.

- The four word tests of section 4 gave the right answer on random systems of matchings on 14 letters. This covered all triples for the tests on two or three letters, and 900 random cases for "either of two equalities".
- The pairing recursion listed the first 40 pairs in the right order.
- The 28-letter example satisfies every rule for both sets F, with 1 and 352 kept words. With the reversed extension in label 8, preservation fails, as the source says.

These checks concern single examples and local steps. They do not test the principle.

## Findings

1. Place: `principles/partial-swaps.md`, "Words used", entry "Virtually Woodin cardinal", and `definitions/virtually-woodin.md`, "Definition".
   Problem: minor. Neither page says that the map must send κ above the source height θ. Without that demand one gets the "pre-Woodin" version, which the cited paper separates from virtually Woodin. The proof itself uses the right notion throughout.
   Repair: add "with the image of κ above θ" to both pages.
2. Place: `destinations.md`, 0♯ section, sentence "Consequently L has arbitrarily long finite sequences".
   Problem: minor. The only cardinal named is ℵ_ω. The step needs m different ones.
   Repair: say that the argument applies to ℵ_(ω·k) for k = 1, …, m.
3. Place: `destinations.md`, 0♯ section, citation of Jech, Theorem 18.1.
   Problem: minor. As I remember it, that theorem is stated under the existence of a Ramsey cardinal. The same conclusions from 0♯ alone are standard and appear later in that chapter. I could not open the chapter to confirm this.
   Repair: cite the place that derives the conclusions from 0♯.
4. Place: `virtual.md`, section 5, first bullet on the axioms.
   Problem: minor. Extensionality is missing from the list. It is built in at section 4, step 2, and the later bullets use it.
   Repair: name it in the list, and among the schemes given to compactness.
5. Place: `virtual.md`, section 4, step 1, last sentence.
   Problem: minor. The argument needs the index below c to be occupied. This is true. If r is unoccupied, all pairs are listed below r. Take a critical letter c above r. The pair (c, 0) then has an index below c, which the same argument excludes. The source does not say this.
   Repair: add that sentence, or restrict the statement to occupied indices, which is all that the later steps use.

## Confidence and what would change it

About 90 percent that the four assertions are proved by this argument. The construction of one graph for a whole list of queries is compressed in the source. I rebuilt it slot by slot, but I did not write out a complete set F for a real list of formulas.

These would change the verdict:

- a transition in that construction whose target is not earlier, or whose target head is not fully determined;
- a formula needed in section 5 that refers to the chosen records, and so falls outside the compactness schemes;
- an error in the published implication (i) ⇒ (iii) of Theorem 4.5, which would affect the upper bound only.

## What the result depends on

- No other result in this repository. The adapted passages are repeated in the text. Their sources, `results/unf/copying-jumps/Vopenka-greedy-words.md` and `results/vopenka/greedy-words-swaps/swaps.md`, are drafts according to their headers.
- Published: Dimopoulos, Gitman and Nielsen, Theorem 4.5 and Proposition 4.4. Silver's theorem, for the 0♯ part only.

This report changes no status line.
