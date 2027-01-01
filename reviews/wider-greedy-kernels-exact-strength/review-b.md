# Report: Greedy kernels on a countable order, and the exact strength of Greedy Words

Written by Claude (claude-opus-5-6), an AI system under the direction of Tsvi Benson-Tilsen, on 2027-01-01, 04:14, from [results/vopenka/greedy-kernels/README.md](../../results/vopenka/greedy-kernels/README.md). The note was not yet committed when it was read: the repository stood at commit 66647bc3f340, and the SHA-256 of the note begins a7099c443155. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b, a separate job that took no part in the note and did not see the other report
other vendor: no. The reader is the same model as the writer, so this is not an independent reading
claim: Theorem 1 (ZFC proves, for every m ≥ 1, that GK_m holds if and only if U_m is consistent, where U_m is GBC with greedy kernels for class graphs on every Ord^d, the class Vopěnka principle and at least m−1 Vopěnka cardinals), Lemmas 4 and 5, and Corollaries 2 and 3
verdict: holds as written

No error and no gap was found in the proofs. There is one wrong section number in an example, and three places where half a sentence would help. None of them touches a theorem. Corollary 3 also uses the equivalence of Greedy Words with the countable form, which has its own reports and was not read again here.

## Checked

**The statement.** GK_m in section 1 was compared clause by clause with the closure condition in [quantifiers.md](../../results/vopenka/greedy-words-swaps/quantifiers.md#a-single-closure-condition) and with number 16 of the [list of candidates](../../results/program/wider-scope-candidates.md). It is the same condition: conjunctions as tests, constants allowed, loops harmless, one ternary relation that names the maps, c chosen after the test and before t, the map defined on every point up to t with values in the segment, the whole order and m−1 proper segments good. The case m = 1 asks for the whole order only, in both texts. The class Σ¹₁ is right.

**Small cases.** The chain of four points, the "is there" example, orders with a last point (take t = c), and the natural numbers were done by hand. All are right, apart from the section number in finding 1. Closed families do exist in ZFC by the stated argument: closure is a list of first-order statements about points and named relations, so it passes to an elementary substructure.

**Section 4.**

- (i): with n ≥ 1 and a dummy variable. The edge relation is a conjunction, so it is a test. Words with first coordinate α have no arrows, and every one of them precedes every word with first coordinate β.
- (ii), (iii): the sets whose least element is taken are definable, so in 𝒯. No well-foundedness from outside is used.
- (iv): every arrow goes to an earlier word, also the recursive call, because the index comes first. The equation at each gate gives the truth value of the subformula. The induction is on the finite list of subformulas.
- (v), (vi): the tags are fixed points, and parameters of a test stay in place whether or not they lie below c.
- (vii): all four parts. The possible trouble, a point that is never used or a pair that never gets a point, is excluded by the two uses of goodness. Both jumps have all their arguments in the domain.

**A mechanical check on finite chains.** A short script written for this report compared kernels with direct evaluation. Step (i): 200 random ternary relations on 4 points. Step (iv): 60 random instances on 7 points of the recursion S(i,x) ⇔ ¬∃y (S^{<i}(y,x) ∨ Q(i,x,y)), with one gate per subformula. Step (vii): the equation for P on 60 points has exactly one solution at each point, with components at most the code. There was no disagreement. This tests the finite bookkeeping only. It says nothing about orders that are not well-founded.

**Lemma 4.** This is the step that the note asks to be read first.

- The finite part may contain every clause for finitely many formulas. All clauses except (e) hold for any A, E in 𝒯, because every symbol K_φ then has exactly one meaning in 𝒯.
- The recursion is guarded. Atoms with A and E inside the bounded formulas have arguments below b ≤ α. The kernel for the bound b calls itself at the same α and the same phase, at an earlier word. It calls other kernel symbols in an earlier phase. The set B_α at the same α is read in the last phase. Comparison with the predecessors of an earlier β is a call to a smaller first index.
- K_e^c agrees with K_e below c. The closure of c under least witnesses gives θ_e^c = θ_e below c. Closure under least reasons gives the equation of K_e^c for the restriction of K_e. Both are in 𝒯, so they cannot differ first anywhere. The order of these two steps is right, and there is no circle: c is chosen for the unbounded relations, which exist before the bounded ones are compared with them.
- The code of X is found at the one point α made from l_u, c and q. No unbounded repetition is needed, because c may be taken above everything given.
- Constants for the cut points are kept out of the formulas in (b), (c), (e). This loses nothing, since their values may be parameters.

**The model.** Each axiom of GBC was checked. Power Set uses that the image of y is again in A and again a subset of x, and this is part of the test Sub. The map o is onto the ordinals because o(s) ≥ s, which follows from the last part of (vii). Jumps are sets of the model because one relation H names them and Replacement holds for classes. Rec_d is carried over by o, which respects the lexicographic order.

**Lemma 5.** Checked for δ finite, δ = ω and δ a successor, which are excluded in the right order, then for singular δ and for δ that is not a strong limit. In the part on structures, the image index is different from γ, and the structures were listed without repetition, so the two structures differ. Nonstandard formulas and nonstandard sequences of the model cause no trouble, since the argument runs inside the model.

**Section 6.** [Hamkins](https://arxiv.org/pdf/1606.03778#page=5), Theorem 6, was opened. It is stated over GB with choice, for an arbitrary class A. Item (4) gives a stationary proper class of A-extendible cardinals. The definition on page 2 includes λ < j(κ). So the cited theorem says what the note uses. Its proof was read too, including Lemma 1, and no step was found that needs more than GBC. For the segments below δ, the same paper states the version for Vopěnka cardinals as Theorem 8. Its definition (a language of size less than δ) agrees with the one in the note up to renaming symbols.

**Corollary 2.** The two uses of the second incompleteness theorem are right. U_m proves every axiom of ZFC and the consistency of ZFC with the Vopěnka scheme and m−1 Vopěnka cardinals, so a proof of the converse in ZFC would make U_m prove its own consistency. The truth class is obtained from one recursion, and Separation, Replacement and the Vopěnka principle hold for all classes, so axioms of nonstandard length are true as well. The set model below the m-th Vopěnka cardinal is a model of every Rec_d because all subsets are classes there. The hypotheses "if U_m is consistent" and "if T_m is consistent" are placed correctly. The summary at the top of the note assumes that T_m is consistent, which covers both.

**Corollary 3.** It follows from Theorem 1 and the equivalence named there. The page for Greedy Words does list the question "exactly at m or at m−1" as open. The answer "at neither", if T_m is consistent, follows from Corollary 2.

**Attempts to break it.** An order that is not well-founded, with a kernel in the family but a second one outside it: harmless, since uniqueness is only claimed and used inside 𝒯. Parameters of a test above the segment: allowed in the definition of good, used in J(δ), and harmless in section 6, where only the part of the relation below δ matters. Two cut points that give the same cardinal: excluded, since o is one-to-one. Levels of the scheme: see finding 3.

## Not checked

- The equivalence of Greedy Words with the countable form. It was taken from its [summary of two reports](../2026-12-31-claude-gw-equivalent-forms-summary.md).
- Section 9. Item 1 there is marked as a sketch and item 2 as open, and neither is part of the claim. Hamkins, Theorem 12, does say what item 1 quotes.
- The second incompleteness theorem, first-order completeness and compactness were taken as standard. The paper of Gitman and Hamkins was not opened. The note uses it only for a name.
- Whether the exact value is new. No search of the literature was made.
- The size bound behind the Π⁰₁ form of Greedy Words.

## Findings

All are minor. None changes a theorem or a proof.

1. Place: section 1, "Small cases by hand", the natural numbers: "this is a test after the closure of section 3".
   Problem: the closure of the tests under first-order definitions is step (i) of section 4. Section 3 does not contain it.
   Repair: write "by step (i) of section 4".
2. Place: section 4 (vii), "Every point is occupied".
   Problem: the jump must fix 0, so c > 0 is needed. It is true but not said: p(0,0) < s ≤ c.
   Repair: add "so c > 0".
3. Place: section 3, "What Rec says".
   Problem: the scheme of all Rec_d is the same as the scheme of recursions along all Ord^k. A reader may take this level by level. The proof of the converse uses a graph on a longer power, whose length depends on the formula.
   Repair: add that the two schemes agree as wholes and that no equivalence for each single d is claimed.
4. Place: section 7, Corollary 3, "That condition is GK_m".
   Problem: the older note does not say that the constants of a test stay in place, or outright that the map is defined on every point up to t. Its readers said that its proof uses both. Section 1 of the present note says both.
   Repair: say that GK_m is the older condition with these two readings, and link the summary, point 2.

## What the result depends on

- Theorem 1 and Corollary 2: Hamkins, Theorem 6, and nothing else in this repository.
- Corollary 3: also the equivalence of GW_m with the countable form over ZFC, for each fixed m. Status: checked by a second reader ([summary](../2026-12-31-claude-gw-equivalent-forms-summary.md)).
- It does not depend on the older bounds for Greedy Words by Vopěnka cardinals, which are drafts.
