# Report: From Expression Colors to F inside PA, and the uniform step behind reflection in Lean (reader a)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [finiteness-in-PA.md](../../results/f/words-and-cuts/finiteness-in-PA.md). The note was not yet committed when it was read. The branch stood at commit 5e7b98c9faaf, and the SHA-256 of the note began with 961c467437e1. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate run that took no part in the note and did not see the report of reader b
other vendor: no. Writer and reader are the same model, so they can share blind spots.
claim: (A) PA proves, for every k ≥ 3, that FC(k+1) implies F(k), with a table of at most B(s,m) elements, where m is the number of 4-element subsets of k+1 marks; FC(4) implies F(k) for k ≤ 2; F(k) implies FC(k) for every k. Neither ACA₀ nor its conservativity over PA is used. (B) For every set theory T that contains Zermelo set theory and has a Σ₁ list of axioms, PA proves: for every code σ of a prenex Σ₁ sentence, T proves that σ read on ω is equivalent to B_σ. Hence PA proves that the Lean reflection sentence for T is equivalent to R(T) for prenex Σ₁ sentences.
verdict: holds with repairs named

Part A, with Corollaries 4 and 5, holds as written. The repairs are all in part B. They are small: two missing cases in an induction, one missing sentence about shifted terms, and one wording in §0. No false step was found.

## What was read

The whole note and the whole of [finiteness_check.py](../../results/f/words-and-cuts/finiteness_check.py). For the statements and the argument that is repaired: [F.md](../../results/program/quantifier-tradeoffs/F.md), [Terms.md](../../results/f/words-and-cuts/Terms.md) §1, the finite question in [the page on Full-Domain Triples](../../results/f/full-domain-triples/README.md#the-finite-question), [the page for FC](../../principles/fc.md), [PA](../../definitions/peano-arithmetic.md), and the two earlier summaries that the note names.

For part B, in the Lean project: `Truth.lean`, `Reflection.lean`, `ConcreteReflection.lean`, `SetSyntax.lean` and `Omega.lean` in full, and the definitions of `Iteration.number`, `zfReflection` and `diagonalReflection`.

For the clauses that the note takes on trust, four source files of the public library *Foundation* (FormalizedFormalLogic, GitHub), at the commit b06643305a1c that the project pins: `PartialTruth/General.lean`, `PartialTruth/Bounded.lean`, `PartialTruth/TermVal.lean` and `Syntax/Formula/Bounded.lean`, and also `Syntax/Formula/Hierarchy.lean`. They were read through a web tool that extracts statements from a page, not as raw files.

## Checked: part A

**Base theory.** This was the main question.

- §2. "σ extends to a solution at every stage" is Π₁, because the length and the values of a solution can be bounded. The choice of the largest N_c is bounded collection. λ(n) is the lexicographically least good sequence of length n, and it is coherent, so h is a total function with a Δ₂ graph. No set is formed.
- §3. The relation ∼, the set A, its product and val are fixed formulas in h. The two inductions on the depth of a context are instances of PA's scheme. The set of used colors is a bounded definable set, so it has a code, and a strictly increasing map of it to itself is the identity.
- §§4 to 6. "For every w, if A_w has at most r ordinary levels, then …" quantifies over the number w and over codes of paths or lists. It is one arithmetical formula, with s, m and the marks as parameters. Every image used in an induction step is A_{wp} with p in A_w, so it is in the family. This closes the gap in the earlier text. Nonstandard k, s and m cause no difficulty.

**§3.** I derived each step again. In step 3 the top color itself is among the used colors, and the strict inequality also covers that case. In step 4 the left case uses the induction hypothesis twice, with the top terms t and (tu)t. Steps 1 and 5 make the class of e exactly the set of top terms.

**(L1) to (L7).** I rebuilt all of them from distributivity and (H1) to (H3).

- (L2) is complete. The order is: w′ is not e, then δ(w′) < δ(y), then U_{w′}(y) = e, and only then U_{w′} = U_yU_x. There is no circle.
- (L4) applies (L3) to the pair Hx, x. The needed hypothesis H(Hx) ≠ e follows from (L1).
- (L6) needs x and p in the same image A_w, and it is used only in that way.

**Lemma 1.** In case 2 the suffix lies in the image under x_i, and its new multipliers x_iy_j lie there as well. This uses x_jx_i = e, which is (L6) for p = x_j. The count (2^r − 1) + 1 + (2^r − 1) is right. A path of length 0 and the case r = 0 agree with the bound 0.

**Lemma 2 and Theorem 3.** In (a), if the left factor is e, the value is the right factor, and otherwise the path grows by one. In (b) and (c), the code of an element is its rank in an image that has at most B(r,m) elements by the induction hypothesis. The sequence determines the path. The case m = 0 gives the trivial table. I derived the closed bound again. It uses m ≥ 1 and B(s−1,m) ≥ 2m+1 ≥ 3 for s ≥ 2.

**§7.** For k ≥ 3 each index i < k lies in a 4-element set that contains k, and is not its largest member. So c_i is the color of a term. The triple rule uses q_{ijlk}, and the quadruple rule uses q_{ijlr} with r < k. Every element of A is the value of a term, so the condition on all terms gives the condition on all elements. In the direction from F to FC the top level of the table contains only e, since U_e is the identity. That is what (C1) needs.

**Corollary 4.** It is the contrapositive of the proof, which works for fixed s and fixed marks, together with bounded collection over the finitely many choices of marks.

**Corollary 5.** In Terms the marks are colors of letters, so they may differ from stage to stage. That does no harm, because §2 needs only s there. The derivation of (C1) is right: U_t z′ is top exactly when z′ is top, and U_t(zt) ≡ U_{at}(at). Some term is top because U_x x is. The absence of e from the terms does not matter in Lemma 2(a).

## Checked: part B

**The Lean sentence.** `sentence syntaxTests (proofTest T)` says: if x codes a sentence, is prenex Σ₁, and T proves ∃v(N_x(v) ∧ Tr\*(v)), then partial truth holds of x. This is Lean(T) as the note writes it. `numCode` and `application` are primitive recursive in x and build the formula N_x in the way the note describes.

**Lemma 6** is the usual fact that T proves true Σ₁ statements, for a fixed formula. The induction on ρ is outside PA, and the case of a bounded universal quantifier needs collection for Σ₁ formulas. PA has it.

**(3), (4) and Lemma 7.** Each induction formula is arithmetical. Lemma 7 quantifies over all arities m inside the induction on the code. It must, because a quantifier raises the arity. Only finitely many fixed theorems are used inside T, each at numerals, so each step adds a bounded number of inferences to given proofs. Nonstandard codes and nonstandard arities are covered. A T-theorem about finitely many fixed axioms of Z is all that PA needs from "T contains Z".

**Theorem 8 and Corollary 9** follow as written from Lemma 7, apart from the findings below. (S5) is `truth_witness`, and it does hold in IΣ₁.

**The clauses taken on trust.** The note assumes (S1) to (S4) and the shape of bounded formulas, and says that it did not open the library. I looked. The library states the following as lemmas over IΣ₁.

- `termVal_bvar`, `termVal_zero`, `termVal_one`, `termVal_add`, `termVal_mul` are (S1).
- `eq_iff`, `lt_iff`, `neq_iff`, `nlt_iff` are (S2).
- `and_iff`, `or_iff` are (S3). The second one asks that both parts are codes of bounded formulas.
- `ball_iff`, `bex_iff` are (S4).

None of them has a condition on the length of the vector. So the assumption about the truth clauses is met. The assumption about the shape of bounded formulas is not quite met: see findings 1 and 2.

## Checked: small cases

- The script of the note ran in less than one second and gave every number in §11: 1, 2, 21 and 652 tables, of which 1, 1, 3 and 25 are kept, 183 images, 140 generating sets, and B(3,1) = 199623130729. No assertion failed.
- The script does not test (L2) or §3. I wrote a separate script for these. It lists all left-distributive tables on 1 to 4 labels (1, 9, 224 and 14067), without any condition about e, and all their colorings that satisfy (C2). There are 1, 11, 278 and 17259 such colorings, and most of them have more than one top label. In each it tested the derivation of (C1) in Corollary 5, steps 3 to 5 of §3, and (L2) with the identity U_{w′} = U_yU_x in the quotient. No test failed. This is a test of small cases, not a proof.

## Not checked

- The Lean proofs, and any build. `f_implies_zf_reflection` and `f_implies_diagonalReflection` are taken as reported.
- The sketch in §10 about Σ₁ sentences that are not prenex. The note gives it as a sketch, and the verdict does not cover it.
- The library files were seen only as extracts, as said above.

## Findings

1. Place: §8, "Formulas", and the cases in the proof of Lemma 7 (§10).
   Problem: two cases are missing. In the library the codes of bounded formulas also include the constants ⊤ (true) and ⊥ (false). The Lean sentence speaks about all its prenex codes, so codes such as "∃y (y < y ∨ ⊥)" are among them. As written, Lemma 7 does not cover them, and §8 assumes that the library has only the formulas described there.
   Repair: add ⊤ and ⊥ to the formulas, translate each to itself, and add to (S3): Sat(w, ⊤) holds and Sat(w, ⊥) fails. The library has both as lemmas (`verum`, `falsum`). The two new cases of Lemma 7 are then immediate.

2. Place: §10, Lemma 7, the case "for all x < t, φ".
   Problem: the note treats the bounded quantifier as one building step whose bound t has the outer arity. The library codes it as an ordinary quantifier in front of "not x_0 < t′, or φ", where t′ is t with its variables moved up by one. So for the library's codes one has to know that t′ has the same value as t. The note says only that differences of spelling are equivalences that T proves. For nonstandard codes this again needs an induction inside PA.
   Repair: one sentence. PA proves, by induction on the term t, that T proves t′\*(v; y, x⃗) ↔ t\*(v; x⃗). Or apply (4) to t′ and the vector y::w, and use the library's lemma `termVal_termBShift`, which says that the value of t′ at y::w is the value of t at w. The same holds for "some x < t".

3. Place: §0, Theorem B, last sentence.
   Problem: R(T) is explained as "every Σ₁ sentence whose reading on ω is provable in T is true". In §8 and in Corollary 9, R(T) speaks only about prenex Σ₁ sentences, and §10 treats the others in a sketch. So §0 claims slightly more than is proved.
   Repair: write "every prenex Σ₁ sentence" in §0. If [the page for F](../../principles/f.md) quotes the result, it should use the same words.

4. Place: §8, the paragraph after (S5), and §12, fifth item (not an error).
   The note says that the library was not compared. It can now cite the lemma names above, and replace the assumption by a reference, once the writer has read them in the source.

5. Place: the opening comment of `finiteness_check.py` (not an error in the mathematics).
   Problem: it speaks of "sections 3 to 5" and "level facts (1)-(5)". In the note these are §§4 to 6 and (L1), (L3) to (L7). (L2) is not tested, and §11 does not claim it is.
   Repair: correct the comment, and if wanted add (L2) as one more assertion.

## What the result depends on

- Part A: nothing outside the note except the two statements.
- Part B: the truth clauses of the library named above, and for the remark "What this gives for F" the two Lean theorems, which are Lean-checked as reported by the source.
- The earlier gap in [F.md](../../results/program/quantifier-tradeoffs/F.md), and the same gap in [Terms.md](../../results/f/words-and-cuts/Terms.md) §1, is closed by part A, by the repair that the earlier summary proposed.

## Status

The note stays draft. I changed nothing in it. The findings touch part B only, so after a second look at those three places nothing in this report stands against the whole note.
