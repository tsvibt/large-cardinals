# Report: From Expression Colors to F inside PA, and the uniform step behind reflection in Lean (reader b)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [finiteness-in-PA.md](../../results/f/words-and-cuts/finiteness-in-PA.md). The note was not yet committed when I read it. Its SHA-256 begins 961c467437e1adc1, and that of its script 4a03c34ae0ef58b7. Not peer reviewed.

writer: Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), a separate job that took no part in the note and did not see the other report
other vendor: no. Writer and reader are the same model and may share blind spots.
claim: (A) PA proves that FC(k+1) implies F(k) for k ≥ 3, with at most B(s,m) elements, that FC(4) implies F(k) for k ≤ 2, and that F(k) implies FC(k). (B) For T containing Zermelo set theory with a Σ₁ list of axioms, PA proves that σ on ω and B_σ are equivalent in T for every code σ of a prenex Σ₁ sentence, so the Lean reflection sentence for T is equivalent to R(T).
verdict: holds with repairs named

Part A holds as written. Part B holds for the formulas that §8 describes. The library admits two more atoms, "true" and "false", so one easy case is missing before Corollary 9 speaks about the Lean sentence itself. I found no false step.

## Checked

I read the whole note and redid every step on paper.

**Definitions.**

- F(k) in §1 agrees with the [finite question](../../results/f/full-domain-triples/README.md#the-finite-question). FC(K) agrees with [the coloring note](../../results/program/quantifier-tradeoffs/F.md#the-question) and [the page of FC](../../principles/fc.md): one letter for each quadruple, palette and marks before the stage N.
- PA is used as [defined here](../../definitions/peano-arithmetic.md). B_n and the Lean sentence agree with `applyNumber`, `application` and `sentence` in the Lean files. That includes the recursion for numerals at nonstandard n in `SetSyntax.lean`.

**§2.** E is Π₁ after the length bound. Step 2 takes the largest of finitely many N_c, which is an instance of collection. λ(n+1) extends λ(n) by comparing in both directions. The graph of h is Δ₂, and no set is used.

**§3.** All five steps. In step 3 the map on used colors is well defined by step 2. In step 4 both cases lower the depth by one. The left case uses the induction hypothesis for two different top terms, t and (tu)t, and the formula quantifies over all top terms. The relation is a congruence, and the class of e is the set of top terms.

**§4.** (L1) to (L7). I recomputed each identity in (L2) from formula (2). In (L4) the failing element Hx has the smaller level b. In (L6), L_p keeps level M by (L1), and then U_p x would have level M and also be e.

**§§5 and 6.** Both induction formulas are arithmetical and quantify over the finite sequence w, so the induction really applies to A_{wp}, A_{w x_i} and A_{wx}. In Lemma 1 I checked i = 1, i = n and r = 0. In Lemma 2 the sequence determines the path without its multipliers, and j + 1 ≤ 2^{r+1} − 1 gives the stated sum, with one term to spare. The count ν is at most b − 1. The closed bound holds: the exponent is $2^{s(s+1)/2}-2^s+1$, and s = 0 and s = 1 are equalities.

**§7.** Every kept mark c_i with i < k is a color of q, qq or q(qq). This uses K ≥ 4. The last mark may be unused, and dropping it is right. Corollary 4 is the contrapositive with collection over the choices of marks. In Corollary 5 rule (C1) does follow from (C2) alone, and no constant e is needed.

**Part B.** Lemma 6, (3), (4), Lemma 7, Theorem 8 and Corollary 9. Each induction step adds a fixed number of instances of fixed theorems of T, besides the proofs given by Lemma 6 and by the induction hypothesis. So nonstandard codes cause no trouble. Nothing is circular: PA never uses that T is sound. T is fixed from outside, and only finitely many axioms of Zermelo set theory are needed in PA.

**The assumption (S1) to (S4).** The note leaves it open. I looked it up in the public source of the library Foundation (FormalizedFormalLogic, GitHub), at commit b06643305a1c, which the [manifest](../../lean/cardinals/lake-manifest.json) names. I used the files `PartialTruth/TermVal.lean`, `PartialTruth/Bounded.lean`, `PartialTruth/General.lean`, `Syntax/Formula/Bounded.lean` and `Syntax/Formula/Hierarchy.lean` under `Foundation/FirstOrder/Arithmetic/Bootstrapping`. I saw them through a tool that returns quoted passages, not as whole files.

- (S1) is `termVal_bvar`, `termVal_zero`, `termVal_one`, `termVal_add` and `termVal_mul`.
- (S2) is `eq_iff`, `neq_iff`, `lt_iff` and `nlt_iff`.
- (S3) is `and_iff` and `or_iff`. The second asks that both parts are bounded formulas, as the note does.
- (S4) is `ball_iff` and `bex_iff`, for the bound t moved up by one variable.

So these clauses hold for the library's own predicate. I did not see the line that fixes the models they are stated for. `Truth.lean` uses this predicate in every model of IΣ₁. The remaining difference is finding 1.

**Computations.**

- I read the script and ran it again, in 0.4 seconds. Its numbers are those of §11: 1, 2, 21 and 652 tables, 1, 1, 3 and 25 kept, 183 images, 140 generating sets, and 1, 3, 41, 199623130729 for B. The 183 images are pairwise different sets within each table.
- On the same tables I tested (L2), which the script leaves out, and (L5) for all pairs. No failure.
- I wrote a separate program for §3, which the script does not test. It lists all tables with e and the three laws on at most 4 labels, and every surjective coloring with (C2), up to the names of the colors: 1117 colorings. It does the same for all left distributive tables without e on at most 4 labels (1, 9, 224 and 14067 tables): 17549 colorings. In every case (C1) followed from (C2), and steps 2 to 5 held. The quotient had the top elements as one class, a left identity and right zero. (H3), (L2), (L5) and the path bound held in it. This covers the algebra behind Corollary 5. It is a test of small cases and not a proof.

## Not checked

- The Lean proofs, and any build. `f_implies_zf_reflection` and `f_implies_diagonalReflection` are taken as reported.
- The sketch on Σ₁ sentences that are not prenex (end of §10). It claims no proof.
- A formal derivation in PA.

## Findings

1. Place: §8, "Formulas", "The translation" and (S2); §10, Lemma 7, the list of cases.
   Problem: the note builds formulas from atoms and negated atoms only. In the library the constants ⊤ and ⊥ are formulas as well, and they are bounded (`IsBounded.verum`, `IsBounded.falsum`). So the Lean sentence also speaks about codes such as ∃y(⊤ ∧ y = 0), and Theorem 8 as written does not cover them. The assumption of §8 that the library's bounded formulas "are those described above" is not quite true. Corollary 9 for the Lean sentence needs the missing case.
   Repair: add ⊤ and ⊥ to the formulas, with ⊤\* = ⊤ and ⊥\* = ⊥. Add the clauses "Sat(w,⊤), and not Sat(w,⊥)", which are `verum` and `falsum` in the library. Lemma 7 gets one more case, which follows at once from these clauses and Lemma 6. Nothing else changes.

2. Place: §8, (S4), and §10, Lemma 7, the case "for all x < t".
   Problem: minor. In the library the code of "for all x < t, φ" is the code of ∀(¬(x₀ < t′) ∨ φ), where t′ is t with its variables moved up by one. The note treats t as a term of the outer arity and does not say how this fits the literal code.
   Repair: one sentence. t′\*(v; y, x⃗) and t\*(v; x⃗) are the same formula up to the names of variables, by induction on t. The library has the matching fact for values, `termVal_termBShift`. T then proves that the literal translation is equivalent to the one in the note.

3. Place: §8, the paragraph after (S5), and §12, the item on (S1) to (S4).
   Problem: minor. The assumption can now be replaced by a reference.
   Repair: cite the lemmas listed above, together with the repair of finding 1.

4. Place: §7, "F(k) implies FC(k)", the words "(C1) is xe = e".
   Problem: minor. (C1) speaks about every term with the last color. One also needs that e is the only element at its level.
   Repair: add that U_e is the identity, so e ≤ y means y = e.

5. Place: the opening comment of `finiteness_check.py`.
   Problem: minor. It uses an older numbering: "sections 3 to 5" and "level facts (1)-(5)". The note has §§4 to 6 and (L1) to (L7).
   Repair: change the comment, and say that (L2) is not tested.

## What the result depends on

- Part A: nothing outside the note.
- Theorem 8 and Corollary 9: standard facts about IΣ₁, and the truth clauses of the library as looked up above.
- The last paragraph on F: `f_implies_zf_reflection` and `f_implies_diagonalReflection`, Lean-checked as the source reports.
