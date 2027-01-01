# Report: Do the Lean theorems about F say what the prose says?

Written by Claude (claude-opus-5-6) on 2026-12-31 from `principles/f.md` and the Lean package `lean/cardinals/` at commit 281dfd22b6dc. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated) for the Lean files; Claude (claude-opus-5-6) for the principle page
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work
other vendor: yes for the Lean files; no for the principle page, which was written by the same model as the reader
claim: The Lean theorems `twoHuge_proves_F`, `zfc_H2_implies_F`, `f_implies_zf_reflection` and `f_implies_diagonalReflection` state what the principle page says: ZFC with one measure of 2-huge type proves F, and PA proves that F implies reflection for ZF and for ZFC with the diagonal Mahlo assertion.
verdict: holds with repairs named

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

Count: 0 errors, 1 gap, 4 minor points. This report compares statements and definitions. It does not judge the Lean proofs. Lean was not run here, so "Lean-checked" means "as reported by the source" throughout.

## The claim in my own words

1. **F.** For every n there is a finite set with an operation and an element e. The operation satisfies e∗x = x, x∗e = e and left distributivity. The relation "applying row x three times to y gives e" is a total preorder. There are n labels of strictly increasing level, all below e. Every three marks are visited by some x, x∗x, x∗(x∗x). Every four marks a < b < c < d have such an x for a, b, c that also keeps x∗y below d for all y below c. Lean has this as `Table` and `Table.IsF`, and as one arithmetic sentence `F`.
2. **Upper bound.** From ZFC and the sentence `H2` there is a formal derivation of F read on the set ω of the theory. `H2` says that one ultrafilter of 2-huge type exists.
3. **Lower bounds.** From PA there is a formal derivation of "F implies `zfReflection`" and of "F implies `diagonalReflection`". Each conclusion is one arithmetic sentence. It says that coded proofs in the theory are right about Σ₁ facts of arithmetic.

## Checked

Files are under `lean/cardinals/Cardinals/`.

**F on ordinary numbers.** `Table` and `IsF` (`Triples/Basic.lean`, lines 11 to 45) agree with the page clause by clause.

- The exponent is 3. `le x y` is "L_x³(y) = e". Reflexivity is a separate field, but totality already gives it.
- "Same level" is `tie`. "Below" is the negation of the reverse comparison, which is right for a total preorder.
- Marks are representatives `Fin n → Fin k` in strictly increasing order. This is the same as choosing n distinct levels, because both rules depend only on levels.
- The triple rule includes triples that end at the last mark. The witness of the second rule may depend on the quadruple, and y ranges over all labels.
- `F_iff` (`Triples/Standard.lean`, line 88) says that the sentence `F` is true in the ordinary numbers exactly when these tables exist for every n. For n = 0 the one-element table works.

**F inside a theory.** The sentence is ∀n ∃w with a bounded matrix (`Arithmetic.lean`, `Presentation.sentence`; `Triples/Codes.lean`, `checkDef`). I read `Valid`, `Marks`, `TripleRule`, `Quads`, `Fourth` and `Data` in `Codes.lean` against the same clauses. The argument order is right: slot 0 is the witness bound and slot 1 is n. Default values of the lookup function do no harm, since every law is tested on the decoded values. `sentence_iff` (`Triples/Statements.lean`, line 32) gives the reading in every model of IΣ₁, so F has its intended coded meaning inside PA too.

**Small case.** I wrote a short script with the Lean definitions. On the Laver table on 0 to 31 without the label 1, with exponent 3 and marks 3, 2, 4, 16 (levels 0, 1, 2, 4), all table laws hold. The levels are the exponents of 2. The four triples have witnesses {9, 17, 25}, {13}, {3}, {2}, and row 17 passes the second rule. This agrees with the example on the page. With the label 1 kept, the laws of `Table` fail. The one-element table passes with no marks.

**The measure axiom.** `Huge.Witness` and `H2` (`Triples/Huge.lean`, lines 21 to 142) ask for uncountable cardinals k < l < n and an ultrafilter U on the full power set of n. U is proper, closed under intersections of fewer than k members, fine and normal. It contains the set of x with x of order type l and x ∩ l of order type k.

- I checked by hand that the embedding definition of 2-huge on the page gives such a U. Put n = κ₂, l = κ₁, k = κ, and let U be the family of X ⊆ P(n) with j[n] in j(X). The closure of M puts j[n] in M. Its order type is n = j(l), and j[n] ∩ j(l) = j[l] has order type l = j(k). Fineness, normality and completeness follow directly.
- I sketched the converse through the ultrapower. The class of the identity is j[n], so j(k) = l and j(l) = n. Completeness and j(k) > k make k the critical point. From memory, this is the standard characterization of n-huge cardinals in Kanamori's book. I did not look it up.
- So `H2` is a fair form of "one 2-huge cardinal", with witnesses inside the theory.

**The upper bound theorems.** `twoHuge` is ZFC with the one sentence `H2` added (`Triples/Upper.lean`, line 21). The conclusion is the translation of the whole sentence F, not one instance at a time. `zfc_H2_implies_F` puts `H2` in the sentence. No soundness assumption and no standardness assumption on ω occurs. The translation (`Omega.lean`) uses the set ω, ∈ for <, equality for equality, ∅ for 0, its successor for 1, and the usual recursions for + and ·.

**Reflection, outside PA.** `ArithmeticReflection T` (`Arithmetic.lean`, line 72; `Bounds.lean`, line 13) says: for every Σ₁ sentence σ, if T proves σ read on ω, then σ is true. That is the page's R(T), stated in Lean's own logic. `zfReflection_iff` and `diagonalReflection_iff` prove that the two arithmetic sentences are true in the ordinary numbers exactly when this holds.

**Reflection, inside PA.** `f_implies_zf_reflection` and `f_implies_diagonalReflection` are single derivations in PA with no side hypothesis. `EnumerationClosure` is a hypothesis of an earlier reduction. It is supplied by the theorem `enumerationClosure`, so it does not remain in the final statement. The provability predicate covers all coded proofs of a model, nonstandard ones included. The coded axioms of Separation and Replacement are recognized for every internal formula code (`Triples/AxiomTests.lean`, `sepTest_iff`, `replTest_iff`). The axiom class of the diagonal theory splits into ZF, Choice and the one extra sentence (`Triples/ConstructProof.lean`).

**The diagonal theory.** I read `Inaccessible` and `Club` (`Triples/Iteration.lean`), `StrongThrough` (`Triples/SequenceStrong.lean`) and `strongAssertion` (`Triples/SequenceStrongAssertion.lean`) against `definitions/diagonal-mahlo.md` and `definitions/inaccessible.md`.

- `Inaccessible` is right: ω is below k, short maps into k are strictly bounded (so k is regular and not a successor), and power sets of smaller sets inject into members of k.
- `Club` is right: closure is tested only at nonempty points where the set is cofinal, and these are limit points.
- `unfold_strongThrough` states exactly the recursion for D(κ, α) in the definition, for ordinals. Clubs range over all sets of the model.
- Lean's `StrongSuccess` has one clause more than the definition page: unboundedly many γ < κ with D(γ, γ). It follows from the club clause applied to κ itself, so nothing is gained or lost.

**Consistency.** `f_implies_con_zf` concludes that no coded ZF proof of falsity exists. That is the page's sentence.

I searched the Lean sources of this package for `sorry`, `axiom`, `opaque`, `native_decide`, `unsafe` and `implemented_by`, and found none. The wrapper `reflection-lake.sh` changes two proof lines of a dependency and no statement.

## Not checked

- No Lean build and no proof terms. The build and the axiom reports are the source's.
- The library Foundation at its pinned commit is not in the repository, and I did not read it. Taken on trust: satisfaction, derivability, the arithmetized `Provable` and `provabilityPred`, relativization in `DirectTranslation`, partial truth, the names of the theories PA, IΣ₁, Z, ZF and ZFC, the axiom of choice, and the set predicates `IsOrdinal`, `CardLE`, function sets, `value` and `range`. I did see the list of basic axioms repeated in `basic_finite` and the two schemes in `Triples/SchemaBodies.lean`. They are the usual ones.
- Mathlib likewise.
- Files that the proofs use and I did not open include `Triples/Extraction.lean`, `TreeAdmission.lean`, `TreeCardUpper.lean`, the ultrapower files, `InnerApplication.lean`, `InnerModel.lean`, `ConstructPackedTruth.lean`, `ConstructCollect.lean` and everything behind them. They bear on the proofs, not on the meaning of the statements above.
- The paper bounds on the principle page.
- I did not open any other report on this claim.

## Findings

1. **Gap.** Place: `principles/f.md`, section "Definitions", entry R(T), together with the rows "PA proves: F implies R(ZF)" and "PA proves: F implies reflection for ZFC with an unbounded diagonal Mahlo iteration". The Lean side is `Triples/Reflection.lean`, `sentence`, and `Triples/ConcreteReflection.lean`, `proofTest` and `reflection_iff`.
   Problem: The page defines R(T) as the arithmetic sentence "every Σ⁰₁ sentence proved by T is true". The Lean sentence is different in form. It says: for every code x of a Σ₁ sentence in prenex form (one unbounded existential quantifier, then a bounded formula), if T proves "the partial truth predicate holds of the numeral x", read on ω, then the partial truth predicate holds of x. Lean proves that the two forms agree in the ordinary numbers (`reflection_iff`). It proves in IΣ₁ that the page's form follows for each fixed ordinary σ (`direct_local`, `tests_equivalent`). It does not prove inside PA that the two forms agree for all coded σ at once. The results are stated as theorems of PA, and truth in the ordinary numbers does not let one exchange two sentences there. So the page's sentence, taken literally, needs one more step that is not in Lean and is not mentioned on the page.
   Weight: I expect the step to be routine. PA should prove that for every coded Σ₁ sentence σ, weak arithmetic proves that σ implies "σ is true" for partial truth, and that the translation to ω carries this proof over. The Lean form is also uniform Σ₁ reflection applied to the universal Σ₁ formula, a usual definition. The Lean result is therefore not weaker than intended, and the consequence Con(ZF) is proved separately.
   Repair: say on the page which sentence Lean uses, that it agrees with the gloss in the ordinary numbers and for each fixed σ inside IΣ₁, and that the uniform agreement inside PA is a standard paper argument. `REFLECTION.md`, section "The choice of proof predicate", already describes the Lean sentence and can be linked. A Lean proof of the uniform agreement would close the point fully.

2. **Minor.** Place: `principles/f.md`, first table of "Status and bounds", row "ZFC + H(2) proves F".
   Problem: The row describes H(2) only as "one normal measure of 2-huge type". The page defines 2-huge by an embedding. It does not say that Lean has no theorem linking the two forms. `definitions/n-huge.md` does say that the agreement is taken as standard, but it gives no source.
   Repair: write out the measure in one sentence, or link `definitions/n-huge.md` from the row, and cite a published proof of the equivalence there.

3. **Minor.** Place: `principles/f.md`, table "What F implies: Lean", first row ("The arithmetic sentence F means exactly the finite statement").
   Problem: `F_iff` gives this only for the ordinary numbers. The other rows use F as a hypothesis inside PA, and the upper bound uses it on the ω of a set theory. What justifies those uses is `Code.sentence_iff` and `Internal.realizes_iff`, which the row does not name. They give the coded form of the finite statement. That ZFC proves this coded form equivalent to the statement about finite sets is routine, but is not a theorem in Lean.
   Repair: add "in the ordinary numbers" and name `Code.sentence_iff` for models of IΣ₁.

4. **Minor.** Place: `definitions/diagonal-mahlo.md`, "The diagonal assertion".
   Problem: The prose leaves out the second of the three clauses in the Lean formula. The clause is redundant, but a reader who compares the two will stop there.
   Repair: add that Lean also lists the case C = κ separately.

5. **Minor.** Place: `lean/README.md`, "Not proved", first item ("whether ZFC proves F: open"), and the first sentence of "Status and bounds" in `principles/f.md`.
   Problem: This is out of date beside the theorem discussed here. If ZFC proved F on ω, then by `f_implies_con_zf` it would prove Con(ZF). Since Con(ZF) gives Con(ZFC) by a finite argument, ZFC would be inconsistent. The last section of the principle page already says so.
   Repair: write "ZFC does not prove F if ZFC is consistent" in both places, and keep "open" for the truth of F.

## What I verified independently

- The example table, by a script written for this report from the definitions in `Basic.lean`.
- The passage from a 2-huge embedding to the measure in `H2`, by hand, and the converse in outline.
- That D(κ, 1) is the Mahlo property, that `Club` and `Inaccessible` have no wrong edge cases at successors or at the empty set, and that the extra clause of `StrongSuccess` is redundant.
- No published theorem was looked up on the web.

## What the result depends on

- The Lean package `lean/cardinals/`, with status "Lean-checked" as reported by the source. It has not been built in this repository.
- The library Foundation at the commit named in `lean/cardinals/lake-manifest.json`.
- For the words "2-huge cardinal" in place of "measure of 2-huge type": the standard equivalence of the two forms.
- For R(T) in the page's wording inside PA: the step named in finding 1.

## Confidence

High, about 95 percent, that the Lean definitions of F, of the measure axiom and of the diagonal assertion match the prose. About 90 percent that finding 1 is the only real difference between the statements and the page. These would change my mind: a definition in Foundation that differs from its name, above all in `DirectTranslation`, `partialTrue` or the coded provability predicate; a failed build; or a Lean proof inside PA of the uniform agreement in finding 1, which would remove the gap.
