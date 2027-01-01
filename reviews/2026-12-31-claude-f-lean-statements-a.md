# Report: Do the Lean theorems about F say what the prose says?

Written by Claude (claude-opus-5-6) on 2026-12-31 from [the page for F](../principles/f.md) and the Lean files named below at commit f7fa3ba3827b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated) for the Lean files and their guides; Claude (claude-opus-5-6) for the page
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work
other vendor: yes for the Lean files; no for the page, which another job of the same model wrote
claim: The Lean theorems `twoHuge_proves_F`, `zfc_H2_implies_F`, `f_implies_zf_reflection` and `f_implies_diagonalReflection` state what the page for F says they state.
verdict: holds as written

The verdict is about statements and definitions only. It is no evidence that the proofs are accepted: no build has run in this repository, and "Lean-checked" stays "as reported by the source". It is not a reading of the proofs, so it does not support the status "checked by a second reader" for any bound.

## The claim in my own words

1. F is one arithmetic sentence, "for every n there is a w that passes a bounded test". Over the ordinary numbers it says: for every n there is a finite table with a unit-like element e, left distributive, totally preordered by L_x³(y) = e, with n strictly increasing marks below e, in which every marked triple has a row and every marked quadruple has a row that is also controlled on all labels below the third mark.
2. ZFC plus the sentence H(2) derives the translation of F to the set ω. H(2) says that one ultrafilter of 2-huge type exists. ZFC also derives the single implication from H(2) to F.
3. PA derives "F implies R(ZF)", and "F implies R(T)", where T is ZFC plus one sentence that gives unboundedly many diagonal Mahlo cardinals. R(T) is one arithmetic sentence expressing Σ₁ reflection for T.

## Checked

**The tables** ([Basic.lean](../lean/cardinals/Cardinals/Triples/Basic.lean)). I compared each clause of `Table` and `Table.IsF` with the quoted statement.

- The three laws agree. `le x y` is L_x³(y) = e, in the same direction as the prose. Reflexivity, transitivity and totality are required.
- `lt x y` is "not y ≤ x", which is strict order in a total preorder. `tie` is equality of levels.
- `Marked` puts every mark below e and makes the marks strictly increasing. This is "k distinct levels below ∞", listed in order.
- `three` is rule 1. `live x c d` is rule 2, over every label y of the table with level below c. The witness is chosen after the quadruple. The triple rule is separate, so triples that end at the last mark are covered. For n ≤ 2 both rules are empty, and for n = 3 the second is.

**The arithmetic sentence** ([Codes.lean](../lean/cardinals/Cardinals/Triples/Codes.lean), [Statements.lean](../lean/cardinals/Cardinals/Triples/Statements.lean), [Standard.lean](../lean/cardinals/Cardinals/Triples/Standard.lean)).

- `F` is the sentence for the flag `false`, which selects exponent three, the triple rule and the interval rule. The flag `true` gives Q. They are not exchanged.
- I read `Valid`, `Marks`, `Triple`, `Fourth`, `TripleRule`, `Quads` and `Data` against `IsF`, clause by clause. They agree. Closure of the carrier is tested. Each formula is tied to its predicate by an instance that Lean has to prove in every model of IΣ₁, so a slip in the order of variables would not pass.
- The sentence is ∀n ∃w with a bounded matrix. `F_iff` has no hypothesis, and its right side is the finite statement with carriers `Fin k`. The case k = 0 cannot occur, because e is an element.

**The upper bound** ([Huge.lean](../lean/cardinals/Cardinals/Triples/Huge.lean), [Upper.lean](../lean/cardinals/Cardinals/Triples/Upper.lean), [TwoHuge.lean](../lean/cardinals/Cardinals/Triples/TwoHuge.lean), [Omega.lean](../lean/cardinals/Cardinals/Omega.lean)).

- `H2` asks for uncountable cardinals κ < λ < ν and an ultrafilter U on the full power set of ν. U is proper, κ-complete, fine, closed under diagonal intersections of length ν, and contains the set of all X ⊆ ν with X ∩ λ of order type κ and X of order type λ.
- This matches the definition on [the n-huge page](../definitions/n-huge.md) and in [TRIPLES.md](../lean/cardinals/TRIPLES.md). I checked by hand that it is the right form. From a 2-huge j, the sets X with j''ν ∈ j(X), where ν = j(j(κ)), give such a U. Conversely, in the ultrapower by U the seed is j''ν. The two order types then give j(κ) = λ and j(λ) = ν, completeness gives critical point κ, and j''ν in the target gives closure under ν-sequences.
- `twoHuge` is ZFC with that one sentence added. `Omega.translation` sends number quantifiers to ω, order to membership, and plus and times to the recursive operations on ω. Both theorems are derivations in the set theory, not statements about true arithmetic. They have no hypothesis.

**The reflection sentences** ([Reflection.lean](../lean/cardinals/Cardinals/Triples/Reflection.lean), [ConcreteReflection.lean](../lean/cardinals/Cardinals/Triples/ConcreteReflection.lean), [FreeAxioms.lean](../lean/cardinals/Cardinals/Triples/FreeAxioms.lean), [InnerLower.lean](../lean/cardinals/Cardinals/Triples/InnerLower.lean), [InnerConsistency.lean](../lean/cardinals/Cardinals/Triples/InnerConsistency.lean)).

- `sentence syntaxTests (proofTest T)` says: for every code x of a prenex Σ₁ sentence, if T proves "the partial truth predicate, read in ω, holds of the numeral x", then partial truth holds of x. This is uniform Σ₁ reflection, stated through a universal Σ₁ formula. It is one Π₂ sentence, and its quantifier covers nonstandard codes.
- `zfReflection_iff` and `diagonalReflection_iff` say, without hypotheses, that over the ordinary numbers these sentences mean: every arithmetic Σ₁ sentence whose translation T proves is true. All Σ₁ sentences are covered, not only prenex ones.
- The sentence speaks about the intended axioms. The axiom tests ([AxiomTests.lean](../lean/cardinals/Cardinals/Triples/AxiomTests.lean)) recognize Separation and Replacement by their form, with parameters, and not by a trick definition. The instance used for ZF is built from the finite part, Separation and Replacement. ZF has no Choice here.
- `f_implies_zf_reflection` and `f_implies_con_zf` have the form 𝗣𝗔 ⊢ F 🡒 …, with no further hypothesis.

**The diagonal Mahlo theory** ([SequenceStrong.lean](../lean/cardinals/Cardinals/Triples/SequenceStrong.lean), [SequenceStrongAssertion.lean](../lean/cardinals/Cardinals/Triples/SequenceStrongAssertion.lean), [ConstructStrong.lean](../lean/cardinals/Cardinals/Triples/ConstructStrong.lean), [ConstructInternal.lean](../lean/cardinals/Cardinals/Triples/ConstructInternal.lean), [ConstructEnumeration.lean](../lean/cardinals/Cardinals/Triples/ConstructEnumeration.lean), and the definitions of `Inaccessible` and `Club` in [Iteration.lean](../lean/cardinals/Cardinals/Triples/Iteration.lean)).

- `Inaccessible` is: an ordinal above ω, regular (every function from a smaller ordinal is bounded), and a strong limit. Regularity rules out successors and non-cardinals. With Choice this is the usual notion.
- `Club` tests closure at nonzero limit points below κ. Zero and successors cannot pass its cofinality test, so this is the usual notion.
- `StrongThrough` is given by a set of pairs. `unfold_strongThrough` states the recursion D(κ, α) exactly as [the definition page](../definitions/diagonal-mahlo.md) does.
- `strongAssertion` has three clauses. The definition page gives the first and third only. This is the same statement: the second is the third applied to the club C = κ.
- The prose calls κ Mahlo if every club contains an inaccessible. Lean asks for unboundedly many in each club. These agree, because a tail of a club is a club.
- `diagonalTheory` is literally ZFC with `strongAssertion` added. `EnumerationClosure` is a hypothesis of `diagonal_of_enumerationClosure`, but it is proved by `enumerationClosure`, so the final theorem `f_implies_diagonalReflection` does not assume it. Here the page is right and the atlas data is out of date.

**Small case.** With a short script of my own I built the classical Laver table on residues 0 to 31, deleted label 1, and tested the Lean definition literally. All laws hold on the 31 labels, and the order is that of the exponent of 2. With marks at levels 0, 1, 2, 4 the rows for the four triples are 9, 17 or 25; then 13; 3; 2. Row 17 passes the interval rule. This agrees with the example on the page.

**Text search.** In the folder `Cardinals` I found no `sorry`, no `axiom` declaration and no `native_decide`. This is a search of the text, not a check by Lean. The build wrapper changes two lines in Foundation. Both are proofs, and no statement changes.

## Not checked

- No proof was read for correctness. That includes the proof of `LocalTreeComparison` used by the upper bound and everything behind `enumerationClosure` and `internal_model`.
- No build was run.
- The library Foundation is not in this repository, and I did not read it. I trusted its definitions of ZF and ZFC, PA, provability, the coded proof predicate, the partial truth predicate, set-theoretic ω, and direct translations. The package restates part of this: `basic_finite` shows that the finite axioms lie in a listed set of usual ones, and `sep_mem` and `repl_mem` identify the two schemes. It does not show that every listed axiom is present.
- The equivalence of the measure form with the embedding form of 2-huge is standard. I checked it in outline and did not look it up. It is not in Lean.
- The soundness theorems in `ConstructLower.lean` were not part of this claim.

## Findings

No errors and no gaps. Five minor points. None makes a Lean statement differ from the claim.

1. Place: [f.md](../principles/f.md), "Definitions", the entry for R(T).
   Problem: minor. The prose says "every Σ⁰₁ sentence proved by T is true". The Lean sentence quantifies over prenex codes, and the thing T must prove is partial truth of the code, not the sentence itself. Lean proves the two forms equivalent over the ordinary numbers (`reflection_iff`), and in IΣ₁ for each single standard sentence (`tests_equivalent`, `direct_local` in [LocalReflection.lean](../lean/cardinals/Cardinals/Triples/LocalReflection.lean)). I found no single theorem of PA that states the equivalence for all codes at once. That is a standard fact, but it is used silently when the PA theorem is read as the sentence in words.
   Repair: one sentence on the page that says this.
2. Place: [f.md](../principles/f.md), "What F implies: Lean", the row for `F_iff`.
   Problem: minor. "Means exactly the finite statement" is proved for the ordinary numbers. The theorems inside PA and ZFC use the coded sentence in all models. That the code is the right one there rests on reading `Codes.lean`, which I did.
   Repair: add "over the ordinary natural numbers".
3. Place: [f.md](../principles/f.md), "What suffices for F", the row for H(2).
   Problem: minor. The page does not define H(2), and does not say that the step from "a 2-huge cardinal" to H(2) is outside Lean. The n-huge page says so.
   Repair: link the definition on the n-huge page and add "the equivalence with the embedding form is standard and not in Lean".
4. Place: [lean/README.md](../lean/README.md), "The two principles in brief", the paragraph on F.
   Problem: minor. The summary gives rule 1 only. Without the interval rule it describes P. It does point to the exact rules.
   Repair: add the interval rule in a few words.
5. Place: [site/data/catalog.js](../site/data/catalog.js), the Lean entry for F that begins "F gives external arithmetic Σ₁ soundness".
   Problem: minor. It says that the single PA proof still needs `EnumerationClosure`. The Lean file states and proves that lemma. The page already lists this disagreement, but the site text claims less than the Lean file does.
   Repair: update the entry once a build has confirmed the file.

## Confidence

High, about 95 percent, that the statements match the prose, given the usual meaning of the Foundation definitions. What would change it: a Foundation definition that is not the usual one, above all of ZF, the coded proof predicate or the partial truth predicate; or a build that fails or reports an unexpected axiom.

## What the result depends on

- The reported build of the package `cardinals`, which has not been repeated here ([build state](../lean/README.md#build-state)).
- The measure form of 2-hugeness, for the reading "one 2-huge cardinal".
