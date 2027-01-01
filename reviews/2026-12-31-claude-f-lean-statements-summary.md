# Summary of two reports: Do the Lean theorems about F say what the prose says?

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-f-lean-statements-a.md), [report b](2026-12-31-claude-f-lean-statements-b.md), [the page for F](../principles/f.md) and the Lean files named below, at commit f7fa3ba3827b. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated) for the Lean files; Claude (claude-opus-5-6) for the page
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes for the Lean files; no for the page
claim: The Lean theorems `twoHuge_proves_F`, `zfc_H2_implies_F`, `f_implies_zf_reflection` and `f_implies_diagonalReflection` state what the page for F says they state.
verdict: holds with repairs named

No error was found. One gap stands. It lies between the words on the page and the Lean sentence, not inside a Lean theorem. Five minor points stand. The verdict is about statements and definitions. Nobody here read the Lean proofs or ran a build.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 |
| b | Claude (claude-opus-5-6) | holds with repairs named | 0 | 1 | 4 |

Both readers are the same model from one vendor, and so is the writer of this summary. They do not count as independent readers. When reports disagree, [the rules](README.md#more-than-one-report) keep the lower verdict. My own check also supports it.

## The one disagreement: the sentence R(T) inside PA

Both reports describe the same facts (a1, b1). Report a calls the point minor. Report b calls it a gap. **I judge that it stands as a gap, with a routine repair.**

- **The page** says that R(T) is one arithmetic sentence: every Σ⁰₁ sentence proved by T is true. It then says that PA proves "F implies R(ZF)", and the same for the diagonal Mahlo theory.
- **Lean** uses another sentence. It is `sentence` in [Reflection.lean](../lean/cardinals/Cardinals/Triples/Reflection.lean) with `proofTest` from [ConcreteReflection.lean](../lean/cardinals/Cardinals/Triples/ConcreteReflection.lean). It says: let x code a Σ₁ sentence in prenex form (the unbounded quantifier comes first). If T proves "partial truth holds of the numeral x", read on ω, then partial truth holds of x. So T proves a statement *about* the code x, not the sentence that x codes.
- **What Lean proves about the difference.** The two forms agree over the ordinary numbers (`reflection_iff`). For each single ordinary Σ₁ sentence, IΣ₁ proves that the Lean sentence gives the page's form (`direct_local` in [LocalReflection.lean](../lean/cardinals/Cardinals/Triples/LocalReflection.lean)).
- **What is missing.** There is no proof inside PA that covers all codes at once, nonstandard ones included. The results are theorems of PA, so agreement over the ordinary numbers is not enough to exchange the sentences. The project's own guide says that this comparison is left open in Lean ([REFLECTION.md](../lean/cardinals/REFLECTION.md#the-choice-of-proof-predicate), end of the second paragraph after the formula).

**Why it is routine.** This sketch is mine and has the status draft. PA has to prove: for every code of a prenex Σ₁ sentence σ, T proves that σ on ω implies "partial truth holds of the code of σ" on ω. For bounded formulas, T proves the usual clauses of partial truth once, for all codes. PA then builds the T-proof for a given code by induction on its subformulas. This is the standard argument.

**What does not depend on it.** The Lean sentence is itself a usual form of uniform Σ₁ reflection. Consistency of ZF is a separate theorem, `f_implies_con_zf`, about the ordinary proof predicate. By `direct_local` with a false sentence, the consistency of the diagonal Mahlo theory follows too. So the strength reported on the page is not in doubt.

**Repair.** Say on the page which sentence Lean uses, and that its agreement with the sentence in words, for all codes inside PA, is a standard argument on paper. The same gloss is in [lean/README.md](../lean/README.md#words-used-in-the-tables). A Lean proof of the uniform step would close the point fully.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **`F_iff` is about the ordinary numbers** (a2, b3). Place: page for F, first row of "What F implies: Lean". Inside PA and ZFC the coded sentence is used. Its reading there is given by `Code.sentence_iff` in [Statements.lean](../lean/cardinals/Cardinals/Triples/Statements.lean) and `Internal.realizes_iff` in [Upper.lean](../lean/cardinals/Cardinals/Triples/Upper.lean). Repair: add "in the ordinary numbers" and name these two.
2. **H(2) is not spelled out** (a3, b2). Place: page for F, row "ZFC + H(2) proves F". The page defines 2-huge by an embedding, and Lean uses a measure. The link between the two is standard, but it is not in Lean. Repair: link [the n-huge page](../definitions/n-huge.md), say there that the link is not in Lean, and cite a published proof.
3. **One clause is not mentioned** (b4). Place: [diagonal Mahlo](../definitions/diagonal-mahlo.md), "The diagonal assertion". Lean's `StrongSuccess` has a middle clause: unboundedly many γ below κ with D(γ, γ). It is the last clause for the club κ itself, so nothing changes. Report a saw this too, but did not list it. Repair: one sentence.
4. **"Whether ZFC proves F: open" is out of date** (b5). Place: [lean/README.md](../lean/README.md), "Not proved", first item. The same claim is in the main [README.md](../README.md), "What is open", which neither report names. If ZFC proved F, then by the Lean lower bounds ZFC would prove its own consistency. So ZFC does not prove F, if ZFC is consistent. This rests on theorems whose build is only reported by the source. Repair: say that, and keep "open" for F itself.
5. **Two texts lag behind the Lean files** (a4, a5). In lean/README.md, "The two principles in brief" gives the triple rule and leaves out the interval rule, so it describes P. In [catalog.js](../site/data/catalog.js), the entry on the diagonal Mahlo theory says that the PA proof still needs `EnumerationClosure`. [ConstructEnumeration.lean](../lean/cardinals/Cardinals/Triples/ConstructEnumeration.lean) contains a proof, and `f_implies_diagonalReflection` has no such hypothesis.

## Points judged mistaken, in part

- **b5, second place.** Report b also calls the first sentence of "Status and bounds" on the page for F out of date. That sentence says that no proof of F in ZFC alone is known here. It is true. It only says less than is known.
- **a3, last sentence.** Report a says that the n-huge page already states that the equivalence is outside Lean. That page says that Lean sees the measure form, and that the agreement is the usual fact. It does not say outright that Lean lacks the proof. Report b describes it correctly.

## What I checked again

- I compared `Table.IsF`, the coded predicates in [Codes.lean](../lean/cardinals/Cardinals/Triples/Codes.lean) and the sentence F with the quoted statement. They agree. The flag `false` gives exponent three with both rules.
- I read `Huge.Witness` and `H2` in [Huge.lean](../lean/cardinals/Cardinals/Triples/Huge.lean) against the n-huge page, and `Inaccessible`, `Club`, `StrongThrough` and `strongAssertion` against the diagonal Mahlo page. They agree, apart from the extra clause in point 3.
- None of the four theorems has a hypothesis outside the sentence it derives.
- I recomputed the example with a new script from the Lean definitions. The laws hold on the 31 labels. The marks 3, 2, 4, 16 have the witnesses {9, 17, 25}, {13}, {3} and {2}, and rows 9, 17 and 25 all pass the interval rule. Both reports agree with this.

## Not checked by anyone here

- The Lean proofs, and any build. See [the build state](../lean/README.md#build-state).
- The library Foundation, which is not in this repository. Its definitions of ZF, PA, provability and partial truth are taken on trust.
- A published source for the measure form of 2-huge. Both readers checked the equivalence in outline only.

## Status

No status is changed. "Lean-checked" stays, as reported by the source. It covers each theorem as written in Lean, and the gap does not touch that. "Checked by a second reader" is not set: the readers read statements and not proofs, and they do not both say "holds as written".

A dated note is on [the page for F](../principles/f.md#review-notes). The repairs are handed over in [the ledger entry](../ledger/2026-12-31-claude-review-f-lean-statements.md).
