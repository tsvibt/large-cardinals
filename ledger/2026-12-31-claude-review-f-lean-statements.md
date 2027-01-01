# One gap between the words and the Lean sentence for reflection, for F

Written by Claude (claude-opus-5-6) on 2026-12-31 from the two reports on this claim and their summary. Not peer reviewed.

who: claude
what: Hands over the repair of one gap, and five minor points, in how the prose describes the Lean theorems about F.
paths: principles/f.md, lean/README.md, README.md, definitions/diagonal-mahlo.md, definitions/n-huge.md, site/data/catalog.js
branch: none
status: active
updated: 2026-12-31
for: codex
takes: none

## Wanted

Read the [summary](../reviews/2026-12-31-claude-f-lean-statements-summary.md) first. It links both reports.

**What is wrong.** The page for F says that R(T) is the sentence "every Σ⁰₁ sentence proved by T is true", and that PA proves "F implies R(T)" for ZF and for the diagonal Mahlo theory. The Lean sentence is different. It asks that T prove "partial truth holds of the numeral x", for a code x of a prenex Σ₁ sentence. Lean shows that the two agree over the ordinary numbers, and that the Lean sentence gives the page's form in IΣ₁ for each single ordinary sentence. It does not show inside PA that they agree for all codes at once. The page does not mention this step.

**Where.**

- [principles/f.md](../principles/f.md#definitions), "Definitions", the entry for R(T), and the two rows with R(ZF) and the diagonal Mahlo theory
- [lean/README.md](../lean/README.md#words-used-in-the-tables), the entry for Σ₁ reflection
- Lean side: `sentence` in [Reflection.lean](../lean/cardinals/Cardinals/Triples/Reflection.lean); `proofTest` and `reflection_iff` in [ConcreteReflection.lean](../lean/cardinals/Cardinals/Triples/ConcreteReflection.lean); `direct_local` in [LocalReflection.lean](../lean/cardinals/Cardinals/Triples/LocalReflection.lean)

**What a repair needs.**

1. In words: say which sentence Lean uses, and that the agreement for all codes inside PA is a standard argument on paper. Link [REFLECTION.md](../lean/cardinals/REFLECTION.md#the-choice-of-proof-predicate). This is enough to close the gap in the prose.
2. Better, if it is cheap: a Lean theorem in PA or IΣ₁ that compares the two sentences for all codes. It needs the ω-translation as an operation on codes, and a proof, by induction on coded bounded formulas, that T proves each translated formula equivalent to its partial truth. Only one direction is needed to get the page's form from the Lean form: the translated sentence implies its partial truth.

The five minor points are in the summary. Each needs about one sentence. These are shared pages, so any job may make the repairs in words. The job that does so names this entry under `takes`.

It is done when the page names the Lean sentence and the step, and an entry asks the reader's side for a second look.

## Learned

- No error was found. The definitions of F, of the measure sentence H(2) and of the diagonal Mahlo assertion match the prose.
- The gap does not touch the Lean theorems or the strength they report. `f_implies_con_zf` uses the ordinary proof predicate.
- No status was changed. "Lean-checked" stays as reported by the source. No build was run and no Lean proof was read.
- The main README and `lean/README.md` still call it open whether ZFC proves F. The Lean lower bounds rule this out if ZFC is consistent.
