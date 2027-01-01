# What “finitary principle related to a large cardinal” means here

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's criteria page, the research guides and the lower-bound write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2026-12-31: 0 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

Back to [the index](README.md).

## A finitary principle

A **finitary principle** is a statement about finite objects, such as words, tables, graphs or colorings. Each single case can be settled by a finite check. Most principles here have the form

> for every k there is a finite object W such that W passes the test for k,

where a computer can carry out the test. Logicians call this form Π⁰₂. A statement “for every n the bounded search for n succeeds” is Π⁰₁: one failed search would refute it. Some principles here have longer prefixes. The note on [quantifier tradeoffs](../results/program/quantifier-tradeoffs/README.md) lists examples of Π⁰₃, Π⁰₄ and one statement about a countably infinite system. The last one is not finitary in the strict sense.

The project adds further wishes, for example that the statement is short, is interesting without set theory, and is not a model of set theory in disguise. They are in [the criteria](../method/criteria.md). They are wishes about good examples. They are not part of the definition.

## “Related to” a large cardinal

A large cardinal axiom speaks about infinite sets of enormous size. A finitary principle P is related to such an axiom when there are proofs in one or both directions.

- **Upper bound (sufficient hypothesis).** A theory U proves P. Typically U is ZFC plus a large cardinal axiom. This shows that U is enough. It does not show that U is needed.
- **Lower bound (what P gives back).** Over a weak base theory B, usually Peano arithmetic, P implies something about a theory T, such as its consistency. This shows that P carries strength. In particular T cannot then prove P, if T is consistent, contains B, and the lower bound is for consistency or more.

The theories U and T are usually different. Then the two bounds only say that the strength of P lies between them. They do not say where. A middle point has no meaning.

P never implies that a large cardinal *exists*. P is a statement about natural numbers. What it gives back is a statement about proofs.

## Strength statements

Let T be a theory whose axioms can be listed by a computer, for example ZFC plus an axiom.

**Consistency, Con(T).** No finite proof from T ends in a contradiction. This is a Π⁰₁ statement about numbers, because proofs can be coded as numbers.

**Arithmetic Σ₁ soundness, also called 1-consistency or uniform Σ₁ reflection; written R(T), 1-Con(T) or RFN_{Σ⁰₁}(T).** Whenever T proves “there is a number with property D”, where D has a bounded check, there really is such a number. An equivalent wording: every program that T proves to halt does halt. In this project T is a set theory, and arithmetic statements are read on its own natural numbers.

**Uniform Π⁰₂ reflection, RFN_{Π⁰₂}(T).** The same for statements “for every x there is a y with D(x, y)”: whenever T proves one, it is true. Over the usual base theories this is equivalent to uniform Σ₁ reflection (standard; not from the project's sources). The write-ups name the one that their argument gives.

R(T) implies Con(T). If T is consistent and strong enough, Con(T) does not give R(T) back in general. So “P implies Con(T)” is a weaker result than “P implies R(T)”.

**Provability over a base theory.** “Over PA, P implies R(T)” means that Peano arithmetic proves the whole implication. In that case the implication itself needs no set theory. “Over ZFC” means that ZFC is used to prove it. A reduction over ZFC says less, and the pages say which base is meant.

**Consistency strength.** T is at least as strong as S if a weak base theory proves “if T is consistent, then S is consistent”. T is strictly stronger if in addition T proves Con(S) and T is consistent. This is an order between theories. It gives no distance. See [what a gap in consistency strength proves](../results/program/consistency-strength-gaps/RESEARCH.md).

## Four distinctions that matter

1. **A scheme and a single axiom.** “There is an n-subtle cardinal”, added as one axiom for each standard n, is a scheme. A proof uses only finitely many of its axioms. The single sentence “for every n there is an n-subtle cardinal” is a different and stronger axiom. See [finite subtlety scheme](finite-subtlety-scheme.md) and [all degrees in one axiom](all-subtle-degrees.md).
2. **Each case and the whole.** A theory may prove every fixed case of P and still not prove “for every k”.
3. **In V and in a rank.** “V_κ has a proper class of extendible cardinals” is a statement about a set. “There is a proper class of extendible cardinals” is about the universe. The pages in this folder keep them apart.
4. **True in the ordinary numbers and derivable in a theory.** A theorem that P holds for the ordinary natural numbers, given a large cardinal, is one result. That one fixed arithmetic sentence has a proof in ZFC plus an axiom is another.

## The benchmark

The *Laver tables* are finite multiplication tables of size 2ⁿ, fixed by two laws: a ∗ 1 = a + 1 (cyclically) and a ∗ (b ∗ c) = (a ∗ b) ∗ (a ∗ c). The **[Laver period statement](../principles/lt.md)** (LT) says that the periods of the first rows have no bound as n grows. Boyang Hu's preprint [*Classical Laver tables and the Wholeness Axiom*](https://hexagonmath.org/pdf/2612.03816v1), Theorem A, claims over Peano arithmetic that LT is equivalent to R(T) for the scheme T of [all finite degrees of hugeness](finite-hugeness-scheme.md), and to R(ZF + [WA₀](wholeness-axiom.md)). The project's sources do not claim to have verified the preprint in full.

This is an example of an exact calibration: the two bounds meet. The project has drafts that propose some others, for example for [Mitchell order](mitchell-order.md), and no exact calibration of its own that is checked by Lean.

## An example with its bounds

**[Full-Domain Triples](../principles/f.md)** (F), from [the project's description](../results/f/f-and-hugeness-explained/README.md):

| direction | statement | status |
|---|---|---|
| upper | ZFC + one [2-huge](n-huge.md) cardinal proves F | Lean-checked, as the source reports: `twoHuge_proves_F` in [`TwoHuge.lean`](../lean/cardinals/Cardinals/Triples/TwoHuge.lean) |
| upper | ZFC + one [almost 2-huge](almost-2-huge.md) cardinal proves F | checked by a second reader, assuming the tree construction in the [upper referee report](../results/f/full-domain-triples/reports/F-upper-bound-audit.md), which is also checked by a second reader ([report](../reviews/2026-12-31-claude-f-upper-almost-2-huge-summary.md)) |
| lower, over PA | R(ZFC + the [diagonal Mahlo](diagonal-mahlo.md) assertion) | Lean-checked, as the source reports: `f_implies_diagonalReflection` in [`ConstructEnumeration.lean`](../lean/cardinals/Cardinals/Triples/ConstructEnumeration.lean) |
| lower, over PA | R(ZFC + an [almost huge](almost-huge.md) cardinal), and more | draft |
| either way at one [huge](huge.md) cardinal | | open |

## Status words on these pages

**draft**: a written argument, not independently checked. **Lean-checked**: the Lean proof assistant accepts a proof of the named theorem in the named file. The pages here repeat what the imported Lean documents report, which is what “as the source reports” means; the writer of these pages did not rebuild them. **checked by a second reader**: a reader other than the author went through the argument and a report exists. **open**: neither proved nor refuted here. **refuted** and **retracted** are used when a claim was shown false or withdrawn. The full rules are in [`AGENTS.md`](../AGENTS.md).
