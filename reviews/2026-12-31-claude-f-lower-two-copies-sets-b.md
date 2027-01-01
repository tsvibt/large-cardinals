# Report: Two copies of a chain, part 2: from records to ZF and the comparison of two cutoffs

Written by Claude (claude-opus-5-6) on 2026-12-31 from the three files listed below at commit f7fa3ba3827b. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: assuming part 1, the structure built from finite tables interprets Zermelo set theory, contains two nested models of ZF whose ordinal heights satisfy the same formulas with parameters in the smaller model, and so PA + F proves uniform arithmetic Σ⁰₁ reflection for ZFC with a proper class of Mahlo cardinals
verdict: holds as written

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

The verdict is conditional on part 1, which I was told to assume and did not referee. No status was changed: this job was told to change none.

Short names used here:

- **L** is `results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md`.
- **A** is `results/f/full-domain-triples/reports/F-lower-bound-audit.md`.
- **S** is `results/f/full-domain-triples/drafts/F-all-finite-subtleties.md`.
- **Hu** is the preprint that L adapts, [number 2612.03816v1](https://hexagonmath.org/pdf/2612.03816v1).

A is part of the argument I was asked to read. So I had seen an earlier reader's opinion before I reached mine.

## The claim as I understood it

Suppose F holds, and suppose some proof in T gives a false statement "this program halts". Here T is ZFC plus "above every ordinal there is a Mahlo cardinal". Work in PA.

**What part 1 supplies.** There are arbitrarily high and long chains of columns in finite tables. There is a calculus of tests with two signs for each formula. There is an arithmetically defined structure 𝓗 of cells and labels, with a satisfaction relation for all formula codes. In 𝓗, every relation definable over all of 𝓗 can be recorded at any positive cell c, for arguments below c. The numbers of 𝓗 obey induction for all formulas of its language, and they agree with true bounded arithmetic.

**What part 2 must prove.**

1. Well-founded labels, taken up to bisimulation, interpret Zermelo set theory V.
2. F also supplies two cells c < d, an old column O and one row P with Pc = d, O → T and PO → T. This forces 𝓗 ⊨ θ(c, y) ↔ θ(d, y) for every formula θ over all of 𝓗, when all other parameters y lie below c.
3. So the segments below c and d give transitive sets N_c ≺ N_d in V, both models of ZF. Every subset in V of a member of N_i is in N_i. Their heights κ < λ satisfy V ⊨ φ(κ, a) ↔ φ(λ, a) for a in N_c.
4. Then κ is Mahlo in the constructible universe of N_d. By elementarity the constructible universe of N_c satisfies T. So the false halting statement would be true, a contradiction.

The height d or λ must never be used as a fixed parameter in step 2 or 3. The text says so, and I found no place that breaks it.

## Checked

**L §5, Zermelo set theory.** I went through each axiom.

- The criterion "well-founded exactly when all members are" holds in both directions. Minimal points exist by cutting a definable class down to a transitive row.
- The test for equality of sets works because a bisimulation restricted to a transitive row keeps its matches.
- Power Set uses one cell c for all subsets and one higher cell to collect them. This needs recording for formulas over all of 𝓗, and part 1 states it in that form.
- The bottom numbers give exactly ω. No Replacement is used.

**L §6A, the pair of copies.** I recomputed the edges S → O → PU⁰, O → T⁰ and PO → T⁰.

- P is used twice only on points below b. The bound P²x = D_H A²x covers every such point, marked or not.
- The cell with p_c = a_c = S₀ is eligible at O by the position-six witness. Also d = Pc > c because S₅ < O₀.
- The last transport by L puts p_c above B_H, so the new P is an allowed action. The mark count H+1+(ℓ+3)(2H+4) is right.
- The data survive both moving the start forward and acting on everything at once. So the compression lemma (Hu, Lemma 5.4) applies to this family of chains.

**L §6B.** I read it as an input. I checked only what §6C uses: Lemma 6.1 of Hu still holds for endpoint cells, because a row that fixes the whole cell leaves its lower range unchanged.

**L §6C and A, L4, the central step.** I checked every time, prefix and cell.

- Q fixes below O₀, and all coordinates of c and of the cells of y lie below O₀. So Qc = c, and I = Q▷P gives Ic = QPc = Qd.
- IT_j = QPO_j for j < r. These values are below QT₀ ≤ T_r, so the action is visible.
- Passing from QPO to QT at position k uses Q▷D and needs only QT_k < s for k < r. Nothing needs QT_H.
- The unmoved y is fully qualified at the prefix of QT by Q▷Q. This uses r > 6.
- The comparisons Qy ⪯ y ⪰ Iy go in the direction the command forbids. The forbidden instance is v = y, z = Iy.
- Nothing in the step looks inside the formula. So θ may quantify over all of 𝓗, as §7A says. The cost depends on the formula code only, not on the table or on the length of y.
- I tried to break it by letting d, or a label in cell c itself, be a fixed parameter. Both fail as they should, because Q need not fix d and I moves cell c.

**L §6D, ZF.** Quantifiers are first restricted to the segment. Label equality is then expanded with unrestricted quantifiers. In this order the formula is one that §6C covers. In the larger segment, c bounds all old cells, and a row at c lists all old labels. Reflecting these two facts gives upper cells and Collection in the smaller segment. Replacement follows.

**L §7A.** I checked the four items.

- Well-foundedness and bisimilarity agree with the ambient versions, by intersecting with an old transitive row and recording the result inside the segment.
- Closure under ambient subsets follows by recording a part of the old row x°.
- The comparison (\*\*) follows because N_t is defined from t by one formula.

**L §7B to §7D, the Mahlo step.**

- Certified sequences agree on overlaps, and certificates of N_d stay valid in V. Both use only Zermelo theory and closure under subsets.
- Every ordinal that is not strongly inaccessible in a model of ZFC satisfies one clause of Bad. I checked 0, finite ordinals, ω, successors, singular limits, and regular cardinals that are not strong limits. For a successor the constant map from 1 is cofinal in the sense used.
- The first certified cofinal map into κ would have the same values as the one into λ, so its range would stay below κ. This is a contradiction.
- An injection of κ into the power set of a smaller ordinal would give κ a smaller order type, computed inside N_c. This is a contradiction.
- The first bad club at λ meets κ in the first bad club at κ, so it contains κ. But κ is not Bad. Bad is the same predicate of V in both uses, so no absoluteness of stationarity is needed.

**L §7E and A, "L3 continued".** N_c ≺ N_d gives the same for their constructible universes, and the Mahlo statement with parameter α reflects. I read the six steps of the uniform proof transformation. In the step from ZF to L, the reflection argument uses only finitely many subformulas of the supplied matrix. So it is a computable operation on codes that PA can verify.

**S §2 and §3.** I checked the lemma that pairs a new label x in cell c, and the agreement for paired labels. The times are consistent, including when Qd ≠ d. The Mahlo claim needs only the case without paired labels.

**Cited text.** I looked up Hu §§5 to 9 and compared the statements used: (5.2), (5.3), (5.4), Lemmas 5.2, 5.4, 6.1, 6.2, 8.1, 8.2 and 9.2. Hu uses a row that shifts the whole chain. Lemmas 5.4, 6.1 and 6.2 do not. L replaces the elementary map of Hu Lemma 9.1 by §6C, and replaces the proof of Power Set in Hu Lemma 9.2 by the direct one.

**Small script of my own.** I took the 32-element Laver table without the label 1. It has 25 level maps in its word monoid. All 625 pairs satisfy (J▷K)J = JK and carry fixed initial segments as stated. All 700 instances of the identity behind Ic = Qd hold. This tests the algebra only. A table this small has no chains of height six.

## Not checked

- Part 1: L §§1 to 4, and §6B apart from the use named above. This includes the legality of records with the changed first bit, and the proof that 𝓗 has the recording property.
- The version for Q, and S §§4 to 9. A, L5 and L6, and the consequences on subtle cardinals were read but not refereed.
- Hu's proofs. I read them for their statements and hypotheses, and did not referee them.
- The lecture notes and the textbook cited for constructibility. I relied on the standard facts from memory.
- The Lean files. I did not compare them with this argument.

## Findings

No errors. No gaps. Three minor points.

1. Place: L §7E, second paragraph ("For scheme instances the proof templates..."), and L §6D, last paragraph.
   Grade: minor.
   Problem: reflection needs one PA argument that covers all proof codes. L gives this in a few sentences. Read alone, it is an outline.
   Repair: include or cite A, "L3 continued", items 1 to 6, which contain the missing detail. With them I consider the step justified.

2. Place: L §6D, first paragraph ("These are precisely the conditions needed").
   Grade: minor.
   Problem: the text does not list what must survive when the construction of Part 4 discards edges or adds a record while O, P, c and d are kept. The sentence on "comparison constraints on any parameters" is unclear.
   Repair: say that O → T and PO → T compose with later edges, that eligibility of c and d passes along them, and that an action J replaces P by J▷P. I checked that this suffices.

3. Place: S §2, paragraph starting "Specifically, at either height".
   Grade: minor.
   Problem: "fully qualified inputs" must include the recording label itself, as in the third enumeration test of Hu §6.1. Otherwise the legality argument has no eligibility for the cell of the record.
   Repair: write "when the recording label and both inputs are fully qualified". A already says this. The Mahlo claim does not use this variant.

## What the result depends on

- Part 1 of the same draft (L §§1 to 4 and §6B): draft.
- Hu's preprint, §§5 to 9, for the test calculus and the arithmetic construction: outside this repository, not peer reviewed as far as I know.
- A, "L3 continued", for uniformity in proof codes: draft.
- Standard facts on constructibility in ZF.

## Confidence

About 90 percent that part 2 is correct given part 1. This is not a probability for the whole lower bound.

What would change it:

- an error in the recording property for formulas over all of 𝓗, since Power Set, Collection and closure under ambient subsets all rest on it;
- a hidden use of the last coordinate of QT in §6C, which I looked for and did not find;
- a proof code for which the bounds of §6C are not computable from the code alone.
