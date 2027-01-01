# Report: Partial Functions is equivalent to F over PA, judged alone

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/f/partial-functions/README.md` at commit e8b29536912e (the last commit that changed it). Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: PA proves, uniformly in k, that F(k) implies PF(k) and that PF(k+1) implies F(k). Hence the principles F and PF are equivalent over PA.
verdict: holds as written

Errors: 0. Gaps: 0. Minor remarks: 2.

## The claim as I understood it

F(k) asks for a finite table with a left-distributive product and an element e with ey = y and ye = e. The relation "x(x(xy)) = e" must be a total preorder. Its classes are the levels, and the level of e is the top. There are k marked levels below the top. Every marked triple A < B < C is the list of levels of x, xx, x(xx) for some x. For every marked quadruple A < B < C < D some such x also sends every label of level below C to a label of level below D.

PF(n) asks for a number N and partial functions f_0, ..., f_{N-1} on {0, ..., N-1}. Each domain is an initial segment. They satisfy f_i∘f_j = f_{f_i(j)}∘f_i, where an undefined subscript means the identity. There are n marked indices m, each with domain of f_m exactly m and values below m. For marked a < b < c < d there is an index i strictly between a and b such that f_i has domain exactly c, has values below d, sends a to b and sends b to c.

Each principle says that its finite object exists for every size. The claim is a pair of explicit constructions, one in each direction. The return direction uses up one mark.

## What I read

- In full, line by line: `results/f/partial-functions/README.md`.
- `principles/pf.md`, and the finite statement in `principles/f.md`.
- The section "The finite question" of `results/f/full-domain-triples/README.md`. It is the definition of F that the proof cites. It agrees with the definition used in the proof, including the exponent 3.
- `results/f/partial-functions/check.mjs`, read but not run.
- `results/f/partial-functions/REVIEW.md`, and the first part of one earlier report that mentions sections 1.1 to 1.3 (`2026-12-31-claude-f-other-equivalent-forms-b.md`). I opened both only after I had my verdict.

## Checked

**Filling the blanks.** Correct. Every filled row fixes e, so the filled map of a composite is the composite of the filled maps. Equality of partial maps, domains included, is therefore equality of filled maps. The cases i = e and j = e are trivial. The case where f_i(j) is undefined gives L_e, the identity.

**Section 1.1, levels.** Correct. I rederived (6), the cut law and the strict increase up to the top. The cut law uses reflexivity, which F supplies. That the top level is {e} uses that U_e is the identity. A row fixes exactly the levels below its own, because g_x(i) ≥ i and g_x cubed is the cut.

**Section 1.2, unique roots.** Correct. This is the most delicate part.

- Left multiplication sends tied roots to tied roots, since (zr)(zr) = z(rr) = e, and sends (ry, ty) to ((zr)(zy), (zt)(zy)).
- For right multiplication of (ry, ty) with ry ≠ e, the level of y is below the level j of r. So j has an immediate predecessor i, and the level of y is at most i. Then y raises i to at least j, and L_r sends that to the top. Since L_r fixes i, the row of ry sends i to the top, and so also j. This gives (ry)r = e.
- Then (ry)z = ((ry)r)((ry)z) = (ry)(rz) = r(yz), again the first half of a generating pair.
- The class of e has one member, so no test for equality with e changes in the quotient. Two roots on the same level are identified. Every root of the quotient comes from an old root.

**Section 1.3, the list.** Correct. The label at index p_I is the root of level I, and exactly the labels of lower level come before it. The quadruple witness x has level A and xx ≠ e, so x is not the root of its level and its index is strictly above a. It is below b because A < B. Equation (7) gives actual equalities f_i(a) = b and f_i(b) = c. The domain is exactly c: the third step sends level C to the top, and the second marked rule gives outputs below D, hence ordinary, for all inputs below c.

**Section 2.1, recovering the preorder.** Correct. I checked three points.

- S contains e and is closed under left multiplication by every label of the filled table.
- In (9), the forward direction uses tx = e, hence L_tL_x = L_t. The reverse direction applies U_x to ry = e, where r is the element that (8) gives for x.
- Inclusion of the nested sets B(x) is a total preorder on S, reflexivity included. The sets B(x) use rows outside S. This is harmless, because (9) is proved for the relation (4) itself, and that relation uses only products inside S.

**Sections 2.2 and 2.3.** Correct. Formula (10) holds for all y in S, so the marks give distinct ordinary levels, and a label of S has level below that of c exactly when its number is below c. The witness i lies in S with r = a, and i ties with a in both directions: U_i(a) = ic = e and U_a(i) = ai = e. Left multiplication preserves ties on S, which gives the trajectory. The bound f_i(y) < d turns into the second marked rule.

**The number of marks.** Correct. F also asks for triples that end at the last mark. The spare mark is the fourth index for these. For k = 0, 1, 2 there are no triples, and only distinct ordinary levels are needed.

**The base theory.** Correct. Every object is finite and bounded by an explicit function of the given one. The proof uses induction only on finite orders and finite paths. No infinite object and no choice occurs, and the argument is uniform in k, so it also covers nonstandard k. Both principles have the form "for every k there is a finite object passing a mechanical test".

**Side remarks.** The one-row example f_0(0) = 0 satisfies (1) and fails reflexivity. Without (1), the construction at the end works: each gap has M − 1 free indices, one more than the number of quadruples.

**Finite tests with my own script** (a short run, no code taken from the source):

| test | result |
|---|---|
| The eight-row example | satisfies (1); the only quadruple has the witness 3; the return construction gives a correct F(3) |
| All lists satisfying (1) with N = 0 to 4 (1, 2, 16, 368, 19868 lists) | closure of S, (9), (10) and the F-table axioms on S hold in every case. S is a proper subset in most |
| All F-tables with 1 to 5 elements, e named last (1, 1, 3, 25, 363 tables) | the action on levels, the congruence, unique roots, initial domains and (1) hold in every case. In 269 tables the quotient identifies labels |
| Laver table on 32 residues without label 1, and a copy with doubled labels in which tied roots have different rows | every quadruple of levels that passes both rules of F gives a quadruple for PF, and every quadruple for PF returns to a correct F(3) |

In the 32-residue table, and in the 16-residue one, some quadruple of levels passes the PF rule and fails F on all four marks. The reason is the triple ending at the last mark. So for a fixed table and fixed marks the spare mark cannot be dropped. This does not say whether PF(k) implies F(k) by another construction.

I also tried the 64-residue table without label 1. It is not an F-table, because its relation is not a total preorder, so it tests nothing here. The tests of quadruples are few. The confidence in the witness steps comes from the reading.

## Not checked

- `results/f/probabilistic-square-roots/README.md`, cited for the unique roots. I saw only single lines of it. The argument is given in full here, so nothing rests on it.
- The bounds for F that PF inherits, the cited papers (background only), and the other links in "Scope and context". They are not part of the claim.
- `results/f/words-and-cuts/README.md`, which builds on PF.
- Nothing was checked in Lean.

## Findings

1. Minor. Place: "The question", the condition "f_a : a → a" on marks, and the sentence after (2).
   Problem: the convention that an arrow fixes the domain exactly is stated only for the arrow f_i : c → d. The proof needs it for the marks too, where section 2.2 uses that the domain of f_m is exactly m.
   Repair: state the convention for every arrow in the question. The proof and the example already follow it, so nothing else changes.
2. Minor. Place: section 1.2, "The row of y raises i to at least j".
   Problem: this uses that the level of y is at most i, which is not said at that point. It follows at once, since the level of y is below j and i is the immediate predecessor of j.
   Repair: add that half sentence.

Neither remark touches the truth of a step.

## What the result depends on

Nothing else in this repository, apart from the definition of F. The proof is self-contained.

## Confidence

High, about 98 percent, that the theorem and the proof are correct. I would change the verdict if someone found an F-table where the relation in section 1.2 fails to be a congruence, or a list satisfying (1) where (9) fails. I found neither by hand or in the small cases.

This reading covers PF only. It says nothing about Expression Colors. The reader changed no status.
