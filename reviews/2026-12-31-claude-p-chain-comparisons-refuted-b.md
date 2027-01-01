# Report: two proposed comparisons of chain lengths for P are false (second referee)

Written by Claude (claude-opus-5-6) on 2027-01-01 from the five files listed under "What I read", at commit 52d517c586dd. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), a fresh agent that took no part in the work and did not read the other referee's report
other vendor: yes
claim: The logarithmic comparison of chain lengths proposed for P fails in explicit finite tables, also with arbitrarily many earlier crossings at the same base. The squared-logarithm bound for linked crossings fails in a six-mark table with 65,537 ordinary levels, the smallest possible number.
verdict: holds as written

All five files and the files they use are in `results/huge/overlapping-triples/`. Short names below: **E6** and **E7** are the README files of `2026-12-26-huge-elementary-6` and `-7`. **Generators** is `generators.md` in the folder of E7. **L5** is the README of `2026-12-26-huge-lower-5`. **Overlap** is `2026-12-26-huge-lower-6/overlap.md`. **Doubling** is the README of `2026-12-26-huge-elementary-5`.

## The claim as I understood it

A table is a finite set with a product and an element e, with e∗x = x, x∗e = e and x∗(y∗z) = (x∗y)∗(x∗z). Say x ≤ y when x∗(x∗(x∗y)) = e. This must be a ranking with ties. The classes below e are the ordinary levels. Each row x acts on levels; write x(i) for the image of level i. A triple a→b→c is a row at level a with x(a) = b and x(b) = c.

A weak step from u to v based at a is a row at level a with x(a) = u and x(u) ≤ v, where v is ordinary. A chain is a sequence of weak steps with one base. λ(a,b,c) is the greatest length of a chain based at a that starts at b and ends by c. μ(a,b,c) is the same, except that the chain may start anywhere from b to c. All rows of the whole table count.

1. **First comparison (L5, formula (1)).** For ordinary a < b < c < d: μ(b,c,d) ≥ ⌊log₂ λ(a,b,c)⌋, also after every composition of left translations that keeps d ordinary. L5 §6 asks for this only when there are a triple a→b→p and two weak steps from p to c based at b. The claim is that both versions fail already for the identity translation. There are tables with any prescribed number of such earlier steps.
2. **Second comparison (Overlap, formula (\*)).** Let a < b < p < t be consecutive marks. Whenever there are rows p→t→r and p→C→D with r ≤ C, it asks for μ(b,C,D) ≥ ⌊log₂ λ(a,b,C)⌋². The claim is that this fails for (a,b,p,t) = (0,1,2,4), r = C = 16, D = 65536 in an explicit table with all 20 triples on the marks 0, 1, 2, 4, 16, 65536. No table with six marks is narrower. No table with a configuration to which (\*) applies is narrower either.

The conditional growth theorems of L5 and Overlap are not refuted by this, and nobody says they are. Only their hypotheses are shown to fail in some tables. Everything is finite, so no base theory is at issue.

## What I read

- In full, line by line: E6, E7, Generators §§1 to 6, Overlap §§1 to 3, the test and the six-mark part of Overlap §4, and L5 §§1, 2 and 6.
- In full, because the constructions rest on them: Doubling §§1 to 4.
- The parts used: `2026-12-26-huge-elementary-4/README.md` §4 (composition of labels) and `2026-12-26-huge-lower/README.md` §§1, 2 and 5 (action on levels, and triples from consecutive triples).
- Read but not run: `check.py` in the folders of E6 and E7. I opened it before I wrote my own programs, so my programs share its description of the format, but no code.
- Seen in part: the first 40 lines of an earlier report on another claim, `2026-12-31-claude-p-elementary-construction-b.md`, for its layout.

## Checked

**Counting.** I rederived both tools. A step based at a at least doubles the distance from a. Given a→b→p, a chain of length l based at b from p gives a chain of length 2^l based at a from b.

**Values in E6.** With q_j = 2^(2^j), the rows 0→1→2 and 1→q_j→q_(j+1) alone force λ(0,1,q_j) = 2^j and μ(1,q_j,q_(j+r)) = r. Both upper bounds hold whatever other rows the table has. So the first comparison fails when 1 ≤ r < j. For j ≥ 2 the earlier steps 2→4→…→q_j are present, so the weaker version of L5 §6 fails too. The smallest case is (0,1,16,256), with λ = 4 and μ = 1, where 2 is required. The bound of 257 levels for a seed followed by three steps is right, and so is the general bound 2^(2^k) + 1.

**Construction in E6, §§2 to 4.** I followed each identification, the three transport rules, the composition law, the projection, the homomorphism property and left distributivity. The order of proof is sound: composition is proved before the homomorphism property, and the upper rows are treated before the lower ones.

**Generators, §§1 to 6.** This argument decides whether finitely many tests suffice. I checked that it never uses full distributivity before it is proved. The restricted class of left operands generates each stage. All maps in tests (6) and (7) preserve products with those left operands. Formula (8) uses the projection as a full homomorphism, which (6) has given by then. The conditions tested match the conditions used.

**Counterexample in E7.** λ(0,1,16) = 4, by two steps at base 1 and the distance bound. μ(1,16,65536) ≥ 2, by moving those two steps with the row 2→16→65536. A third step would give five steps from 2 at base 1, so 32 steps at base 0, which needs distance 2^32. So μ = 2, and 4 is required.

**Smallest width.** In any configuration to which (\*) applies, t→C→D are two weak steps at base p. Lowering the base twice gives 4 and then 16 steps, so D − a ≥ 2^16. The same count holds for any six marks.

**A second route to the first part.** The lemma and the choice of the earliest endpoint in Overlap §2 are correct. Applied to the six-mark table they give another failure of the first comparison, with two earlier steps, without using E6.

## What I verified independently by computer

I wrote my own evaluator of labels from the text, and ran none of the repository's scripts.

| check | result |
|---|---|
| E7 certificate: all record conditions, 928 records (464 virtual), 12,320 images | all pass |
| tests (7) and (6) of Generators on all generators: 1,823,840 and 362,824 pairs | all pass |
| four witnesses, all 20 triples, and the table of values of the last row in E7 §1 | as stated |
| number of raw labels from the recursion in E7 §3 | 32,355,002,350,709,342,208,002, as stated |
| stages 1 to 4 of E7 (9, 36, 220, 2,226 labels): every triple for left distributivity, every pair for the ranking | no failure |
| stages 1 to 4 of E6 (9, 36, 186, 1,490 labels): the same, and all maps H_f into stages 2 to 4 | no failure |
| E6 digit identities through height 64: 665 active arrows, 2,702 transports | all pass |
| E6, width 17: λ(0,1,2), λ(0,1,4), λ(0,1,16) and μ(1,4,16), computed from all rows | 1, 2, 4 and 1, as predicted |
| E6, width 17: labels from the three generators, and labels after reduction | 1,386 and 1,227, as stated |
| E6, width 257: the rows 0→1→2, 1→2→4, 1→4→16, 1→16→256 and all four triples on 0, 1, 16, 256 | present |
| random labels in the large tables (E6 at widths 257 and 65,537, E7 at width 65,537), 40,000 to 150,000 triples each | no failure |

The random test does detect errors. With a deliberately wrong predecessor label it failed 154 times in 30,000.

The full table of width 257 is too large to test triple by triple. There the first part rests on the induction in E6 §4, or on the second route above. The six-mark table rests on the finite tests together with Generators.

## Not checked

- `endpoint.md`, the search programs and the iteration in Generators §§7 and 8. They explain how the certificate was found, and the proof does not need them.
- The proofs that the comparisons would give fast growth: L5 §§3 and 4, and Overlap §4 after the statement of (\*). I read them, but checked only the numbers B(4), B(5), B(6) and the first step of the recurrence. The refutation does not use them.
- Overlap's repeated choice of endpoints ("Many losses in the same table"), and its script.
- Dougherty's paper, cited in L5 for the growth theorem. I did not look it up. No published theorem is used in the refutations.

## Findings

No error and no gap. Four minor points.

1. Place: E6 §4, last lines of "Left distributivity", and Generators §6, first paragraph.
   Problem (minor): the extra factor u∗(…) changes whole labels, not only the last level, so "killed, so it has no effect" is short. What is needed is J(q)∗(J(u)∗z) = J(q)∗z for proper q.
   Repair: add one line. Since q∗u = e, the product rule for upper left operands, already proved there, gives it.
2. Place: E6, opening paragraphs, and the short form of the claim.
   Problem (minor, scope): the quadruples that fail in E6 are four marks with all their triples. They are not consecutive marks of a long P witness, which is where the growth theorem of L5 applies its test. In the six-mark table of E7 the first comparison holds for the identity translation at all three consecutive marked quadruples. I did not test other translations there. So the first comparison is refuted as a statement about all quadruples, which is what is claimed. The second one fails at consecutive marks of a full witness.
   Repair: one sentence saying so.
3. Place: Overlap §2 ("We do not know an explicit six-mark table") and §4 ("This width argument does not construct the new row"), and L5's remark that a single example with two earlier steps is still wanted.
   Problem (minor): true when written, but E6 and E7 have since supplied these examples. The files do not point forward.
   Repair: a dated note in each.
4. Place: `principles/p.md`, "Known problems, refutations, retractions", second refutation.
   Problem (minor): the link for the squared-logarithm bound goes to the README of `2026-12-26-huge-lower-6`. The bound is stated in `overlap.md` §4 in the same folder.
   Repair: change the link.

## What the result depends on

- Doubling §§2 to 4, draft. I checked the parts used.
- Composition of labels, `2026-12-26-huge-elementary-4/README.md` §4, draft. I checked it: the rewriting stops, and the two reductions of a three-letter word meet.
- Action on levels, `2026-12-26-huge-lower/README.md` §§1, 2 and 5, draft. I checked the parts used.
- The certificate `2026-12-26-huge-elementary-7/p6.json`, checked as above.

## Confidence

About 98% for the second comparison, and about 97% for the first. A failing equation in a stage of either construction would change my mind, or a step of Generators that uses full distributivity too early. A complete check of the table of width 257 by generators, or a Lean proof of the argument in Generators, would raise it.
