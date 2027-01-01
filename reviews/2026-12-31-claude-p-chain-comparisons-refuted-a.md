# Report: Two proposed comparisons of chain lengths for P are false

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/huge/overlapping-triples/2026-12-26-huge-elementary-6/README.md`, `results/huge/overlapping-triples/2026-12-26-huge-elementary-7/README.md` and `generators.md` beside it, `results/huge/overlapping-triples/2026-12-26-huge-lower-5/README.md` and `results/huge/overlapping-triples/2026-12-26-huge-lower-6/overlap.md`, at commit 52d517c586dd. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), one of two separate readers of this claim; the other reader's report was not seen
other vendor: yes
claim: (1) The logarithmic comparison of `2026-12-26-huge-lower-5` (§1, and its weaker form in §6) fails in explicit finite tables, with any number of earlier steps at the same base. (2) The squared-logarithm bound for linked crossings, (\*) in §4 of `2026-12-26-huge-lower-6/overlap.md`, fails in a table with all 20 triples on six marks and 65,537 ordinary levels, which is the fewest possible.
verdict: holds as written

Counts: 0 errors, 0 gaps, 4 minor points.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

## The claim as I understood it

A table has one operation x∗y and an identity e, with the laws of P. Its elements are sorted into levels, and each row moves levels. A step from u to v at base a is a row x of level a with x(a) = u and x(u) ≤ v, where v is below the top. A chain is a run of steps at one base. λ(a,b,c) is the longest chain at base a that starts at b and ends by c. μ(a,b,c) is the same, but the start may lie anywhere from b to c.

**First comparison.** For a < b < c < d it asks that μ(b,c,d) ≥ ⌊log₂ λ(a,b,c)⌋, and the same after every composition of rows that keeps d below the top. The weaker form asks this only when there are an exact triple a → b → p and two steps p → v → c at base b, with p < v < c.

*Refutation claimed.* Put q_j = 2^(2^j). For each k ≥ 1 there is a table with exactly q_k + 1 levels below the top. In it λ(0,1,q_j) = 2^j and μ(1,q_j,q_{j+r}) = r whenever 0 ≤ j < j+r ≤ k. For j ≥ 2 and 1 ≤ r < j the comparison fails, already without any translation. There are j earlier steps at base 1 from 2 to q_j, so the premise of the weaker form holds too.

**Second comparison.** Take consecutive marks a < b < p < t, and rows p → t → r and p → C → D with r ≤ C. It asks that μ(b,C,D) ≥ ⌊log₂ λ(a,b,C)⌋².

*Refutation claimed.* One table has marks 0, 1, 2, 4, 16, 65536 and all their triples. With (a,b,p,t,C,D) = (0,1,2,4,16,65536) the left side is 2 and the right side is 4. No table with six marks, and no table in which the premise of this comparison occurs, has fewer levels.

Both comparisons were proposed as sufficient conditions for fast growth. The source never claimed that they hold in every table. What is refuted is that they hold in every table of P. The conditional growth theorems that assume them are not touched.

## What was read

- In full: the five files named above, `principles/p.md`, and the three notes they rest on: `2026-12-26-huge-lower/README.md` (rules for how rows act), `2026-12-26-huge-elementary-4/README.md` (composition of labels, §4) and `2026-12-26-huge-elementary-5/README.md` (doubling, §§2 to 4).
- As data: the certificate `2026-12-26-huge-elementary-7/p6.json`.
- As text, not run: `check.py` in `2026-12-26-huge-elementary-6` and in `2026-12-26-huge-elementary-7`.
- Not read: `2026-12-26-huge-elementary-2/tail.md`, which the doubling note cites for the lower copies. I proved the facts used from it by hand instead (see below). Also not read: `endpoint.md`, `build.py`, `exponent.py`, `iterate.py`, `prefix.py`, and the other lower-bound notes. The argument does not depend on them.
- No earlier report on P was read.

## Checked

### The counts, given the tables

1. **Action rules.** I went through §5 of `2026-12-26-huge-lower`. Rows are monotone, strictly increasing until they reach the top, fix lower levels, and carry triples to triples. The proof is complete.
2. **Two counting facts.** A step at least doubles the distance from its base. A chain of length l at b that starts at p, with a triple a → b → p, gives a chain of length 2^l at a that starts at b. Both are right, also when steps are weak.
3. **λ and μ in the first family.** The chain 1, 2, 4, …, q_j has 2^j steps, and doubling allows no more. For μ, let x be a row at 1 with x(1) = v ≥ q_j and x(v) below the top. Applying x to the chain at 0 gives x(q_j) ≥ q_j·v, so x(v) ≥ q_{j+1}. Each step therefore passes at least one more threshold. This uses only that the chain at 0 exists, so extra rows cannot change the counts.
4. **The failure.** For (0,1,16,256) the two numbers are 4 and 1, and 1 < log₂ 4. The premise of the weaker form holds with p = 2, v = 4, c = 16. All four triples on 0, 1, q_j, q_{j+r} follow from the two products in §1. Three steps at base 1 from 2 force distance 2^(2³) = 256, so 257 levels are the fewest for this pattern.
5. **The six-mark table.** λ(0,1,16) = 4 by the same bound. The row 2 → 16 → 65536 fixes 1 and carries the two steps 2, 4, 16 at base 1 beyond 16, so μ(1,16,65536) ≥ 2. Three steps there would give five from 2 and then 32 at base 0, which needs distance 2^32. So μ = 2 < 4.
6. **Optimality.** Two weak steps at p that start at t give four at b, then sixteen at a, so distance at least 65,536. The premise of (\*) supplies exactly these two steps. Marked triples supply them for six marks.
7. **A second route to (1).** The lemma and the choice of the earliest endpoint in §2 of `overlap.md` are correct. Applied to the six-mark table they give another failure of the first comparison, in a subalgebra that keeps the first five marks with all their triples. So (1) does not rest on the first construction alone.

### The first construction (`2026-12-26-huge-elementary-6`, §§2 to 5)

8. **Digit maps.** I checked the three transport rules case by case, including identities among the inner arrows. In the mixed rule the source of the inner arrow ends strictly below N, because the outer old arrow has t < i ≤ N. That is what makes the rule correct. The rules for prefixes and stretches also hold.
9. **Doubling.** I proved directly that the lower copies and the projection are homomorphisms, that the identified labels have equal rows, and that the cuts and the bottom jump persist.
10. **The extra labels.** The two identifications agree for the projection, the upper action, the rows and the maps. The equation needed for the maps is that the predecessor of f ⋆ g is the product of the predecessors, which item 8 supplies. The order of proof is sound: projection and prefix formulas, composition, transport of rows, homomorphisms, then left distributivity. The one place where an extra factor appears on the right is when t = i−1 and the multiplier has level 0. There the extra factor is the last cut, which the proper upper row kills.
11. **Reading off.** The arrow j ↦ N + j gives a row at level 1 that takes 1 to 2^N and 2^N to 2^(2N). These are the required crossings.

### The six-mark certificate (`generators.md`, §§1 to 6)

12. **Restricted generation (§2).** Every label is reached from the listed generators by products whose left factor is clean. Two maps that preserve such products and agree on the generators are equal.
13. **No circle in the order of proof.** In §3 only products with an old left factor are used. In §4 the maps are shown to preserve products with clean left factor, before anything is known about new rows. The tests (6) then give the full projection law. Only after that is (8) proved, and (8) is used with the tests (7) to get full homomorphisms. I looked for a hidden use of the full distributive law before it is proved and found none.
14. **Equation (8).** The level of the projected factor is below 2^j and the placed label is at or above 2^j. So the product stays below the old last level and the calculation is valid at each placement step. The case of the last cut is upper and is treated separately.
15. **Levels.** The tests on first images and on the last input give strict increase up to the top, and the third iterate kills exactly the right inputs.

### Small scripts of my own

I wrote a separate implementation from the text of the notes. It was not added to the repository. It covers both constructions and runs in under a minute.

- Digit maps through height 32: 211 active arrows, 570 transports, 750 associativity cases, and all predecessor and first-move formulas. No failure.
- First construction: every triple of labels tested for left distributivity, and every pair for the comparison rule, in stages 0 to 4. The last of these has 17 levels and 1,490 labels. A search over all its rows gives λ(0,1,4) = 2, λ(0,1,16) = 4 and μ(1,4,16) = 1, as claimed.
- First construction at 257 and 65,537 levels: all crossings, the full chain at 0 and all four-mark triples have the stated positions. At each size 20,000 random distributivity tests in which no side was trivial also passed.
- Certificate: all 928 records pass. My numbers of tests agree with the text: 362,824 for projection and the same for clipping, 1,823,840 mixed tests and 12,320 images. All 20 triples on the six marks are present, and the action table of the last row is as printed.
- Certificate, small stages: all label triples tested in stages 1 to 4, the last with 2,226 labels. At stages 5 and 16, 20,000 random tests each, none trivial. The stated number of labels at stage 16 follows from the recursion in §3 of the README, which I compared with direct counts at stages 1 to 4.

## Not checked

- The search that found the certificate, and the comparison with the earlier five-mark table. Neither is used.
- The conditional growth theorems and the Ramsey reductions in `2026-12-26-huge-lower-5` (§§2 to 4 and 6) and `overlap.md` (§4). I read them but give no verdict. The refutations need only the statements of the two comparisons.
- Side remarks in §5 of `2026-12-26-huge-elementary-6`, except at 17 levels. There I confirmed that no row gives 2 → 4 → 16, and that no row keeps an input above its first image below the top.
- The claim in §1 of the same note that the generators supply every triple 0 → 2^i → 2^j. The refutation uses only the chain at 0.

## Findings

Errors: none. Gaps: none.

Minor:

1. Place: the short wording of the claim, and `principles/p.md`, section on refutations.
   Problem: "refuted" could be read as if the source had asserted the comparisons for every table. It offered them as hypotheses. Also, the first family consists of tables for four marks at a time, and its own note says that it does not give all triples on the full list of marks.
   Repair: say "does not hold in every table of P", and say that the theorems assuming the comparisons stand as conditional statements.
2. Place: `generators.md`, §5, title "Three tests on generators".
   Problem: the proof also needs tests made once per record or per image: the level of the multiplier, the images of the last cut, the bottom jump and the cut at 0, the image of the last input, the first image, the prefix of each y_g, and its tags. They are mentioned in §§1, 4 and 6 but never listed together. A reader has to collect them to see that the verifier does them all. It does.
   Repair: one list of all conditions on a record.
3. Place: `overlap.md`, §2 ("We do not know an explicit six-mark table") and §4 (the row still to be constructed). Also the sentences in `2026-12-26-huge-elementary-6` and `2026-12-26-huge-elementary-7` that leave P open for arbitrarily many marks.
   Problem: later notes in the same folder answer these. The texts are dated, so this is no error, but nothing in them points forward.
   Repair: a dated note under each passage.
4. Place: `principles/p.md`, section on refutations, second item.
   Problem: the link for the squared-logarithm bound goes to the README of `2026-12-26-huge-lower-6`. The bound is stated in `overlap.md`, §4, in the same folder.
   Repair: change the link.

None of these touches a step of the argument.

## Confidence

High, about 98 percent for each part. The counts are short and were checked by hand. Each construction was checked both as a proof and by a separate program. The program does not test every triple of labels at 257 or 65,537 levels. At those sizes the result rests on the induction (first family) and on the reduction to generators (six marks).

What would change it: a failing product at a large stage, which would show a fault in one of those two arguments that both readings of the text missed; or an intended meaning of the comparisons that leaves out unmarked levels or the identity translation. The source states that both are included.

## What the result depends on

- `2026-12-26-huge-lower/README.md`, §5 (action rules) and §2 (products of overlapping triples): draft. Checked here as far as used.
- `2026-12-26-huge-elementary-4/README.md`, §4 (composition of labels): draft. Checked here as far as used.
- `2026-12-26-huge-elementary-5/README.md`, §§2 to 4 (doubling and lifting): draft. Checked here as far as used.
- No published theorem is used in the refutations, and nothing was looked up on the web.
