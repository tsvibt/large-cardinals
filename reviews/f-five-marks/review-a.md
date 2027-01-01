# Report: Five marks: order and transport alone cannot give more than 66 levels

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from [results/f/small-witnesses/f-five-marks.md](../../results/f/small-witnesses/f-five-marks.md), not yet committed (working tree on top of commit b03643d36859; SHA-1 of the note read: 8df799d5bda776c6ec1425a7ac08d5cc26cf192b, of the script: 1b8805da27a57ae1058fa20ceee0dfbde77b5bbe). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader a, a fresh reader who took no part in the note and has not seen another reader's report
other vendor: no, both are Claude, and the same model
claim: the level actions of a table form a level system (Lemma 1); clips of a set that is closed up to clips form a level system (Lemma 2); Theorem 2 and Proposition 3 of the source note hold for level systems (Lemma 3); there is a level system with exactly 66 ordinary levels in which F(5) holds for the marks 0,1,2,4,65, so 66 is the exact minimum for level systems; in it no D of level 4 has D(4) >= X(2) and D(D(4)) ordinary
verdict: holds as written

The verdict covers the three lemmas, the theorem and the corollary. The findings below concern the printed output and the remarks in §5 and §3. None of them touches the claim. They should be repaired before the note is called finished.

## Checked

I read the whole note, the whole script, and the source note's definitions, Lemmas 1 and 2, Theorem 2, the case of equality, Proposition 3 and the rest of its §5.

**Base theory.** A level system here is a finite set of maps on a finite set. The lower bound is an induction on numbers. The upper bound is one finite object and a finite check. So Peano arithmetic is more than enough, and no largeness assumption enters. No step is circular: the lemmas do not use the computation, and the theorem uses only Lemmas 2 and 3 and the computation.

**Definition.** By (L1) the level δ(f) is the least level that f moves, so it is determined by f. (L2) gives weak monotonicity everywhere, which the proofs use in the other direction too.

**Lemma 1.** (L1) and (L2) are items 1 and 2 of Lemma 1 of the source. (L3) is reflexivity x ≤ x. If x(δ(y)) is ordinary, then x*y is not e, because only e has level ∞. Transport is item 3 of that lemma. F(5) speaks only about actions on levels, so it carries over.

**Clips.** A clip satisfies (L1) to (L3) and has the same δ. The note leaves (L1) and (L2) to the reader; both are immediate. A clip of a clip is the clip at the smaller bound.

**Lemma 2.** I checked every case, including u = ∞, v = ∞ and values ∞ of x, y and z. The bound w lies above δ(z): u does, because x'(δ(y')) is ordinary, and x(v) does, by (L2). The equivalence on the right side needs both directions of monotonicity, and both are available. On the left side the case x(i) ≥ u uses y(i) ≥ i, which is (L1). I also tested the lemma by brute force: for 3, 4, 5 and 6 ordinary levels I drew random sets of level maps, closed them until the hypothesis held, and tested every pair of clips. In 478 systems there was no failure.

**Lemma 3.** I went through both proofs with level maps in place of rows. In Theorem 2 the products are X*X_1, X*X_2, and B_1, B_2 applied to X_1, X_2. Each has an ordinary value x(δ(y)), and only levels and transported values are used. In Proposition 3 the products are D*B_1 and the products R*(old row) with δ(R) = b and old rows at level a. There R fixes a, so the new level is a. The argument never uses that a product is one fixed element, and never uses the distributive law beyond (T). Clips are not used. The choice of some z for each pair is harmless, since finitely many choices are made.

**The ten maps.** I compared the table in the note with the list in the script: they agree. I checked rule 1 and rule 2 by hand for all ten triples and all five quadruples. The fourth mark is 4 only for the triple 0,1,2.

**The script.** The loop ends only after a sweep in which no list of any level has grown, so every pair of stored maps has been treated. Two maps y with the same composite x∘y and the same level are treated once, which is correct because (T) depends only on these. Each proposed z is compared with the composite at all 67 places. Its level is tested. It is either tested as a level map or is a clip of a map that was. So the hypothesis of Lemma 2 is what the script checks. I ran it again. It ended with "closed" and no failed assertion, in 196 seconds. The result was the same, but some counts were not (finding 1).

**An independent computation.** I wrote a second program in C that follows the description of the rule star in words. I had read the script before, so the two are separate in code but not blind to each other. The C program uses no clips and no grouping of pairs, so it does not rest on Lemma 2. It closes the ten maps under the rule star and tests (T) at every level, the level of z, and (L1) to (L3) for every pair. It closes at **38543** maps after 972,242,727 pairs, without a failure. This equals the number of maps with clips that the script reports. So the ten maps lie in a level system that is closed under the rule star itself. Among its maps of level 4 with D(D(4)) ordinary the largest D(4) is 8. Exactly one of its maps is a row 0→1→4 that satisfies rule 2 for the last mark, namely the one with X(i) = 4^i. Every one of the 66 levels is the level of some map in the system.

**Exact minimum.** The lower bound counts the levels from the first mark to the last, and the system has no others. So the minimum is attained.

**Corollary.** Proposition 3 in the form of Lemma 3 applies to any marks and any X as in Theorem 2, so the statement for every X is justified. The direct check for X(2) = 16 agrees.

**§6.** The last open question is stated correctly. By the case of equality a table with 66 levels has the three rows named there, and the level system has them too.

## Not checked

- Theorem 1 of the source note and its count of elements, which this note uses only in remarks.
- The writer's own second program, which is not in the repository. Nothing rests on it.
- No literature was looked up. The note cites none outside this repository.

## Findings

1. Place: §3, "What the script printed".
   Problem: the printed block is not reproducible. My run of the same file printed 37480 stored maps (the note has 37481), and 74215962, 82143278, 82143278 results checked (the note has 80179654, 80678337, 80678337). The cause is `for comp in {...}` in the script. It runs through a Python set of byte strings, whose order changes from run to run. The order decides which maps are stored before a map that they are clips of. Two more runs with fixed hash seeds gave 37434 and 37479 stored maps. The number of maps with clips, 38543, was the same in all runs, and so were the last three lines before the time.
   Repair: sort that set, or say beside the output that the number of stored maps and of results depends on the order and only the other lines are fixed.

2. Place: §5, third item, "so they act on levels in the same way".
   Problem: this is stated without a reason, and for a general table it does not follow. If there is a level i strictly between q and r with b(i) = t, then b_1, b_2 and b_3 send i to ∞, t and s. The source note allows levels between q and r. I have no table in which this happens: in A_6 to A_9 the levels q and r were adjacent in every case I tried, and the three actions agreed.
   Repair: say "in the table with 28 elements". It has only the five levels p, q, r, t, s, so nothing lies between q and r, and the sentence is then true.

3. Place: §5, first item, "Every proof that uses only the order of the levels, clips, products and transport stays at 66 or below".
   Problem: in a table every ordinary level is the level of some element, and a proof of this kind may use that (the clips of the source note do). The definition of a level system does not ask for it, so the sentence needs one more fact about the system of §3.
   Repair: add that every level from 0 to 65 is the level of some map in the system. My computation confirms it. It is also harmless in general: for an ordinary level v let k_v be the identity below v and ∞ from v on. Adding all k_v to a level system that is closed under clips gives a level system again. For x(v) ordinary, k_{x(v)} satisfies (T) for the pair x, k_v. For δ(y) < v, the clip of y at v satisfies (T) for the pair k_v, y.

4. Place: §3, "The rule star, in words".
   Problem: it does not say that a proposed value of 66 or more is read as ∞, which the script does.
   Repair: add that half sentence. Nothing in the proof depends on it.

5. Place: source note, end of §5, "or even to a system of level actions closed under transport".
   Problem: the sentence says this is not known. The theorem gives a system with such rows X_1, X_2 and X, so the reader of the source note should be sent here.
   Repair: a dated line in the source note by the writer's side, once this note has passed.

## What the result depends on

- [Small witnesses of F](../../results/f/small-witnesses/README.md), Lemma 1, Theorem 2 and Proposition 3: checked by a second reader of the same model. I read these proofs again for Lemma 3 and found no gap.
- The finite computation in [f-five-marks-levels.py](../../results/f/small-witnesses/f-five-marks-levels.py), for the upper bound only.
