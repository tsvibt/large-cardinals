# Report: Five marks: order and transport alone cannot give more than 66 levels (reader b)

Written by Anthropic Claude (model claude-opus-5-6) on 2027-01-01 from [results/f/small-witnesses/f-five-marks.md](../../results/f/small-witnesses/f-five-marks.md), read before it was committed, on top of commit b03643d36859. SHA-256 of the note begins 94c929a623f1, of the script a4e7e22348f4. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate reader who took no part in the note and did not read the other report
other vendor: no. Writer and reader are the same model, so this is not an independent reading
claim: Lemmas 1 to 3, the Theorem and the Corollary. There is a level system with exactly 66 ordinary levels in which F(5) holds for the marks 0, 1, 2, 4, 65, and no level system for F(5) has fewer. In this system no D of level 4 has D(4) at least X(2) and D(D(4)) ordinary.
verdict: holds as written

The verdict covers the lemmas, the theorem and the corollary. Findings 1 and 2 are about a side remark in §5 and about the printed output. They should be repaired, but no step of the argument uses them.

## Checked

**Definitions and Lemma 1.** (L1) and (L2) are Lemma 1 of the source note. (L3) is reflexivity of the preorder. If x(δ(y)) is ordinary, then x*y is not e, so it is a proper element and gives the map asked for in (T). F(5) speaks only of level actions.

**Lemma 2.** Every case was redone by hand, including v = ∞, x(v) = ∞ and z being already a clip. It was also tested from the definitions. For N up to 5 all level maps and all pairs with an ordinary product level were used, for N = 6 a random choice of 1,500 pairs. For each pair up to 20 maps z satisfying (T) were tried, with all clips of x and y. This gave 44,634 instances and no failure. For some pairs from N = 4 on no z exists at all, so (T) is a real condition.

**Lemma 3.** Both proofs of the source note were followed with "some z as in (T)" in place of x*y.

- Theorem 2: the products X with X₁ and X₂ have level b. The values at b and d come from (T) at i = a and i = b. The four further rows at level a come from (T) in the same way. The values v = X(c) and u = X(w) are ordinary by rule 2, because c and w are below d.
- Proposition 3: D fixes b, and D with B₁ gives b → s → D(v). In the doubling of lists each old row r : a → x_j → x' gives a row a → R(x_j) → R(x'), with R(x') ordinary and at most R(x_{j+1}).
- No step uses equality of elements, associativity of any kind, or uniqueness of z.

**The ten maps.** The table in §3 was typed in again from the note and agrees with the script. Each map satisfies (L1) to (L3). Rules 1 and 2 were checked by hand.

**The script.** It was read in full and run on an unchanged scratch copy, except for one added line that saves the maps. It reports closure, no failure, no D with D(4) at least 16, and 8 as the largest D(4). It took 196 seconds. The loop can end only after a sweep in which no stored map met a new partner, so all pairs are covered. The set of clips that it keeps is exactly the clip closure.

**A direct check that uses neither Lemma 2 nor the rule star.** A separate program in C took the saved maps, formed all clips, and tested the definition of a level system on the whole result:

| question | result |
|---|---|
| maps in the clip closure | 38,543, all are level maps |
| pairs x, y with x(δ(y)) ordinary | 972,242,727 |
| pairs with no z that satisfies (T) | 0 |
| triples of marks with a row (rule 1) | 10 of 10 |
| quadruples of marks with a row (rule 2) | 5 of 5 |
| maps D of level 4 with D(D(4)) ordinary | 168 |
| those with D(4) at least 16 | 0; the largest D(4) is 8 |

Every z that was found was compared value by value, not only by its hash. As a test of the program, 60 of the stored maps were removed. It then reported 467,644 pairs without a z.

So the upper bound no longer rests on the script of the note alone. The direct program is not in the repository.

**The rule star in words.** It was programmed again from the text and compared with the script on 60,000 random pairs. There was no difference.

**Corollary.** It follows from Lemma 3. With 66 levels the case of equality forces X(2) = 16 for every X, so the direct count covers every choice of X.

**Base theory.** The lemmas use induction on numbers only. The computation is a bounded check on finite sets. No set theory enters.

## Not checked

- The source note's own results beyond Lemma 1, Lemma 2(2), Theorem 2, Proposition 3 and the case of equality.
- The second program of the writer that the note mentions. It is not included, as the note says.
- Whether the system comes from a table. The note does not claim it.
- No literature was needed or looked up.

## Findings

1. Place: §5, third bullet, "so they act on levels in the same way".
   Problem: this is not shown in general. The elements b₁, b₂, b₃ come from the proof of Theorem 1 of the source note, and that proof allows other levels between q and r. For such a level i the value b(i) lies between r and s. If b(i) is at least t, then b₁ sends i to ∞ and b₂ does not. The source excludes this nowhere. The statement is right when r is the next level after q, as in the 28-element table. We looked at the 336 pairs of rows in the Laver tables A_5 to A_8. In all of them r is the next level after q, so they do not test the doubtful case.
   Repair: add "in the 28-element table" or "if there is no level between q and r". Nothing else depends on the remark.
2. Place: §3, "What the script printed".
   Problem: the counts of stored maps and of checked results change from run to run. The script loops over a Python set of byte strings, and the order of such a set depends on a random hash seed. Our full run stored 37,497 maps and checked 82,254,996 results in the last sweep. The note has 37,481 and 80,678,337. Runs of one sweep with the seeds 0 and 1 stored 37,434 and 37,479. The number 38,543 with clips and both facts about D were the same whenever we saw them. A reader who repeats the run may think that something is wrong.
   Repair: loop over the set in sorted order and print again, or say that these two counts vary.
3. Place: §5, second bullet, "Lemma 2(2) of the source note is an example".
   Problem: the sentence uses that x(v) = ∞ gives x*c = x*U_v(c) for every x. This is a step inside the proof of Lemma 2(2), not its statement, which is about x = U_v(y).
   Repair: write "the proof of Lemma 2(2)".
4. Place: the script, all checks.
   Problem: the checks are `assert` statements, and Python skips them when it is started with the option -O.
   Repair: one line in the usage text, or explicit tests. The printed run is not affected.

## What the result depends on

- [Small witnesses of F](../../results/f/small-witnesses/README.md), Lemma 1, Theorem 2, Proposition 3 and the case of equality: checked by a second reader (two readers, the same model as the writer).
- The computation above. It was repeated here with the script of the note and confirmed by a separate program of the reader.
