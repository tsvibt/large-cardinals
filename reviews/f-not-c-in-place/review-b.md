# Report: Every witness of F can be changed into one where the continuation rule C fails on all its marks

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from [the note](../../results/f/full-domain-triples/F-without-C-in-place.md). The note was not yet committed. The text read has SHA-256 beginning `a710bf0a2d73`, in a working copy at commit 0aad99505639. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b, a separate job that took no part in the work
other vendor: no; both writer and reader are Claude
claim: Over PA, for every k >= 4, a finite witness of F(k) with n labels can be turned into a finite witness of F(k) with the same marks, of at most 1+(n-1)^2 labels (first version) or 1+(n-1)·binom(k,3) labels (second version), in which C fails on every set of at least four marks for every choice of rows, labels v and endomorphisms T. In the second version the test x\*x = L_v^3(y) also fails on every set of marks that contains the first three and one more.
verdict: holds as written

The other reader's report exists in this folder. I did not open it.

## What was read

- The note, every line.
- [tagged-table-check.py](../../results/f/full-domain-triples/tagged-table-check.py), every line, and its output when rerun.
- [The variants note](../../results/f/full-domain-triples/drafts/huge-P-variants.md), from the start to the first part of §4, for the definitions of F and C, the one-product test and the 28-element table.
- [The compatible-rows note](../../results/f/compatible-rows/README.md), for the comparison made at the end of §5.
- [The page of F](../../principles/f.md), for the definition of F.

## Checked

**Definitions.** The table laws, the preorder, F and C agree with the variants note and with the page of F. In particular:

- F asks for a row that may depend on the later mark d. The note keeps this.
- C asks for one row per triple that serves all later marks. The note refutes more: no row serves even one later mark.
- v is required at level d in C. The proof never uses this, as the note says.
- The note defines C only on a set of marks. With three marks the continuation part is empty, so "at least four" is the right bound.

**Lemma 1.** I derived each identity again from distributivity.

- The rules U_u U_y = U_{U_u(y)} U_u and U_u L_y = L_{U_u(y)} U_u are correct. So are U_y L_y = U_y and, for p ≤ q, U_p U_q = U_p.
- In (2), totality is used once, to get w < q from "not q ≤ w". The two comparisons of w with p are both right.
- The claim on strict increase uses totality once more, and part 1. The induction along the chain covers the case where a value reaches ∞.
- In (3), the case i ≥ δ(u) uses only the definition of the preorder. The cases i = ∞ and u = e are consistent.

**Lemma 2.** I checked the order of the factors, since this is where a slip is most likely. All factors before the first one that moves a fix a, but they may raise b and c. The note allows for this with b' and c'. The three bounds and the chain u(u(u(a))) ≤ u(c) ≤ u(c') ≤ d are correct. The empty word and factors equal to e cause no trouble. The remark on order 4 is right (row 1 of the classical table with 32 labels).

**Lemma 3.** I went through the cases of distributivity with E in each place, including P\*Q = E. The tag on both sides is the tag of R. The cube test, and so the preorder, is pulled back along the projection.

**Lemma 4.** The factor Q lies in the generated algebra, so the word is a word of that algebra. This is needed for Theorem 5, and it holds.

**Theorem 5.** The product x\*ĝ has level b, so it is not E. Hence T(ĝ) is not E and has tag g. T and D agree on ĝ and both preserve products, so they agree on ĝ, ĝ\*ĝ and ĝ\*(ĝ\*ĝ), whose levels are a, b, c. This contradicts Lemma 2 in H_G. The theorem uses only one input of equation (1). There is no circular step.

**Main claim, first version.** Every nonidentity label of A occurs with its own tag, so the levels are the same and ĝ acts as g does. The count is right.

**Main claim, second version.** The bound for the next mark gives the bound for all later marks. All marks are levels of H_G because k ≥ 3 puts each mark in some triple. The levels of H_G are among those of A, so the condition "for every i < c" can only become easier. The count is right.

**Proposition 6.** x\*x has the tag of x, and L_v^3(y) has the tag of y. Extensivity and the choice of the first three marks force the triple of g to be (a,b,c). The remark after the proof, on the case x = ĝ, is also right, and holds for every four marks.

**Base theory.** All objects are finite, all quantifiers over T, v and x are bounded by the table, and the inductions are on finite chains and on generation of a finite algebra. PA is enough, also for nonstandard k.

**§5.** The first-version quotient by "no level tells them apart" gives A back when A is reduced: the projection is onto, and parameters can be projected. The comparison with the compatible-rows note is correct. The row changed there is b→c→d, and its cut kills the levels strictly between c and d. Such a level exists, because a row x:a→c→d has c < x(b) < d.

**§6.** The richer tags satisfy distributivity when f_e is the identity and f_x f_y = f_{x\*y} f_x. I checked the case x\*y = e too.

## Computations

The script of the note was rerun (0.2 seconds). Every number in the table of §7 was reproduced: 69 and 69, 335 and 243, 31 and 28 classes, and no solutions after tagging.

I wrote a separate program, sharing no code with that script. It computes levels from the preorder itself and not from valuations.

| test | result |
|---|---|
| 288 random order-3 subalgebras of the classical tables with 8 to 128 labels (at most 100 labels each): Lemma 1 on all labels and levels | holds |
| the same tables: Lemma 2, by full search of the triples of levels that words can reach | no shift of three levels |
| 864 tagged tables made from them with random sets G, or with every label as its own tag for small tables: size bound, preorder and Lemma 1 | hold |
| all three laws by direct search in the 796 tagged tables with at most 90 labels | hold |
| Theorem 5 in the tagged tables: 444 pairs of a tagged table and a selected row, every x, every possible T(ĝ), **every** v (not only level d) and every later level d | no solution |
| Proposition 6: 67 random choices of four levels with the first triple and at least two others present, one random row per triple present | no solution |
| control: the same tagging of the full table with 32 labels, which has order 4 | a shift of three levels exists, as it should |

For the two examples:

- 28 labels: the algebra generated by 25 and 2 omits 1, 5, 9, 17. A search of all 32 endomorphisms fixing e finds exactly one that moves the levels 0, 1, 2 to 1, 2, 4. No x and v satisfy equation (1) for it. So C fails, as the variants note says.
- The table is reduced. Labels 18 and 26 act alike on levels, and (z\*25)\*2 has different levels at z = 18 and z = 26.
- 31 labels: T = multiplication by 1 moves the levels 0, 1, 2 to 1, 2, 4, row 17 is 0→1→2, and L_16^3 T = L_17 on all labels. The script tests the last fact but not the first two. They hold.

## Not checked

- I did not check the other results of the variants note, or the proofs of the compatible-rows note. The claim does not use them.
- No example with five or more marks was computed. I know of no small witness of F(5) in the material I read.
- The two questions in §6 are open. I did not try to settle them.

## Findings

There are no errors and no gaps. The following points are optional.

1. Place: §4, first version, and §5, second bullet.
   Problem: none. The result is stronger than stated. In the first version C fails on **every** set of at least four ordinary levels of the table, marked or not.
   Repair: one could add this. Let a<b<c<d be the first four levels of such a set. If H has a row x:a→b→c, its projection g = π(x) is a row a→b→c of A and lies in G, so Theorem 5 applies. If H has no such row, C fails at once. So choosing new marks in the same table does not help either. My program confirms this for the tables with 335 and 243 labels. The argument does not cover the second version, where g need not be in G.
2. Place: "In short", "It also works only through labels that no level can tell apart", and §5, third bullet.
   Problem: this is exact for the first version, which is the one §5 argues about. In the second version more can happen, because the projection of H_G may be a proper subalgebra of A. From the 31-label table, where C holds, the second version with rows 25, 13, 3, 2 projects onto the reduced 28-label table, where C already fails.
   Repair: say "in the first version" in the summary too, or mention this example.
3. Place: §5, second bullet, "no argument can show that C holds in the given table after discarding marks, however large k is".
   Problem: this is meant for those k for which F(k) has a witness, and for sets of at least four remaining marks. Both conditions stand in nearby sentences but not in this one.
   Repair: add "if F(k) has a witness" and "down to any four".
4. Place: §7, line "C before tagging", 31 labels.
   Problem: the script does not assert that row 17 is 0→1→2 or that T moves the levels 0, 1, 2 to 1, 2, 4. Both are true (see above).
   Repair: two more assertions in the script.

## What the result depends on

No other result in this repository. The remark in §5 on the 28-element table uses §2 of the variants note, whose header gives that table as checked by a second reader. I also confirmed it here by direct search.
