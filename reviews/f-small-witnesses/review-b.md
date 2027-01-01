# Report: Small witnesses of F, 28 elements for four marks and at least 66 levels for five (reader b)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from [the note](../../results/f/small-witnesses/README.md). The note was not yet committed when it was read. The branch stood at commit 32234a0a8ff2, and the SHA-256 of the note begins with 1b756438f538. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b, a separate job that took no part in the note and did not open the report of reader a
other vendor: no; writer and reader are the same model and may share blind spots
claim: (1) Every finite table satisfying F(4), or only P(4), has at least 28 elements, e counted. (2) Among all subalgebras of the Laver tables A_3 to A_9 that contain e and satisfy F(4) on four of their own levels, there are none in A_3 and A_4, and the least size is 28 in each of A_5 to A_9; the 28-element tables found have no proper homomorphic image that keeps e isolated. (3) Every table satisfying F(5) with marks a<b<c<d<p has at least 16(d-a)+2, so at least 66, ordinary levels, and hence at least 89 elements; exactly 66 levels force the marks 0,1,2,4,65 and X(i)=4^i for i at most 3. (4) In an F(5) table with fewer than 257 ordinary levels, every row D at level d with D(D(d)) ordinary satisfies D(d)<X(c).
verdict: holds as written

I found no false step in any of the four claims. The findings below concern sources and wording. None of them changes a statement or a proof.

## What was read

The whole note, the whole of [search.py](../../results/f/small-witnesses/search.py) and its [recorded output](../../results/f/small-witnesses/search-output.txt), and the [page for F](../../principles/f.md). Of the sources, I read the action rules and the counting section of [Four marks require exactly 28 elements](../../results/huge/overlapping-triples/2026-12-26-huge-elementary/README.md), §5 and the passage on 28 elements of the [variants note](../../results/f/full-domain-triples/drafts/huge-P-variants.md), and §2 of the [proof length note](../../results/f/proof-lengths/F-proof-lengths.md). I used no work from outside the repository.

## Checked

**Definitions.** The table, the order, and rules 1 and 2 agree with the page for F. Rule 2 speaks of every level below the third mark, and its row may depend on all four marks. In Theorem 2 rule 2 is used for the quadruple (a,b,d,p). Its third mark is d, so it does bound X at c and at w, as the proof needs.

**Lemmas 1 to 4, by hand.**

- Lemma 1: every identity between left multiplications was derived again. Strict increase is proved before x(i) ≥ i, and x(i) ≥ i before the fixed levels. There is no circle.
- Lemma 2: part 2 needs only x*k_v = e. The case v = ∞ is harmless in both parts.
- Lemma 3: all values of z, f, g, h and h*x. The levels of a subalgebra are some of the old levels, so rule 2 for x is inherited.
- Lemma 4: the clipped row also gives ∞ above s in the old table, because it gives ∞ at s and is monotone.

**Theorem 1, by hand.** I checked the level and the first move of each of the ten products, the further values of the nine elements, and that clipping at j⁺ removes every second value. The two delicate groups are right. For b₃, both b₃*g = e and b₃*(g*c) = g*(b₂*c) hold. For y and U_s(y), the clip formula applies because s is the last ordinary level of A′. The groups 6, 8, 9, 3, 2 are disjoint. The 22 elements with a first move lie in the original table, and the other N+1 elements have square e, so the count N+23 is right.

**Theorem 2 and its corollaries, by hand.** I recomputed B₁, B₂ and the six rows at level a from transport, and again with a small symbolic program. All values used are ordinary. The chain of doublings gives u−a ≥ 16(d−a), and p > u gives the last level. I then listed by program all integer choices of (b,c,d,w,B₁(c),v,B₂(c),u) with a = 0 that meet the distance inequalities, for small widths. Width 66 has exactly one: (1,2,4,3,8,16,32,64). This confirms the case of equality. The remark on at most 81 levels is right.

**Proposition 3, by hand.** I tested the induction on lists at the point where the last entry is replaced by y and the old list is then moved by R. The rows for the moved steps stay at level a, because R fixes a. Their values are at most y′, which is ordinary. The third row needs only D(v) ordinary and s ≥ v, which is the assumption made for the contradiction. The three uses of R give length 8, so at least 257 levels. All four lines of the table of rows D are right, including X₃(w) < p from rule 2 for (b,c,d,p).

**The picture after Proposition 3.** The five level actions i+1, i+2, 4i, 16i, 4^i meet every estimate of Theorem 2 with equality. I also looked for a longer list from the same rows. The row B₂ cannot be applied from v on, because B₂(v) = X(d) = ∞. It can be applied only to the part of the list up to d, which gives 4+2 = 6 steps and again the factor 64.

**The script.**

- It tests what the note says. Its completeness argument is right: reflexivity puts every proper element of a subalgebra of the class in G, and Lemma 3 puts a generated member inside each member. A subalgebra of A_n that is a table must contain 0, because only 0 is idempotent there. So the condition "contains 0" excludes nothing.
- I reran it on a copy: 7 seconds, 46 MB, no failed assertion. Apart from the timings, the output is identical to the recorded output.

**My own program.** I wrote it from the definitions and took no code from search.py. It reads levels from the order alone, not from powers of 2, in every table that it tests in full.

- A_3, A_4, A_5: it lists **all** subalgebras that contain 0 (18, 149 and 4,852) and tests P(4) and F(4) on every choice of four levels. None in A_3 and A_4. In A_5 there are exactly five, with sizes 28, 29, 29, 30, 31, and each satisfies both P(4) and F(4). This check does not use Lemma 3.
- A_5 to A_9: it finds the same numbers of pairs (3, 15, 63, 255, 1026), the same ten smallest sizes, the same largest sizes, and 1, 2, 3, 4, 6 tables with 28 elements. All of these 28-element tables are isomorphic to the one in A_5, also across different n.
- On 135 of the generated tables (all 18 from A_5 and A_6, and samples of tables with at most 60 elements from A_7 to A_9) it checks left distributivity on all triples, Lemmas 1 and 2 on all elements and levels, at least 22 elements with y*y ≠ e, and at least N+23 elements. It does the same on a proper image of each of four of these tables.
- Images: for each 28-element table it computes, for every pair of different elements of one level, the smallest congruence that joins them. Each of these congruences joins e to another element. So no proper image keeps e isolated. This is a different method from the one in search.py.

## Not checked

- The uniqueness of the 28-element table among all tables. The note does not claim it.
- The numbers of tables in A_8 and A_9 with no proper image (235 of 255, 862 of 1026) were reproduced only by rerunning the script of the note, not by my own program.
- The statement that a hand search found no further forced row in §5. The note says that this is not a proof.
- Claims (3) and (4) have no example to test them on. No table for F(5) is known here, and the tables A_n with n ≤ 9 do not contain the rows of Theorem 2. These claims rest on the hand check.

## Findings

All are optional improvements.

1. Place: "In short", second point, "The bound used so far was 17".
   Problem: no source is given. I found 17 in the repository only as the least width for P with five marks. I found no note that states it as a bound for F. The proof length note has explicit bounds only from six marks on.
   Repair: say that 17 is the width bound for P with five marks, and link the note that proves it.
2. Place: header, "Theorem 1 is not new. Its statement and its counting proof are in the last note named above".
   Problem: the source states the bound 28. I did not find there the sentence on 22 elements with y*y ≠ e, or the general bound N+23. The corollary of 89 elements uses the second.
   Repair: say that the bound 28 is from the source, and that the count N+23 is added here.
3. Place: §4, table, column "sizes found, smallest first".
   Problem: the paragraph above defines the class as all subalgebras. The column lists only the sizes of tables generated by two rows. In A_5 the class also has a member of size 30 and a second one of size 29. The least sizes are not affected.
   Repair: call the column "sizes of the generated tables".
4. Place: search.py, comment in width_control, "they need at least 65 levels".
   Problem: the note says 66. Both are right. The function does not ask for the bound p, and without p the argument gives the 65 levels from a to u.
   Repair: add that reason to the comment.

## What the result depends on

Nothing outside the note. It uses only the definitions in its §1 and proves every lemma it needs. The draft sources are cited for credit, for the example in A_5, which the script checks again, and for the comparison number 257, which appears in §5 of the variants note for rule G.
