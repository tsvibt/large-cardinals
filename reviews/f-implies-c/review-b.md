# Report: Does F imply the continuation rule C? (reader b)

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/f/full-domain-triples/f-implies-c.md`, read in the working folder before its first commit, on top of commit 9634e290095b (SHA-256 of the file read starts with 4f4300bfdd2f). Not peer reviewed.

writer: Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), in a separate job that took no part in the work. Reader b: the computations, the small cases and the definitions, after a reading of the whole note
other vendor: no. The reader is the same model as the writer, so the two may share blind spots. The report of reader a was not opened
claim: F ⇒ C for all sizes stays open. Proved over PA: Theorem 1 (a continued row is the same as a one-row extension of the cut table), Lemma 2, Proposition 3 (C′(k+1) ⇒ C(k)), Propositions 4 and 5 (C(k) ⇒ F⁺(k), and the tame and wild cases), Theorem 6 (the length rule fails for every row used in the second rule of F)
verdict: holds with repairs named

Every numbered statement and every proof in the note holds as written. The repair concerns the sentence in §5 about "any stronger base", which is false as it stands. Finding 2 is an addition: sub-question 3 of §6 has a negative answer, by a table with 11 labels.

## Checked

**Definitions and facts (§1).** F(k), C(k) and the action on levels agree with §1 of the source note. The length is an ordinary level for every label other than $e$. Both consequences at the end of §1 follow from distributivity. The facts on roots and the quotient with one root on each level were read in the partial-functions note, §§1.1 and 1.2, and hold for the use made of them here.

**Theorem 1.** All eight patterns of three factors with at least one $t$ or none are in the table, and each line is right. I looked separately at the cases where a factor or an inner product is $e$. The order is right for $u=t$, for $w=t$ and for both. In 2 ⇒ 1, $v^3$ with $v\in B$ kills level $d$ because the order on $B$ is given by third powers. $v^3(t)\ne t$ holds because $t$ does not kill $c$. The passage from $A$ to $A_d$ and back is right, also when $d$ is the highest ordinary level.

**Lemma 2.** Both cases and the downward induction are right. The induction hypothesis is used for the level $i'=y(i)$ and the label $y*y$, which has exactly that level.

**Proposition 3.** The count of marks is right: $c\le m_k$ leaves a next mark $d_0\le m_{k+1}$, and $d\le m_k$ leaves a mark $d'$ above $d$. One row $\hat x$ serves all later retained marks. An endomorphism that fixes $e$ acts on the quotient.

**Propositions 4 and 5.** The equality $x(m)=T(m)$, the strict increase below $x(m)$ and the value at $x(m)$ are right. The bound for the next original mark gives the bound for all later marks. The Ramsey step is right, and the wild case is the exact negation of (2) for the chosen rows.

**Theorem 6.** $b-1$ exists, $\beta$ is ordinary, and $s=x(b-1)+1\le\beta$. The lengths of $X$ and $Y$, the level $m=b$, the value $Y(b)=c$ and the length $b$ of $Y*X$ are right. The hypothesis of the length rule, $\delta(X)=a<\ell(Y)=s$, holds as well. So one pair $(Y,X)$ refutes the rule in every table with F on four marks.

**Computation.**

- I read and reran the author's script. It gives the numbers of §7 (7.7 seconds).
- The script skips, without a message, any case where no continued row is found. I counted the skips in a copy. There are none: all 11 rows that stop after exactly four levels in the classical tables with 32, 64 and 128 labels pass every stage.
- My own program, which shares no code with the script, lists all endomorphisms fixing $e$ of the tables with 28 and 31 labels. There are 32 in each. For levels 0, 1, 2, 4 the 31 labels have exactly one pair (x, T) with (1), and the extension of Theorem 1 passes all laws, the order and the trajectory. The 28 labels have none, for any four ordinary levels. Row 25 is the only row 0 → 1 → 2 there.
- The author's controls use only classical tables. I tested Theorem 6 on 198 other tables with 11 to 15 labels found by a search (finding 2). It holds for all 467 rows that satisfy its hypothesis. That search uses Lemma 2 and one root on each level to cut branches, so it is no test of Lemma 2.

## Not checked

- The upper bound used in finding 1 (ZFC with one 2-huge cardinal proves Q, and Q ⇒ C) is taken from the earlier reports.
- The two dead ends in §4 (adding all continuations at once, and the added level below $c$) are told and not written out. Nothing in the note rests on them.
- The remark that equality in the length rule would force all continuations is motivation and was not checked.

## Findings

1. Place: §5, first item ("neither proved nor refuted, over PA or any stronger base"). Also the `Status:` line, and §6, item 1, last sentence.
   Problem: this is false for strong bases. The variants note gives Q from ZFC with one 2-huge cardinal, and Q ⇒ C. Both are checked by second readers. So that theory proves C for all $k$, hence F ⇒ C, hence also F⁺ and F ⇒ F⁺. If the theory is consistent, then PA, and ZFC too, cannot refute F ⇒ C or F ⇒ F⁺. What is open is whether PA, or another base not known to prove C outright, proves F ⇒ C.
   Repair: in §5 and in the status line write that the implication is open over PA, that it holds trivially over any theory that proves C, such as ZFC with one 2-huge cardinal, and that no consistent extension of that theory can refute it. In §6, item 1, add that the case "F true and F⁺ false" cannot occur if there is a 2-huge cardinal. So the realistic negative outcome is that PA does not prove the implication, or that it fails on single tables.

2. Place: §6, item 3 ("Is $(x*x)(i)\le x(i)$ for all levels $i$ in every table?"), and the last sentences on this in §7.
   Problem: the answer is no. Here is a table with 11 labels 0, …, 10, where $e=10$. The levels of the labels 0 to 10 are 0, 0, 0, 0, 0, 1, 1, 2, 3, 4, ∞. Line $x$ lists $x*0,\dots,x*10$.

   ```
    0: 10 10 10 10 10 10 10 10 10 10 10
    1:  5  6  6  6  5  8  8  9 10 10 10
    2:  5  5  5  5  5 10 10 10 10 10 10
    3:  5  6  6  6  5  8  8 10 10 10 10
    4:  8  8  8  8  8 10 10 10 10 10 10
    5:  0  0  0  0  0 10 10 10 10 10 10
    6:  0  4  4  4  0  8  8 10 10 10 10
    7:  0  2  2  2  0  5  5 10 10 10 10
    8:  0  2  2  2  0  5  5  7 10 10 10
    9:  0  3  2  3  4  5  6  7  8 10 10
   10:  0  1  2  3  4  5  6  7  8  9 10
   ```

   A separate program checked the three laws for all triples and the total preorder by third powers, straight from the definitions. Label 1 is a row 0 → 1 → 3 with $x(2)=4$, so it is alive on every level below $c=3$. Its square is label 6, and label 6 kills level 2. So $(x*x)(2)=\infty>x(2)=4$.
   One more label gives a bound $d$. Add a label $r$ on a new level just below ∞, with $r*y=y$ for the old $y\ne e$, $r*r=e$, and $x*r=e$ for every old $x\ne e$. The result is a table with 12 labels (checked the same way). For the levels $a,b,c,d=0,1,3,5$ the row 1 satisfies the bound of F, since $x(2)=4<5$. It fails (2). It is the only row 0 → 1 → 3 there with that bound. So for a single triple the bound of F does not give (2).
   This is **not** a witness of F on four marks, because the rows for the other triples are missing. I searched for a witness of F on the levels 0, 1, 3, 6 that contains such a row and found none. That search was short and random, and it ended without a decision in many cases, so it says nothing either way.
   Repair: replace item 3 by this answer, and ask instead whether (2) can fail for every choice of rows in a witness of F on four marks. This removes one of the routes to F⁺ named in §6.

3. Place: "In short", third sentence ("for each four marks separately one new row can be added that runs through all four"), and the line on C at the end of §2.
   Problem: the new row is added to the cut table $A_d$ and not to the table itself, and the equivalence with C costs one mark. §2 says both correctly ("up to one mark" for the three lines).
   Repair: write "can be added to the table cut at $d$", and "up to one mark".

4. Place: §7, first item, and the comment "both directions" in the script.
   Problem: the script skips a case in silence when no continued row exists, so a failure of 2 ⇒ 1 would not be seen. No case is in fact skipped.
   Repair: turn the skip into an assertion, or print the number of skips (0).

Findings 3 and 4 are small. None of the four touches a proof.

## What the result depends on

- [F without C in place](../../results/f/full-domain-triples/F-without-C-in-place.md), Lemma 1: checked by a second reader, two reports by the same model as its writer.
- [F via partial functions](../../results/f/partial-functions/README.md), §§1.1 and 1.2: part of the equivalence checked by a second reader, two reports by Claude. I read these sections again.
- [Variants note](../../results/f/full-domain-triples/drafts/huge-P-variants.md): Q ⇒ C ⇒ F, the 28 labels, and Q from one 2-huge cardinal are checked by a second reader, two reports each by Claude. The basic facts of its §3 were read again here for order 4.
