# Report: Does F imply the continuation rule C? A local form of C, a necessary condition, and a failed construction (reader a)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [f-implies-c.md](../../results/f/full-domain-triples/f-implies-c.md). The note was not yet committed when it was read. The branch stood at commit 73288f3e9215, and the SHA-256 of the note began with 4f4300bfdd2f. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate run that took no part in the note and did not see the report of reader b
other vendor: no. Writer and reader are the same model, so they can share blind spots.
claim: Over PA: (Theorem 1) a row a→b→c has a continuation to d exactly when the cut table at d has a one-row extension a→b→c→d; (Lemma 2, Proposition 3) C′(k+1) implies C(k); (Propositions 4 and 5) C(k) implies F⁺(k) on the same marks, with a tame or wild case after Ramsey thinning; (Theorem 6) the length rule fails for the pair Y, X. The note claims no answer to "does F imply C".
verdict: holds with repairs named

All the numbered statements and their proofs hold as written. The main repair is outside them. Question 3 of §6 is presented as open, but a published example answers it: the answer is no. See finding 1.

## What was read

The whole note and the whole of `f-implies-c-check.py`. Also §§1 to 4 of the variants note, §1 and §2 of the note "F without C in place", and §§1.1 and 1.2 of the partial-functions note. Of the outside literature I opened one paper, J. Van Name, *Generalizations of Laver tables*, arXiv:1812.02761, and read its §6.3.

## Checked

**§1.** Each listed fact follows from distributivity and the two laws for e. The length of a label is an ordinary level, because L_x³ kills the highest ordinary level. Both cancelling rules (y∗v = e, and T(v) = e) are right.

**Theorem 1, from 1 to 2.** Passing to the cut table keeps (1): p∗z = z on A_d, and L_p carries the equation over. In the cut table every y ≠ e kills d, and T(d) = ∞ by strict increase. I derived all eight rows of the table of products again. The cases with e as a factor or as an inner product are also right. In each row the last factor on the right is in B, as the note says. Order: for y in B third and fourth powers kill the same labels, because y fixes the levels below its own. For t, the level action of T is the identity below a and a→b→c→d→∞ from a on.

**Theorem 1, from 2 to 1.** The value t·w never equals t, because t moves the level a and fixes what is below. So T maps B to B. The label x = L_v³(t) differs from t, because it kills c and t does not. So x is in B. No step assumes that x has order 3 before x is known to be in B. The step back from A_d to A uses only that x kills the level of p, and this is true.

**Lemma 2.** The first case does not use the induction. The second case uses the induction hypothesis only for the higher level i′ and the label y∗y, whose level is i′. So the downward induction is not circular. Uniqueness of roots is used three times, each time for a label that is a root on the named level.

**Proposition 3.** The quotient with one root on each level exists (I read §1.2 of the partial-functions note for this). T passes to it, because T sends roots on one level to roots on one level. The quantifiers are right: x̂ is chosen from d₀ alone, before any later d. For a later retained d an original mark d′ > d exists, because only the last mark is dropped. The row y: d₀→d→d′ comes from the plain triple rule. If c is the last retained mark, nothing is asked beyond a row, and the triple rule gives it.

**Propositions 4 and 5.** Strictness of T(m) < d and of s(j) < d holds because d is ordinary. C gives one row x for all d, and F⁺ asks less. The bound for the next original mark gives the bounds for all later ones. The colouring is of four-element sets with two colours, so the finite Ramsey theorem applies, and PA proves it. "If F then C gives if F then F⁺" is a statement about the unbounded principles, and it is used only in that form.

**Theorem 6.** b−1 exists since a < b. I derived both lengths, the first level m = b, Y(b) = c and the two values of (x∗x)∗x again. The hypothesis of the length rule, δ(X) < ℓ(Y), holds, since a < x(b−1)+1. The case p = e is covered. A full-domain row satisfies the hypothesis, since x(b−1) < x(b) = c. The second rule of F on four marks supplies such a row.

**Base theory.** All objects, including T and the extended table, are finite. The inductions are on the chain of levels. The argument is uniform in k and in the size of the table, nonstandard values included. No existence of a witness of F or C is assumed, and no large cardinal. PA is enough.

**Computation.** I ran the script again: 7.5 seconds, and the same counts as in §7 (11 and 11; 12800, 24840 and 9850; 0 exceptions; True). With a separate program I confirmed four things for the 28-element table. Row 25 is the only row 0→1→2. The conclusion of Proposition 4 holds for it for every z. There is one root on each level, and Lemma 2 holds. Among all 32 endomorphisms that fix e, none continues row 25 to level 4. I also tested Theorem 6 on the table of finding 1, which is not one of the kind the script samples. It holds there.

## Not checked

- The paragraph "The other direction" in §4. It reports a failed attempt without the construction, so there is nothing to check.
- The implication Q ⇒ C and the examples with C in the variants note. They were taken on trust.
- In finding 1, Laver's theorem that the classical tables are quotients of an algebra of embeddings was taken on trust. It serves only the remark about the sample of subalgebras.

## Findings

1. Place: §6, question 3, and §7, third item; also the last two sentences of question 3.
   Problem: The question "is (x∗x)(i) ≤ x(i) for all levels i in every table?" is not open. The answer is **no**. Van Name, arXiv:1812.02761, §6.3, calls a finite multigenic Laver table in which the inequality fails a *nightmare Laver table* (Definition 6.39). Example 6.40 lists one with 64 elements over the alphabet {0,1}. I built it from the list, with x∗(ya) = (x∗y)∗(xa), x∗a = xa for letters a, and labels that are not proper prefixes acting as the identity. Identify those labels with e. The result has 32 labels. A direct search confirms all three laws and the third-power comparison. So it is a table in the sense of the note. It has ordinary levels 0 to 4. The label x = 0 acts on them as 1, 3, 4, ∞, ∞, and x∗x acts as 0, 3, ∞, ∞, ∞. At level 2 the value of x is 4 and the value of x∗x is ∞. The subalgebra generated by the labels 0 and 00001 has 24 labels and shows the same.
   More is true. This x is a row 0→1→3 that is alive on every level below c = 3, while x∗x is dead at level 2 < c. Level 2 lies strictly between x(b−1) = 1 and c = 3, which is exactly the gap named in §3. So (2) does not follow from the laws and a full domain when d is read as ∞. This example has no ordinary d above x(2) = 4. So it does not give a row of F with an ordinary bound d for which (2) fails, and it says nothing about F on four marks.
   The same paper proves (j∗j)(α) ≤ j(α) for elementary embeddings j of V_λ (Lemma 6.38). If such an embedding exists, then by Laver's theorem the inequality holds in all classical tables, hence in their subalgebras. The 12800 tables in the script could then show no exception. They are no evidence for the general case.
   Repair: State that question 3 has a negative answer, with this reference. Replace it by the question that remains: is there a table with a row x:a→b→c and an ordinary d such that x(j) < d for all j < c and (x∗x)(j) ≥ d for some j < c, and can this happen for every choice of rows in a witness of F? In §7 say why the sample could not show an exception.

2. Place: §4, "What this means for the construction".
   Problem: The paragraph asks for an endomorphism T with T(c) = q, where q lies above the level of p, and p∗T(z) = Y∗z. This is not an instance of (1). In (1) the cutting label v has the level d = T(c) itself. If q were the level of p, no level would lie strictly between β and q, and the paragraph's own computation would show that no such T exists. The text is correct for the case it names, but a reader will take it for (1).
   Repair: Add one sentence that the cut here is made below q, and that for q equal to the level of p the same computation excludes T.

3. Place: §3, "Where the square can go wrong".
   Problem: Levels below x(b−1) need not have the form x(i) either, so the text does not say why they are harmless.
   Repair: Add "by monotonicity (x∗x)(j) ≤ x(x(b−1)) < d for every j ≤ x(b−1)". Then the gap is exactly the levels strictly between x(b−1) and c.

4. Place: §2, definition of a one-row extension.
   Problem: Two demands are automatic in Theorem 1. The fourth-power comparison on B agrees with the order of B, by the argument given in the proof. The level of t is a, which is a level of B. This is no error.
   Repair: Optional. Say so, since it makes statement 2 cleaner.

5. Place: §7, first item, and the heading "Theorem 1, both directions" in the script.
   Problem: The script finds continued rows by search and then extends. It does not start from a given one-row extension and read off x = L_v³(t). So the direction from 2 to 1 is not tested.
   Repair: Correct the comment in the script, or add that test. The proof does not need it.

Findings 2 to 5 are small. None of the five findings touches a step of a proof.

## What the result depends on

- [F without C in place](../../results/f/full-domain-triples/F-without-C-in-place.md), Lemma 1: checked by a second reader (the same model as its writer).
- [F via partial functions](../../results/f/partial-functions/README.md), §§1.1 and 1.2: part of the theorem there that is checked by a second reader.
- [Variants note](../../results/f/full-domain-triples/drafts/huge-P-variants.md), §3, for tables of order 4: it is used by claims there that are checked by a second reader. I followed its argument again for fourth powers.
