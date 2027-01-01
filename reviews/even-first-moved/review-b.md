# Report: Even first moved numbers

Written by Claude (claude-opus-5-6), an AI system under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [results/unf/one-infinite-family/even-first-moved.md](../../results/unf/one-infinite-family/even-first-moved.md). The note was not yet committed when it was read: the repository stood at commit b7fa58444321, and the SHA-256 of the note begins 9f575a26053e. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b, a separate job that took no part in the note and did not see the other report
other vendor: no. The reader is the same model as the writer, so this is not an independent reading
claim: Theorem 1 (one primitive recursive ψ such that RCA₀ proves ID_A for every A that is disjoint from [t, t+ψ(t)) for infinitely many t, with a family computable from A), its corollary (ℕ is the union of two disjoint primitive recursive free sets), and Propositions 1 to 4. The strength of ID_A for the even numbers is left open by the note, and by this report
verdict: holds with repairs named

Theorem 1, the corollary and Propositions 1 to 4 hold as written: I found no error in their statements or proofs. The repairs concern the text around them. The one that matters is finding 1: the paragraph "Consequence" after Proposition 2, and the sentence in "In short" that repeats it, say more than Proposition 2 gives.

## Checked

**Theorem 1.**

- *The function ψ.* A list with t_n = t has at most t steps, and its parameters are below t, because b < t_n and a < K_n ≤ t_n at every step. So the maximum is over a finite set that is computed from t. Some list of each length exists (only steps C). The table T_n depends only on the earlier steps, so "the number of rows that this step adds" is well defined.
- *The constants.* With empty frames a step C adds exactly one row, so the constant has the number t. A treatment at length t adds rows only in [t, t+ψ(t)), which misses A. So every e in A below the present length is a constant. The conditions of M(a,b) hold, because e < b < t.
- *Every request is treated.* The request with code r is pending at every length above b. So the treatments at such lengths have different codes below r. If they were unbounded, the first r+1 of them would give an injection of r+1 numbers into r numbers, which RCA₀ excludes. After the last one the length grows by one each time, so the next suitable t is reached exactly. The quantifiers are in the right order: A is given first, and ψ does not depend on A.
- *Base theory.* ψ is primitive recursive because the tables are primitive recursive in the list. The list for A is defined by primitive recursion from A. The statement that its first n steps meet the conditions is decidable from A.

**Corollary.** ψ ≥ 1 gives t_i ≥ i, so the intervals cover ℕ and membership is primitive recursive. Each of the two sets misses [t_i, t_i+ψ(t_i)) for every i of one parity.

**Proposition 1.** I read Lemma 3 of the source note and its proof, with the cases of inactive rows and of rows with c_y = d_y. The translates are right at the edge: evens minus 1 are all odd numbers, odds minus 1 are all even numbers with 0 included, and the class of 0 modulo k goes to the full class of k−1.

**Proposition 2.** I recomputed the two parameters and all entries of the new rows, for inactive rows as well. The case of the least member b of B is harmless: c_b = bb is in B by condition 1, so row b is inactive. The case π(b) = 0 is rightly left out.

**Proposition 3.** I checked every line. In particular: the order by position, and that P·Q < P follows from pq < p and disjointness; that Γ and Δ are unique; that the second entry of Γ_P lies in [c_p, d_p) if Γ_P < Δ_P, and so is moved; that all arguments in the three cases of the row law are below d_p; and that membership of P·Γ_Q and P·Δ_Q in B uses condition 3 at pairs below Δ_P. The step from a member with first entry p(c_q) to Γ for P·Q needs disjointness, which is assumed.

**Proposition 4.** All products are proper entries: v < a' ≤ d_u < u < D' = d_w. Here d_u < u because a good row is active. The estimate d_h ≥ w(a') > D' and the last line are right. The claim before it, that yu is good for a good u < d_y, is right too.

**Section 7** is called a sketch. I read it, and I checked the displayed equations in the paragraph "There is no conflict if". They hold when x < d_s, γ ≤ d_x, and x, s, d_s are in the domain of row y.

**The script of the note.** I read it and ran it. It took 2 seconds and gave every number in section 9 again: 2,647 tables, 223,612 systems, 114,825, 4,663, and the one pair for Proposition 4.

**Tests of my own.** They are not kept in the repository. The tables came from the construction of the earlier note, through its script check_finitely_many_first_moved.py.

- *Theorem 1.* ψ is too large to compute with. I ran the same greedy list with the true number of added rows in place of ψ, for A = {i : i mod 40 < 4} and for the multiples of 7, until 60 steps were made. The row law held in the whole table (lengths 78 and 77), each treatment answered its request, and every member of A below the length was an inactive row. There were 6 and 5 treatments with a < b.
- *Propositions 2 and 3.* In 2,955 random tables of length up to 149 I closed random sets of intervals under conditions 2 and 3. About 1.7 million closures had disjoint intervals. In each of them the collapsed table had the row law and the stated parameters. About 707,000 of them had a longer interval and an active row, and about 82,000 had a row that moves an active row.
- *Proposition 4.* The same tables have 2,099 pairs w, u as in the proof, and all satisfy the three conclusions. This adds to the single pair that the note tests. In about 858,000 cases the product yu with u good was good.

## Not checked

- The construction of the earlier note (its sections 3 to 8) was read for what Theorem 1 uses, and not proved again line by line. I take from it the three facts listed in section 2, and that the tables are primitive recursive.
- "What seems to work" in section 7 was not turned into a proof. I did not try to settle the open sub-question.
- No theorem from the literature is cited in the note, and I looked up none.

## Findings

1. Place: section 4, paragraph "Consequence", and the third item of "In short" ("So a construction that is weaker than ID has to send even numbers to odd places in an essential way").
   Problem: The paragraph says that if a family for the even numbers is "built by a method that is weaker than ID", then no infinite set of even numbers is closed as in Proposition 2. This does not follow. Proposition 2 says that ID holds if such a set exists. If ID is true, a family that a weak theory can build may still have such a closed set, and the weak theory merely does not prove it. What is provable and what is true are mixed here. The next sentence ("have to be odd again and again") rests on this, and has no argument for "again and again".
   Repair: Say it about provability. For example: "If a theory that contains RCA₀ proves that a certain family satisfies ID for the even numbers, but does not prove ID, then it does not prove that this family has an infinite closed set of even numbers. In a model of RCA₀ where ID fails, no such family has one." For "again and again" in such a model: suppose that for all even x from some even m on, all products xz with even z ≥ m and all d_x are even or below m, and the requests have even answers. Then Lemma 3 with m gives a family in which the even numbers form a closed set, and ID would follow. Change the sentence in "In short" in the same way. No theorem or proposition depends on this paragraph. The last sentence of the paragraph, about the family of Theorem 1, is correct: every member of A is an inactive row there.

2. Place: section 7, "What seems to work", "Let an interval of length at least 2 in the new part be given, and let a' be an even number inside it, above its first entry".
   Problem: The interval [4,5] has length 2 and no even number above its first entry. So length 2 is enough only if the first entry is odd.
   Repair: Write "length at least 3", or "length at least 2 with an odd first entry". For a set A whose members are at most g apart, ask for length at least g+1. The remark that the plan would apply to all sets with bounded gaps is not affected.

3. Place: Proposition 3, the hypothesis "for all Γ ≤ Δ in B there is P in B with row p active".
   Problem: This is not an error, but it asks for more than the proof uses. It asks for an active row also when Γ = Δ is the least member of B, a case that the proof leaves out. It also asks for one when Γ = Δ and the row of Γ is inactive, where Γ itself already gives the answer. Because of this, Proposition 2 is not literally a case of Proposition 3. ID itself does not promise the first kind of row: it has no request with b = 0.
   Repair: Optional. Ask for P only if Δ is not the least member, and for Γ = Δ allow P = Γ with an inactive row. The proof is unchanged.

4. Place: the line "Depends on", the table in section 8 (row "finite"), and the last item of section 10.
   Problem: They call the earlier note a draft. In the present tree its status line says "checked by a second reader" (the same model as the writer) for Theorem 1, its corollary and Theorem 2. The note claims too little here, not too much.
   Repair: Repeat the present status of the earlier note, with the remark about the reader.

5. Place: section 8, the row "bounded gaps, for example the even numbers: open".
   Problem: The sets in the next row, which contain all numbers from m on, have bounded gaps too, and for them the answer is known.
   Repair: Write "bounded gaps, but not all numbers from some m on".

6. Place: the script, docstrings of the file and of `collapse`.
   Problem: They speak of conditions (ii) and (iii). The note calls them 2 and 3. Section 9 says that the one pair is the only test of Proposition 4.
   Repair: Rename the conditions. If wanted, test Proposition 4 on tables from the earlier note's construction, which contain many suitable pairs.

## What the result depends on

- [No finite set of first moved numbers has strength](../../results/unf/one-infinite-family/four-first-moved.md), sections 3 to 8: checked by a second reader, the same model as the writer. Used for Theorem 1 and the corollary.
- [One infinite family of increasing lists](../../results/unf/one-infinite-family/README.md), Lemmas 1 and 3: checked by a second reader, the same model as the writer. Used for Propositions 1 to 4. I read both proofs again and found no gap.
