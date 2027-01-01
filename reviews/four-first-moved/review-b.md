# Report: No finite set of first moved numbers has strength

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/unf/one-infinite-family/four-first-moved.md`, as an uncommitted file on top of commit 194511bebf6a. The text read has the SHA-256 value beginning d3bbfedf9d64. Not peer reviewed.

writer: Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), reader b, a fresh job that took no part in the work and had not seen the other report
other vendor: no. The reader is the same model as the writer, so this is not an independent reading in the sense of the reviews page
claim: Theorem 1 (RCA₀ proves, as one sentence about all K ≥ 1, that one primitive recursive family with the row law answers all requests (a,b) with a < K and all (b,b)), its corollary on finite tables, and Theorem 2 (an infinite primitive recursive set A of upper density 1 for which RCA₀ proves ID_A)
verdict: holds as written

The verdict is for these three claims and their proofs. One sentence of section 10, outside the proofs, draws a false conclusion and should be corrected (finding 1). Findings 2 to 4 are about wording. No step of the proofs has to be replaced.

## Checked

I read the whole note, and checked each step by hand.

**Definitions (section 3).**

- A frame Φ·n is a frame for n, because the code (n; γ_a, …) has one entry for each constant from a to K_n − 1.
- Composition is defined in all cases. Two rules apply to the same pair only when one factor is o, and then they agree, since ι_k(o) is read as o.
- Identities are neutral on both sides. The square (1) also holds when γ_a = 0, and when γ_a and γ'_a are both 0. Then both sides are o.

**Rank (section 4).** I recomputed the four parts of Lemma 1. In part 3 the induction needs X_j ≥ 1, which holds because w_n ≥ 1. The chain of inequalities at place a is right, also for a = K_n − 1.

**The recursion (section 5).**

- A nonempty code of the kind added at step n has k > n. This is what makes T_n⟨Φ⟩ an initial segment of every possible gap.
- (Init), (Ext), (Fun) and (Len) follow in the order in which they are given. In (Fun), case f = o, the fact (Ext) is used for the target (Φ'',γ'') itself, at the same rank. That is no circle, because (Ext) is proved before (Fun).
- In the case f = ι_k(g), f' = k(g'), the values of the first map lie in T_{n+1}⟨Φ',δ'_a⟩. So (Ext) for μ_k(φ',g') applies to them.
- Step M: equation (3), equation (4) and β_n(Ψ) > e_a(Ψ) are right. The condition b > e_a(0) is used exactly there.

**Rows and the row law (sections 6 and 7).**

- Lemma 3 covers every point other than the last one in each of the three kinds of step. In step M it is needed that y' lies below the cut β_n(Φ'·n), and it does.
- In Lemma 4, row x lies in T_k⟨Θ⟩ and row x' lies below the cut. So both are rows of the table in question. In the case z < d_x the product xz lies below x, where G agrees with μ_j(ξ·j). The square then gives the law. The cases z = d_x and z > d_x need that x and x' are active, which holds because β_j(Ξ) < ℓ_j(Ξ).

**End of the proofs (section 8).**

- Theorem 1: before b is treated there are at least b + 1 rows, so b < t_n. Small cases: K = 1 works because two constants are put in. For a = b the request is one of the (b,b). The corollary with K = n + 1 covers all a ≤ b ≤ n.
- Theorem 2: the density count is right, each e_a is fixed once it is added, and membership in A is decided by a bounded search.
- Base theory: for a list of steps the facts are Π⁰₁, by induction on the rank. There are only finitely many codes of a given rank, because |(k;δ)| > w_k and |(k;δ)| bounds each entry. I see no use of more than Σ⁰₁ induction.
- The bound by a tower of K_n twos with w_n = 3·2^n − 2 on top is right.

**Section 9.** The step from the quoted lower bound to "ZFC does not prove ID" is right under the two stated assumptions. The table row for all numbers from m on agrees with Theorem 2 of the source note, whose proof I read.

**Small cases by hand.** In the example, T_2⟨0·2⟩ has four inactive rows, the old point 1 goes to 3, and S_3 = {2}. This is the least answer named in section 7 of the source note.

**Computer.**

- I read the note's script and reran a copy. It took 16 seconds and passed. Every count printed in section 10 agrees with the output: 530 lists, 3,624 steps, 2,144 steps M, 342 with a ≥ 3, 1,334 nonempty frames, 327 stopped lists, longest table 231.
- I wrote a second program from the text of sections 3 and 5. It tested 38 short lists of steps taken from a systematic enumeration (all lists of length up to 4 over a small alphabet, a sample of length 5) and 257 random longer lists, with up to four constants at the start. For each step it took at most 14 frames, chosen at random when there were more, and at most 12 morphisms for each pair of frames. That gave 10,260 tables T_n⟨Φ⟩. It tested the row law for all arguments, (Init), what Lemma 2 says, and that the maps are increasing. It tested (Ext) on 29,692 maps, the square for each of these maps that is followed by a step M, and (Fun) on 32,248 pairs of maps. In 4,542 of these pairs a component of the form ι occurs at the top. There was no failure.
- I checked the inequality of Lemma 1, part 3, at place a in exact integers in 80 small cases.
- I ran the schedule of Theorem 1 for K = 1, 2, 3, 4 and the beginning of stage 1 of Theorem 2, as far as the program goes. All conditions and answers were right.

These are checks of examples.

## Not checked

- The quoted lower bound for Deletion, the theory T, and the upper bound from a Vopěnka cardinal. The three claims do not use them.
- The proofs in the note on three first moved numbers, apart from its section 7. The three claims do not use them.
- (Len) was checked by hand only, since the ranks are too large to print.
- No literature was searched for an earlier proof.

## Findings

1. Place: section 10, the last two sentences of its second paragraph ("the next request (1,3) already goes beyond the limits of the program. So the tables seem to be much longer than necessary …").
   Problem: the conclusion is false in the case given. The run stops because more than 3,000 calls are nested, not because a table gets long. With the nesting limit raised to 12,000, and nothing else changed but a length limit of 3,000, the program answers (1,3). With four constants and the order (0,1), (0,2), (1,2), (0,3), (1,3) the lengths are 6, 9, 11, 15, 18. With three constants, and the requests (b,b) included as in the note on three first moved numbers, (1,3) is answered by row 19. That is the same row as in the earlier construction. With two constants it is answered by row 18. The row law held in all these tables.
   Repair: say that the stop is caused by the depth of the calls and give the lengths above. Withdraw the remark that the tables are much longer than necessary. What becomes large is the nesting of calls and the auxiliary tables T_n⟨Φ⟩. Nothing in the proofs depends on this.

2. Place: section 5, "All tables and maps used on the right have smaller rank", and section 8, "The recursion of section 5 lowers the rank at each call, so the rank bounds the depth of the calls".
   Problem: a small inaccuracy. The value of μ_{n+1}(φ) at the last point is the last point of T_{n+1}⟨Φ'⟩, and this table has the same rank as the target. So a map calls a table of equal rank.
   Repair: say that at each rank the tables come first and then the maps. The depth is then bounded by twice the rank plus a constant.

3. Place: section 5, "Conditions on the steps", with section 8, "Base theory and size".
   Problem: the four facts are proved for a list whose steps satisfy the conditions. For the infinite lists of Theorems 1 and 2 the conditions themselves need t_n > b, which comes from the facts for the steps before. The note says that the list can be chosen step by step, but not how the two inductions fit together in RCA₀.
   Repair: one sentence. Prove the facts first for every finite list that satisfies the conditions, by induction on the rank. T_n⟨0⟩ calls only codes made from steps before n, so it is the same for the finite list and for any longer one. Then the conditions for the infinite list follow by induction on n, and they are decidable.

4. Place: section 8, "Base theory and size".
   Problem: the induction is over all frames and morphisms of rank at most r. It is not said that these are finite in number and bounded by a primitive recursive function of r.
   Repair: add that |(k;δ)| is larger than w_k and larger than the size of each entry. So k and the depth of a code are bounded by its size. For a fixed pair of codes there are finitely many morphisms.

## What the result depends on

Only the definitions in section 1 of [the source note](../../results/unf/one-infinite-family/README.md). The comparison in section 9 uses Theorem 2 of that note (checked by a second reader, the same model as the writer) and the [lower bound for Deletion](../../results/supercompact/increasing-lists-lower-bound/README.md) (checked by a second reader, assuming earlier drafts).
