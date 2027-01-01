# Report: Common-Source Copies from a regressive ω-Erdős property

Written by Claude (claude-opus-5-6) on 2026-12-31 from `source-exact.md`, `source-cover.md` and `common-source.md` in `results/supercompact/exact-and-cover/` at commit 955a9dd2d97b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the source), all three files
reader: Claude (claude-opus-5-6), one of two readers who did not communicate
other vendor: yes
claim: an inaccessible cardinal with the regressive ω-Erdős property suffices for both the Exact and the Cover version of Common-Source Copies; this hypothesis lies below one measurable cardinal in consistency strength; over PA, each version implies the matching original return-map principle
verdict: holds as written

Counts: no errors, no gaps, 5 minor points. None of the minor points needs a repair before the proof can be used.

Short names: **E** is `source-exact.md`, **C** is `source-cover.md`, **S** is `common-source.md`, **RM** is `Return-maps.md`.

## The claim as I understood it

*The principle.* Fix numbers r, t, n and a finite test. A board is a finite chain of points with letters on it. A letter is a plain point, or a partial increasing map that never raises a point. Words of length r are scored in order of height: the score is the least nomination by a list of t lower words that passes the test, and the height if there is none. We want points C < H < Q with n, 2n and n members. For each n-element U ⊆ H there is a map that sends C onto U, fixes everything below min C, and carries old letters and their scores to new ones. One more such map sends h_n, …, h_{2n−1} onto Q. For each map, a "return" letter must sit at every target mark. In Exact the return is the inverse of the copy on points. In Cover it is an increasing map with small values, defined at least on the range of the copy. All words in the marks and returns must be on the board, so the returns take part in the scoring.

*The hypothesis.* Λ is inaccessible. For each club D ⊆ Λ and each coloring of the nonempty finite subsets of D by ordinals below the least point, some increasing ω-sequence in D has colors that depend only on the size.

*The three parts.* ZFC proves that such a Λ gives both versions for all r, t, n and all tests. ZFC with a measurable cardinal proves the consistency of ZFC with such a Λ. PA proves that CS-Exact implies Exact of RM §1, and that CS-Cover implies Cover of RM §1.

## Checked

I read E and C in full. In S I read the finite statement and the reduction line by line. I read RM §1 for the target of the reduction.

**The model with shifts (C §1, used by both proofs).**

1. The coloring is regressive. Points of the club are limits and are closed under the coding, so the successor of a code of parameters below min s is below min s. The count of formulas is countable, so each gets its own arity.
2. Three successive blocks with one common distinguishing parameter tuple would give three truth values that differ pairwise. That is impossible. Padding by later points reaches all three pairs. Comparing with a common later block then handles arbitrary tuples with parameters below both minima.
3. The hull of the ω-sequence collapses to a countable transitive model W of ZFC. Reindexing gives elementary maps W → W. An ordinal below the first moved point is named by an equation whose other parameters, the ordinal included, lie below both suffix minima. So it is fixed. I checked this for both kinds of shift, including that the tail from h_{2n} moves beyond Q in the outgoing one.

**Cover (C §§2 to 4).**

4. The ground board through b has size 2^{|b|} < k in W. The tree of finite maps has a branch outside, so it has one in the collapse extension, because a rank function would be absolute.
5. The set Z of possible images has size at most τ. It misses [a, k) and contains the fixed part and the marks. Its order type is below τ⁺ ≤ k, so the values (b+1)+ξ stay strictly between b and k. R lies in W, is increasing, lowers points and is legal at every target mark.
6. The second proof without forcing is also correct. Finite restrictions of the outside shift survive every deletion stage. Reachable positions are indexed by finite sequences, so Z is again small. A play against an outside enumeration gives the copy.
7. Extraction. The word family is finite and closed. Images of words through the source top are either fixed or lie above it, so one round for the incoming maps and one for the outgoing map suffice. I followed definedness at each kind of point: tested inputs, points added by the closure, images, and values of returns. The extra deletion at fresh outgoing copies never touches a tested input, since step 1 keeps both z and m(z). Every cover pair at a retained point survives.

**Exact (E §§2 to 5).**

8. *The board.* A graph at height p comes from finitely many collapse coordinates with index at most p. Prefixes therefore do not depend on the later part of the generic. Permuting copies inside one level preserves the family of finite-coordinate extensions, hence the board and all scores. Codes through b number 2^{|b|}. D_b has hereditary size at most 2^{|b|}, lies in H_{θ_b}, and is carried to D_d by the outside shift.
9. *The virtual map.* τ_b is at most 2^(2^{|b|}), which is below k. One reserved coordinate gives an elementary map between the two ground structures. Its inverse, cut at any q ≥ k, is a legal letter at q because the coordinate index is below q.
10. *Transfer.* The finite set of facts is decided by one condition s in the generic. The image j(s) is a ground object and forces the image facts for P_d. Its part below a is s itself. The rest sits at levels at least k, and a finite permutation moves it into the actual generic. I checked the direction: read the codes j(name) with the permuted generic, which has the same board. One permutation serves all letters of the arrow at once. The proof never claims that j lifts.
11. *Small codes.* A letter below a has a code with fewer than a triples, all of them fixed, so its graph is fixed. An incoming inverse has a code with at most τ_c < h_1 ≤ h_n triples, each with a fixed condition. So its outgoing image is exactly {(Jy, z)}, for all old points at once. This is the decisive step for the inverse letters, and it is correct.
12. *Finite cut.* The demands are finite, because the label graph is a forest of depth two and the point maps are injective. For an ordinary label, m(z) is kept exactly when m′(x(z)) is kept, for every old z and not only for tested ones. This is why points may be added later without harm. The inverse labels and their images form whole components. All tests look only at heights and scores, which lie in L, so no false list appears. Attaining lists are kept or copied. The finite returns are exactly the inverses of the finite copies.
13. *Coverage of letters.* An old map letter that occurs only in a tall word still gets an image: the constant word on that letter is in the family by reselection and is low.
14. *Exact gives Cover.* The inverse of the copy meets every requirement on R.

**Below a measurable (C, opening).**

15. Regressive colorings of each arity are constant on a set in the normal measure. Intersecting countably many sets gives the sequence. In the normal ultrapower M, closure under κ-sequences puts each witnessing ω-sequence into M, so M sees the property at κ. Hence some smaller inaccessible λ has it, and V_κ is a model of ZFC with such a λ. The comparison is strict if ZFC with a measurable is consistent, by Gödel's second theorem.

**Reduction over PA (S).**

16. With n ≥ max(k+1, r) there are enough marks on both sides of h_n, and b = h_{2n−1} is the last one. The outgoing copy and its returns match RM §1 in both versions. All words that RM needs are among the words CS supplies.
17. Regularity. Two words of one type are joined by single slides to a neighboring free point of H. At each slide the padded n-sets place the two words in the same coordinates, so both are copies of one word over C. A score below min C is the same for both. Any other score is at least min(a, min u). The two cases exclude each other, so the whole path stays in one case. Everything is finite, so PA suffices.

**My own computation.** A short script ran through all slides for n from 2 to 5 and r ≤ min(n, 4), 28,932 in all. It confirmed that each type is connected by slides, that n−s common fillers exist, and that the padded positions agree (for the first and the last choice of fillers). It also confirmed heights and graph laws in the small example with n = r = t = 1 in S.

## Not checked

- The older upper bound in S ("Paper upper bound", from highly supercompact cardinals). I read it, but it is not part of this claim and I give no verdict on it. I did not look up the Lubarsky and Perlmutter paper it cites.
- The lower bound Con(T), which goes through `Strength.md` and Friedman's paper. It is not part of this claim.
- Whether the hypothesis agrees with any published definition of an ω-Erdős cardinal. The proof states its own form and uses only that. I did not open the Gitman and Welch paper.
- I used these standard facts from memory: the forcing and truth theorems over countable transitive models, absoluteness of well-foundedness, the partition property of normal measures, and closure of a normal ultrapower under κ-sequences. I looked up nothing on the web.

## Findings

All are minor.

1. Place: E §5, the paragraph "There is one final deletion for a moved outgoing image of an incoming inverse".
   Problem: the deletion removes nothing. The source value z is at most max C, so the outgoing map fixes it. If z is not retained, the pair (Jy, z) has already been dropped for a missing endpoint. The step is harmless.
   Repair: say that the rule is automatic here, or drop it.
2. Place: E §3, "Each incoming inverse has at most |c+1| pairs when counted in its single-coordinate extension".
   Problem: this is true but is not the reason for the bound on the code. The bound comes from τ_c conditions times |c+1| source points, with at most one image decided by each condition. The text gives this two sentences later.
   Repair: drop the first count.
3. Place: E §4, the paragraph on permutations.
   Problem: the text does not say which generic reads the transformed codes. The argument needs one sentence: the permuted generic contains j(s) and has the same board, and reading j(name) there equals reading the permuted name in the actual generic.
   Repair: add that sentence.
4. Place: S, "Reduction over PA", last paragraph.
   Problem: RM §1 has a last sentence on regularity, about values below the first mark. The proof does not mention it. It follows at once, since the constant value is below min C.
   Repair: add half a sentence.
5. Place: S, opening paragraph and "Decision".
   Problem: these still say that the upper proof needs more than one supercompact cardinal, and ask whether one suffices. E and C have replaced this. A reader who sees only S is misled about the best bound.
   Repair: a dated note at the top of S that points to E and C.

## Confidence

About 96 percent that the theorem and the proof are right as they stand. What would change it: an error in step 10 or step 12, above all a place where a fact about infinitely many points is used although only finitely many were decided. I looked for such a place and found that only the small codes of step 11 are used in that way, where it is justified.

## What the result depends on

- RM §1, for definitions only.
- No other result in this repository. The Exact proof uses §1 of the Cover proof, which is covered by this report.
