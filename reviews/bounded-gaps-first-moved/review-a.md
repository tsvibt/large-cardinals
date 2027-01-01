# Report: First moved numbers with bounded gaps: the multiples of 2, 3 and 4 (reader a)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [results/unf/one-infinite-family/bounded-gaps-first-moved.md](../../results/unf/one-infinite-family/bounded-gaps-first-moved.md), a file not yet committed when read (SHA-256 beginning 286d23c90c08, in a folder at commit b03643d36859). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that wrote no part of the note and had not seen another report on it
other vendor: no. Writer and reader are the same model, so they can share blind spots
claim: Over RCA₀: (Prop. 1) if B ⊆ A − m then ID_A implies ID_B. (Prop. 2) For proper n-periodic sets the question of equal strength comes down to E_n: ID_{nℕ} implies ID_{ℕ∖nℕ}. E_2 holds, and E_12 would make the multiples of 2, 3 and 4 equivalent. (Lemma 1) A closed set that contains its answers can be collapsed to ℕ. (Theorem 1) ID_A is equivalent to a family in which kℕ is closed and contains answers to the requests (ka,kb) and (kb,kb). (Corollary of Lemma 1) If A is periodic and ID_A fails, every family has a fault of one of two kinds beyond every bound. Whether the multiples of 2, 3 and 4 are equivalent stays open.
verdict: holds as written

## Verdict for each part

| part | verdict |
|---|---|
| Proposition 1 and the paragraph on progressions | holds as written |
| Proposition 2, parts 1 to 5 | holds as written |
| Remark on other sets | holds as written |
| Lemma 1 | holds as written |
| Theorem 1, both directions, and the table after it | holds as written |
| Corollary of Lemma 1 and its three cases | holds as written |
| Section 5 (discussion) | its definite statements are right; one sentence names its families loosely, finding 1 |

The findings below are about wording. None touches a statement or a proof.

## Checked

**The logical skeleton.** Nothing is circular. Propositions 1 and 2 use only Lemma 3 of the source note. Theorem 1 uses Lemma 1 of the note in one direction, and Lemma 1 (copying) of the source note in the other. The corollary uses Lemma 3 of the source note and Lemma 1 of the note. I read the statements and proofs of both lemmas in the source note. They say what the note quotes, with the same hypotheses: x < d_y for copying, and m ≤ a ≤ b, b > m for deletion.

**Proposition 1.** For a in B the number a + m is in A. The request (a+m, b+m) has a+m ≤ b+m and b+m ≥ 1, so it was answered, and b+m > m holds because b ≥ 1. The requests (b,b) need (b+m, b+m), which every family for ID_A answers.

**Progressions.** If eℕ ⊆ dℕ − m, then 0 and e give m and m + e in dℕ. Shifts compose to shifts, so chains of applications of Proposition 1 give nothing more.

**Proposition 2.** (1) needs a member of A for one inclusion and a residue outside A for the other. Both exist because A is proper. The missing residue r < n comes from a missing number by induction along the period. That induction is for a formula computable in A, so RCA₀ has it, also when n is nonstandard. (2) to (4) are right. Both nℕ and its complement are proper exactly when n ≥ 2, and a proper set cannot have period 1. In (4) the common period nn' is enough. (5) ℕ∖2ℕ = 2ℕ − 1, and 2ℕ, 3ℕ, 4ℕ are proper with period 12. All parts are implications between single sentences, each with one family as input and one as output. So no form of choice is hidden in "for all n" or "for all A, B".

**Lemma 1.** I checked each place where closure is used:

- yx ∈ B is needed for the new values, and d_y ∈ B for the count π(d_y) of the new set.
- c_y = yy ∈ B is needed for the new first missing number. The equation holds for active and for inactive rows.
- The entry of the new row at π(x) is π(yx) in all three ranges of x, so the law carries over for arguments below π(d_y).
- In the answer, a ∈ D ⊆ B gives exactly π(a) fixed arguments. For x ∈ B with a ≤ x < b the value yx is a member of S_y that is not among its first a members, so yx > b.

The least member of B is rightly left out, since ID asks only for b ≥ 1. B need not contain 0. The map π and the set π[D] are computable from B and D, so RCA₀ has them.

**Theorem 1, (1)⇒(2).** I redid the parameters and all cases of the row law. They are complete:

- The first argument p = (x,i) is inactive (i ≥ 1, or row x inactive). Then gp is inactive too, by copying for x < d_y in the second case.
- p is active. Then i = 0, and q is below, at or above (d_x,0). The step g(d_x,0) = (d_{yx},0) needs d_x < d_y, which follows from d_x < x < d_y. The step g(xv,j) = (y(xv),j) needs xv < d_y, which follows from xv < x.
- If g is inactive, the law holds because pq ≤ p < g.

Closure of kℕ holds for inactive rows and in all three ranges of the argument. The answers are right at the edges a = 0, a = b, and row x inactive with a = b = x. The new family is computable from the old one.

**Theorem 1, (2)⇒(1).** Condition 2 of Lemma 1 for B = kℕ and D = kA is the supply in (2), since the members of kℕ other than 0 are the kb with b ≥ 1. The value k = 1 is trivial, as it should be.

**The table.** For d = 1, 2, 3, 4 and k = 12/d the requests (ka,kb) with a ∈ dℕ are the (12a', kb) in the table.

**Corollary.** "Neither fault for m" passes to every larger number, so m may be taken to be a multiple of kp. Fault 1 is exactly what can spoil closure after deletion. The arguments of a kept row that lie in kℕ are z + m with m ≤ z + m < d_y. Fault 2 is exactly what can spoil the supply. Here a + m/k ∈ A uses that m/k is a multiple of the period. The bound ka + m ≥ m holds, so fault 2 covers each request used. Periodicity of A is needed only there.

**The three cases after the corollary.** The requests are right. The phrase "one of two faults beyond every bound" is justified: if fault 1 were absent from some m on and fault 2 from some m' on, both would be absent at the larger number. In a family for ID_{4ℕ} the requests (4a,2b) and (2b,2b) do have answers, so a fault of the second kind means odd answers only.

**Attempts to break it.** I tried m = 0, a = b, a = 0, an answer with y = b, B with least member above 0, k = 1, period 1, A empty or all of ℕ, and nonstandard n, k and m. No counterexample.

**Remarks.** The shift of ℕ∖3ℕ to the residues 0 and 1 works in both directions, by shifts by 1 and by 2. The criterion for ⌊j√2⌋ is right: x ≥ 1 has this form exactly when some integer lies in the interval from x/√2 to (x+1)/√2. The example in section 5 breaks the law at x = z = (1,0): the left side is (2,0), which is number 4, and the right side is 4·4 = c_4 = 2.

**Computation.** I read check_bounded_gaps.py and ran it. It took about two seconds, printed "all checks passed", and gave every number quoted in section 6. I also wrote a separate script from the definitions, not kept in the repository. It took 43 seconds and found no failure. It tests answers to requests, which the script of the note does not:

- All 33,194 tables through 6. Copying holds at 360,355 places. Deletion of the first m numbers keeps the law and moves the answers as stated, for m from 1 to 5.
- Lemma 1 for every closed set B with at least two members in each of these tables, not only for multiples of k. These are 955,430 pairs, and 729,787 of them have an active collapsed row. The law, both parameters and the answers are as stated.
- The block rows of Theorem 1 for 1,500 random tables through 6 and k from 1 to 4: law, closure, products and answers.
- The first half of the corollary: kℕ is closed after deletion exactly when fault 1 is absent, in 165,970 cases, 79,419 of them with a fault.
- The criterion for progressions up to 12, and the criterion for ⌊j√2⌋ up to 20,000.

These are checks of finite examples and not a proof.

## Not checked

- Whether any of this is in the literature. I did not search, and the note says that it did not either.
- The results of the even note. The note uses none of them in a proof. I compared only Proposition 2 and its corollary there with the sentences that refer to them.
- Whether the open questions of the note can be settled.

## Findings

All three are about wording, and each repair is optional.

1. Place: section 5, "Using the blocks for more requests", second sentence.
   Problem: "The families in Theorem 1 … do not answer (ka,kb+i)". This is true of the families built in the proof of (1)⇒(2). A family that satisfies statement 2 of the theorem may have other active rows and may answer such requests. The restriction a < b is also not needed: the requests (ka,ka+i) with 0 < i < k are missing for the same reason.
   Repair: write "The families built in the proof of (1)⇒(2)", and "a ≤ b".
2. Place: "In short", first and second points.
   Problem: the first point says "For periodic sets". The empty set and ℕ are periodic in the sense of the note and are not covered. The second point leaves out the requests (kb,kb), which statement 2 of Theorem 1 also asks for.
   Repair: say "proper periodic sets (neither empty nor all of ℕ)", and add "and the requests (kb,kb)".
3. Place: the line after the proof of Lemma 1, "With D = B this is Proposition 2 of the even note".
   Problem: the two hypotheses differ slightly. The even note also asks for an answer with both numbers equal to the least member of B. Lemma 1 does not, so it is a little stronger.
   Repair: "With D = B this contains Proposition 2 of the even note."

The `Status:` line of the note is not changed by this reader. That is left to the summary of the reports.

## What the result depends on

- [The source note](../../results/unf/one-infinite-family/README.md), Lemmas 1 and 3: checked by a second reader, the same model as the writer. I read both proofs again and found no gap.
- [The even note](../../results/unf/one-infinite-family/even-first-moved.md), Proposition 2 and its corollary: draft. They are named for comparison only, and no proof here uses them.
