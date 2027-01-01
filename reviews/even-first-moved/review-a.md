# Report: Even first moved numbers: what is free, what would give everything, and where the proof stops (reader a)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [results/unf/one-infinite-family/even-first-moved.md](../../results/unf/one-infinite-family/even-first-moved.md), a file not yet committed when read (SHA-256 beginning 9f575a26053e), in a folder at commit b7fa58444321. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that wrote no part of the note and had not seen another report on it
other vendor: no. Writer and reader are the same model, so they can share blind spots
claim: The strength of ID for even first moved numbers is open. Over RCA₀: (Theorem 1) one primitive recursive ψ such that ID_A holds, with a family computable from A, whenever [t, t+ψ(t)) misses A for infinitely many t. (Corollary) ℕ is the union of two disjoint primitive recursive free sets. (Proposition 1) ID_A implies ID_{A−m}. (Propositions 2 and 3) a suitable closed set, or closed system of intervals, gives ID. (Proposition 4) good rows with an odd first moved number occur with arbitrarily large domain.
verdict: holds with repairs named

## Verdict for each part

| part | verdict |
|---|---|
| Theorem 1 | holds as written |
| Corollary | holds as written |
| Proposition 1 | holds as written |
| Proposition 2 | holds as written |
| "Consequence" after Proposition 2, and the third point of "In short" | the conclusion drawn is stronger than what follows; finding 1 |
| Proposition 3 | holds as written |
| Proposition 4 | holds as written |
| Section 7 | a sketch, as the note says; not judged as a proof. The one computation in it is correct under conditions that it leaves unsaid; finding 5 |
| Status, table in section 8, section 10 | small corrections; findings 2 and 3 |

No theorem or proposition needs a change in its statement or proof. The repair that matters is finding 1.

## Checked

**Theorem 1.**

- *The function ψ.* Each step adds a row, so a list that reaches length t has at most t steps, and the parameters of its steps are below t. So the list of cases is finite and bounded by a primitive recursive function of t. The table after the next step depends only on the steps so far and that step. This is argued in section 5 of the earlier note. So ψ does not depend on A or on later steps. This is the point where a circle could have entered, and it does not.
- *Order of quantifiers.* ψ is fixed before A. The theory proves one sentence about all A.
- *Every wanted first moved number is a constant.* The numbers 0 and 1 are constants whether or not they are in A. A number that is added in a treatment at length t lies in [t, t+ψ(t)), which misses A. So every e in A below the present length was added by a step C.
- *Every request is treated.* At each treatment above length b the untreated request with code r is pending, so a smaller code is used up. This leaves at most r such treatments. Then the length grows by one at each step, so no length is jumped over, and the next good t is met.
- *Base theory.* The list is defined by recursion from A with decidable tests. The statement proved by induction along the list ("the first n steps meet the conditions, and each e in A below the length is a constant") is decidable in A. An unbounded set of treatments with codes below r would contain r+1 of them, which the finite pigeonhole principle forbids. RCA₀ proves this. No bounding principle beyond RCA₀ is used.

**Corollary.** ψ ≥ 1, so the t_i increase strictly and the two sets are primitive recursive. Each misses infinitely many of the intervals.

**Proposition 1.** The condition b > m of Lemma 3 holds because b' ≥ 1. The shifts of residue classes are correct, including the class of 0.

**Proposition 2.** I checked the new parameters for active and inactive rows, the three ranges of the argument, and the supply for a < b and a = b. The fact c_y = yy puts c_y in B also for inactive rows.

**Proposition 3.** I checked:

- that a pair of B is determined by any point of its interval, so Γ_P, Δ_P and the order are well defined;
- that P·Q lies strictly below P, and that the products keep the order;
- that row p moves the second entry of Γ_P when Γ_P < Δ_P, even if this entry is larger than c_p;
- that Γ and Δ are carried along by products. The value p(d_q) lies between pκ and pδ for the pair Δ_Q = (κ, δ), because δ < q < d_p;
- each case of the row law, with all arguments below the ends of the domains. For inactive new rows the law is trivial;
- the supply. The rows with Γ_P = Δ_P may have c_p < d_p in the family. The new row still has equal parameters.

**Proposition 4.** All uses of row w are at arguments below d_w, since u(c_u) < u < D'. The number a' is at most d_u < u < D', so (a', D') is a request with a' < D'. For odd v the choice a' = v+1 is at most d_u. A product yu with u good is good, as stated.

**Programs.**

- The program of the note ran in two seconds and gave the numbers of section 9: 2,647 tables, 223,612 systems, 114,825 and 4,663, one pair for Proposition 4.
- Proposition 4 had only that one test. I wrote another one. It builds random tables by the construction of the earlier note with two to four constants, and tests the last row as w. It found more than 11,000 pairs w, u, about 3,000 of them with odd first moved number (repetitions are not excluded). The formulas for c_h and d_h held, d_h was above d_w, and h was good, in all of them.
- Theorem 1 was not tested in the note, and ψ is too large to compute. I tested the same rule with the real growth in place of ψ: a request is treated only if the rows that it adds miss a random set A. In 541 runs, with 3,882 treated requests, all members of A below the length were constants, the answers were right and the row law held. No good row had its number in A. Lemma 3, which Proposition 1 uses, held for m = 1, 2, 3 in the same tables.

These are checks of examples and not proofs. The two added programs are not kept in the repository.

## Not checked

- The proofs of sections 3 to 7 of the earlier note were read, but not gone through line by line again. I used their results with the status they have there.
- The plan in section 7 was not turned into a proof, and no family was sought in which it fails.
- No literature was searched. The note cites none.

## Findings

1. Place: section 4, "Consequence"; also the third point of "In short", last sentence.
   Problem: The text says that if a family for the even numbers is built by a method weaker than ID, then no infinite set of even numbers is closed as in Proposition 2. This does not follow. If a theory T builds the family and does not prove ID, then T does not prove that such a closed set exists. The set can still exist, because ID can be true without being provable in T. The step goes from "not provable" to "false". The next sentence of the note, about odd numbers "again and again", rests on the same step.
   Repair: Say: "Let T extend RCA₀, and suppose that T proves that the family exists but does not prove ID. Then T does not prove that some infinite set of even numbers is closed as in Proposition 2. In a model of T in which ID fails, no such set exists in the model." In such a model "again and again" can be proved too. Suppose that only finitely many even rows have an odd product with an even number or an odd d, and only finitely many requests (a,b) with a, b even lack an even answer. Take an even m above these rows and above these b, and apply Lemma 3 with m. In the new family the set of even numbers is closed as in Proposition 2, so ID holds in the model. Change the third point of "In short" in the same way.

2. Place: the line "Depends on", the first row of the table in section 8, the last point of section 10.
   Problem: They call the earlier note a draft. Its header now says "checked by a second reader" (the same model as the writer) for its Theorems 1 and 2.
   Repair: Use the status of the header.

3. Place: section 8, the row "bounded gaps, for example the even numbers: open".
   Problem: The set of all numbers from m on has bounded gaps, and the next row settles it.
   Repair: Write "bounded gaps and infinite complement". The same words help in section 10, second point.

4. Place: section 2, "Every wanted request is treated"; the list of facts taken from the earlier note.
   Problem: The proof uses that a step C adds exactly one row with empty frames. This is not in the list of facts. It is true, and section 8 of the earlier note says it.
   Repair: Add it to the list. It would also help to say that the claim "each e in A below the length is a constant" is part of the induction on n at the end of the proof.

5. Place: section 7, the computation for x' = sx.
   Problem: It uses the row law for row y at s, x and for row ys at yx, z. This needs s and x below d_y, and x below d_s. The text does not say so. Also, x' = sx with c_s above xγ implies that x and x' agree below κ. So the computation never applies to the bad case as displayed. It shows that the bad case is absent if the connecting rows exist.
   Repair: Add the conditions and this remark. Nothing else depends on it.

6. Place: section 4, last sentence of "Consequence".
   Problem: The claim that the answers in the family of Theorem 1 never lie in A has no reason attached. It is true: a row added by a step C is inactive and answers no request with a < b, and all other rows are added in intervals that miss A.
   Repair: Add this sentence.

Remark, not a gap: in Proposition 1 one shift by m = (i − j) mod k leads from class i to class j directly. So RCA₀ proves the equivalence as one sentence about all k, i and j, without going around the circle.

## What the result depends on

- [No finite set of first moved numbers has strength](../../results/unf/one-infinite-family/four-first-moved.md): checked by a second reader, the same model as the writer. Used for Theorem 1 and the corollary.
- [One infinite family of increasing lists](../../results/unf/one-infinite-family/README.md), Lemmas 1 and 3: checked by a second reader, the same model as the writer. Used for the four propositions. I read both proofs again and found no gap.
