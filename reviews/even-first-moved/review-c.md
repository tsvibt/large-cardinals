# Report: Even first moved numbers (reader c, the repaired text)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [results/unf/one-infinite-family/even-first-moved.md](../../results/unf/one-infinite-family/even-first-moved.md) as committed in b1e6633 (SHA-256 beginning 569595cc7b7b). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6), for the first text and for the repairs after two reports, in separate jobs
reader: Anthropic Claude (claude-opus-5-6), a separate job that wrote no part of the note and no earlier report. It opened the earlier reports only after it had its own verdict
other vendor: no. The writer and all three readers are the same model, so they can share blind spots
claim: Over RCA₀: (Theorem 1) for one primitive recursive ψ, ID_A holds, with a family computable from A, whenever [t, t+ψ(t)) misses A for infinitely many t. (Corollary) ℕ is the union of two disjoint primitive recursive free sets. (Proposition 1) ID_A implies ID_{A−m}. (Propositions 2 and 3) An infinite closed set, or interval system, with its own supply gives ID. (Corollary of Proposition 2) If ID fails, then in every family one of two named faults of the even numbers occurs beyond every bound. (Proposition 4) Good rows with an odd first moved number occur with arbitrarily large domain. The strength for the even numbers stays open
verdict: holds as written

## Verdict for each part

The parts with a star are new or were changed after reports a and b.

| part | verdict |
|---|---|
| Section 2, list of facts taken from the earlier note * | right, compared with sections 5 to 8 of that note |
| Theorem 1, with the longer induction at the end * | holds as written |
| Corollary | holds as written |
| Proposition 1, with the single shift between residue classes * | holds as written |
| Proposition 2 | holds as written |
| "What this means for weak theories" * | follows from Proposition 2 |
| Corollary of Proposition 2 * | holds as written |
| The two paragraphs after it * | right |
| Proposition 3, with the weaker hypothesis and the second case of the supply * | holds as written |
| "With intervals of length one this contains Proposition 2" * | right |
| Proposition 4 | holds as written |
| Section 7, the displayed computation and the remark after it * | right, under the conditions stated there |
| Section 7, the plan | a sketch, as the note says; not judged as a proof |
| Section 9 * | reproduced |
| "In short", third item, last sentence * | said more than the corollary proves; finding 1, corrected |

## Checked

**Theorem 1.** ψ is fixed before A is given. Both the length and the parameters of a list that reaches length t are bounded by t, so the maximum is over a finite set that is computed from t. A step C with empty frames adds one row, because D(0,0) is T_n. A treatment adds rows only in an interval that misses A. So each member of A below the length is a constant, and this is decidable from A. An untreated request with code r allows at most r treatments above its second entry. After the last of them the length takes every value, so the next good t is met. I tried t = 0 and 1, A empty, A containing 0 and 1, and requests (b,b) with b in A. None breaks the proof.

**Proposition 1.** The condition b > m of Lemma 3 holds because b′ ≥ 1. For m < k with m ≡ i − j modulo k, the class of i shifted down by m is the whole class of j.

**Proposition 2.** I computed the two parameters and the three ranges of entries. The number c_y = yy is in B for inactive rows too. Condition 2 also asks for a row with c = d = the least member of B. The proof does not need this, and it does no harm.

**Corollary of Proposition 2.**

- *Order of quantifiers.* A fault for m+1 is also a fault for m. So the absence of faults passes from m to m+1, and m may be taken even.
- *Condition 1.* A new active row x comes from an old active row y = x+m with c_y ≥ m. This is what fault 1 speaks about. Its entries at even z < d_y − m come from even arguments z+m in [m, d_y). The entry at z = d_y − m is x. Later entries are c_y − m.
- *Condition 2.* For even a ≤ b with b ≥ 1 the old request is (a+m, b+m). It is even and its first entry is at least m. An even answer y satisfies y ≥ b+m ≥ m, so Lemma 3 applies. An answer to (a,b) has c = a and d = b, and it sends a above b if a < b. Row 0 serves the pair (0,0).
- *What is used.* The evenness of d_y is needed in the proof. See finding 1.
- *After the corollary.* If ID fails, the family serves all even requests, and fault 1 stops at some m, then fault 2 occurs for every later m. The first entries are then unbounded, so infinitely many even requests have odd answers only.

**Proposition 3.**

- An interval of the system is determined by any of its points. So Γ_P and Δ_P are unique, and the order has type ω if B is infinite. The position of P is found by looking at the finitely many pairs below it.
- P·Q lies below P because pq < p and the intervals are disjoint. The second entry of Γ_P is moved if Γ_P < Δ_P.
- In the row law all arguments are below d_p. The value p(d_q) lies in the interval of P·Δ_Q because the second entry of Δ_Q is below q, and q < d_p.
- Supply. If Γ = Δ is not the least member and its row is inactive, the new row is [0, π(Δ)) and answers (π(Δ), π(Δ)). If Γ = Δ and P is active, the new row is [0, π(Δ)) at place π(P). If Γ < Δ, the entry at π(Γ) is above π(Δ). These cases cover all requests with second entry at least 1.
- From Proposition 2: an inactive answer y to (a,b) has a = b = y, which is the second case of the hypothesis. An active one is the first case.

**Proposition 4.** All uses of row w are at arguments below D′. For odd v the number v+1 is even and at most d_u.

**Section 7.** I derived the displayed equation from the conditions in the text. The law is used for row y at (s,x) and (x,γ), and for row ys at (yx,z). All arguments are inside the domains. The remark that x and x′ then agree below κ is right, and they agree at γ as well. The repaired condition for stretching is right: an interval of three numbers, or of two with an odd first entry, has an even number above its first entry. For bounded gaps g, intervals with g+1 numbers suffice beyond the point from which the bound holds.

## Computations

- The program beside the note ran again in 5 seconds and gave every number of section 9. I did not read all of its code.
- I wrote a separate program from the text. It is not kept here. It used all 2,647 tables through 5 and 31,764 random tables through 8.
  - *Corollary of Proposition 2*, with m = 0 and m = 2: in 18,479 cases without fault 1 (9,002 of them with an active row) deletion and collapse gave the row law. All 14,454 even answers went to right answers.
  - *Proposition 3*: 39,827 interval systems, 37,850 of them with an active row. All collapsed tables had the row law and the stated parameters, and 90,330 supply cases were right.
  - *Section 7*: the displayed equation held in 155,697 cases, 980 of them with two different rows, and the remark after it held too.
  - These small tables contain no pair w, u for Proposition 4.

These are tests of examples and not proofs.

## The gaps named by reports a and b

| finding | closed by | closed? |
|---|---|---|
| a1, b1: "not provable" taken for "false" | section 4, the paragraph on weak theories and the corollary; "In short" | yes in section 4. "In short" still left out one case; finding 1 |
| a2, b4: status of the earlier note | "Depends on", sections 8 and 10 | yes |
| a3, b5: all numbers from m on have bounded gaps | "infinite complement" in sections 8 and 10 | yes |
| a4: a step C adds one row; the induction covers the constants | section 2 | yes |
| a5: conditions of the computation in section 7 | section 7 | yes |
| a6: answers in the family of Theorem 1 | end of section 4 | yes |
| b2: the interval [4,5] | section 7 | yes |
| b3: hypothesis of Proposition 3 | section 5 | yes, and the new case of the proof is right |
| b6: names in the program, one test of Proposition 4 | the program, section 9 | yes |

## Not checked

- The construction of the earlier note was read for what Theorem 1 uses. It has its own [reports](../four-first-moved/summary.md).
- The plan in section 7. In particular I did not check that connecting rows for all pairs that agree at Γ would be enough to make all intervals disjoint. The note gives no proof of this and claims none.
- Whether the results are known. I did not search the literature. The note cites no published theorem.
- Anything in Lean.

## Findings

No error and no gap in a definition, statement or proof.

1. Place: "In short", third item, last sentence.
   Problem: The sentence said that where ID fails, every family sends even numbers to odd places, or lacks an answer in an even row, beyond every bound. The corollary of Proposition 2 has one more case: an even row y with d_y odd. The sentence left it out, so it said more than is proved. I do not know whether the stronger sentence is true. The proof does not give it. In the table with S_0 = S_1 = S_3 = ∅, S_2 = {0,1}, S_4 = {2} the even numbers are closed under products, but d_4 = 1. In the collapsed table row 2 is {1}, so 2·1 = 2, while 4·2 = 0 in the old table.
   Repair: Name the third case. Done in this job, and listed in section 12 of the note. The corollary itself was right and is unchanged.
2. Place: section 5, "The row law".
   Problem: The proof treats only active rows p. For an inactive row p the new row is [0, π(P)), and the law is trivial, because Q∘R ≤ Q. This is not said.
   Repair: None needed. Half a sentence would help.

## What the result depends on

- [No finite set of first moved numbers has strength](../../results/unf/one-infinite-family/four-first-moved.md), sections 3 to 8: checked by a second reader, the same model as the writer. Used for Theorem 1 and the corollary.
- [One infinite family of increasing lists](../../results/unf/one-infinite-family/README.md), Lemmas 1 and 3: checked by a second reader, the same model as the writer. Used for the four propositions and the corollary of Proposition 2. I read both proofs and found no gap.
