# Report: One infinite family of increasing lists, as a principle of its own (reader c, the repaired text)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [results/unf/one-infinite-family/README.md](../../results/unf/one-infinite-family/README.md) at commit 0146c17 (SHA-256 beginning 664af6170484). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6), for the first text and for the repairs with Theorem 3, in separate jobs; the statement ID and its upper bound are by OpenAI Codex
reader: Anthropic Claude (claude-opus-5-6), a separate job that wrote no part of the note and no earlier report. It read the earlier reports only after forming its own verdict
other vendor: no. The writer and all three readers are the same model, so they can share blind spots
claim: (Theorem 1) The requests with a = 0, a = 1 or a = b can be met together by a primitive recursive family, provably in RCA₀. (Theorem 2) For each m, RCA₀ proves that ID is equivalent to ID with only the requests a ≥ m. (Theorem 3 and its corollary) In Theorem 1 the numbers 0 and 1 may be replaced by any two numbers. (Proposition 1) In ZFC, ID holds exactly when a certain computable tree has rank at least every computable ordinal. ID ⇒ Chain ⇒ Deletion over RCA₀. Also Lemmas 1 to 3.
verdict: holds as written

## Verdict for each part

| part | verdict |
|---|---|
| Sections 1 and 2, the statement and its class | right |
| Proposition 1, with the new proof of (4)⇒(2) | holds as written |
| ID ⇒ Chain ⇒ Deletion, over RCA₀ | holds as written |
| "What ID cannot imply" (new since the first reports) | holds as written, with Mostowski's theorem on trust |
| Section 3, bounds from other notes | quoted correctly; not checked themselves |
| Lemmas 1 to 3 | hold as written |
| Theorem 1 | holds as written |
| Theorem 2 and the first corollary | hold as written |
| Theorem 3 and its corollary (new since the first reports) | hold as written |
| "Where the construction stops" | a fair description of an obstacle; it proves nothing and does not claim to |
| Section 7 | reproduced |
| Section 8 | the sentences on strength follow from Theorems 2 and 3; the rest is judgement |

## Checked

**The statement.** An answer y to (a,b) with a < b has a member above b, so y ≥ b+2. For a = b the row is [0,b), with y ≥ b. Every row law uses only rows up to y. The requests at b are exactly the traces that the rule in [the finite question](../../results/unf/increasing-lists/README.md#the-finite-question) asks for at k = b, a = b included.

**Proposition 1.** The root now exists. Its immediate successors are the two tables through 1. The order ≺ is linear and computable, and the argument that it is a well-order is complete. The induction gives rank(s) ≤ the order type of the nodes before s. The root comes last, so its rank is at most β with β+1 computable, against (4).

**Chain.** The bound on finitely many answers is Σ⁰₁ bounding. The function from a number to the least bound is computable in the family and total, so its iterates exist in RCA₀. The indices in I_j ⊇ [1, n_{r−j}] are right, and n₀ = 1.

**What ID cannot imply.** V_κ has the same sets of numbers, and ID is arithmetical in one such set. The argument with the least inaccessible cardinal is done inside the theory, so it gives a contradiction there and not only in the metatheory. The argument with L needs only that the theory ZFC with ID proves "L satisfies ID", which absoluteness gives.

**Lemmas 1 to 3.** Each use of the row law has both arguments below the size of the row. In Lemma 2, D ≥ b+2, so the request (b+1,D) is not of the form (D,D), and w(b+1) > D. In Lemma 3 the positions xz stay at least m when x is kept and z ≥ m.

**Theorem 1.** All products and all cases of the law were computed again. Cases tried on purpose: an active row u with no members, u0 = 0 and u0 > 0 when the first argument is ζ̄, ζ = d_x, b = N, S₁ empty.

**Theorem 3.**

- *The step (0,b).* Images of blocks stay inside the copy, because xe+k−1 = x(e+k−1) < x < b. The last row has size b < M, so it meets old places only.
- *The points.* No inserted point can fall inside a block. Otherwise two places would differ by less than k. So each segment is an interval of numbers, and k̄ gets the number M.
- *The rows.* (e,v) with v ≥ k lies below d̄_x exactly if e+k ≤ d_x. Condition 2 then makes the rule valid on the whole segment.
- *The products.* A first moved number c_x inside a block is no problem for line 2: if the whole block lies below d_x and its first number is fixed, condition 2 fixes the block. Otherwise no inserted point of that block lies below d̄_x.
- *The law for x̄, second case.* This was named as a step most in doubt. The equivalence "e+k ≤ d_u exactly if xe+k ≤ d_h" follows from d_h = x(d_u), since x is increasing up to d_x. The points (ue,v) lie in the domain of x̄, because ue+k ≤ u < d_x. For inactive u one has ue = e and h is inactive too. So both sides agree.
- *The law for (e,u).* The first argument may be one of the first k points of the segment. Its row is then inactive, and line 4 covers it. So no separate case like the one with ζ̄ in Theorem 1 is needed.
- *The new places.* This was the other step in doubt. E is contained in E′, as the points (0,f). Condition 1 holds inside a segment because it holds for E, and across segments because they are disjoint. Condition 2 holds for the rows x̄, for the rows (e,u) with the old rows among them, and for the last row, whose domain ends at the number b ≤ N, hence inside the segment of 0.
- *Count and base theory.* There are b + |Z|(M−k) points and one last row, so at most b(M−k+1)+1 new rows. "Stage s is a marked table and answers its requests" is a bounded check, so Σ⁰₁ induction suffices.

**Attempts to break it.** I looked for these and found none: two blocks that overlap after a move; a row that moves part of a block before the end of its domain; a place whose block meets the end of a domain; a request at b ≤ k that is missed; a hidden use of a family that is not yet built.

## Computations

- The script beside the note ran again: 21 seconds, no failure, every count as printed in section 7.
- A separate program, written from the text and not from that script, and not kept here:
  - It lists all tables through 1, 2, 3, 4 and 5: 2, 7, 37, 272 and 2,647. Lemmas 1 and 3 hold in all tables through 5.
  - For k = 1 to 4 it takes every table through at most 4 with every set of places that obeys conditions 1 and 2, and a random part (two fifths) of those through 5. It applies the three steps for every b and checks every new row, both conditions and the count of rows. That is about 58,000 steps, 15,082 of them of the kind (k,b). There was no failure. These inputs are more general than the tables which the construction itself produces.
  - About 3,500 further random steps for k = 1 to 5, with up to 51 places, had no failure.
  - It can see a failure. When the old numbers are inserted only after the first block, 165 of 450 random runs break.
  - It gives the printed example with N = 4.
- These are checks of examples and not proofs.

## The named gaps, after reading the two reports

| remark | place of the repair | closed? |
|---|---|---|
| a3, b1: the tree had no root | section 2, definition of a history and of the rank | yes |
| a7: rank of a computable tree without a source | section 2, (4)⇒(2) | yes, by a full proof |
| a1, b4: "no large cardinal follows" | section 2, "What ID cannot imply" | yes; the sentence on lower bounds is withdrawn |
| a2, b5: pairs that are not neighbors | Theorem 3 and its corollary | yes |
| b2, b3: two sentences in section 8 | section 8, third row | yes, both are withdrawn |
| a4: base theory of ID ⇒ Deletion | section 2, after Chain | yes |
| a5: "elementary" | sections 5, 6 and 9 | yes, the word is gone |
| a6, b6: the script | script, and last part of section 7 | yes |

I found no new error in the repaired passages.

## Not checked

- The upper bound from one Vopěnka cardinal, the lower bound for Deletion, Deletion ⇒ UNF, and the drafts under them. I compared only their statements and statuses.
- Hamkins's Theorem 8. I did not open the paper beyond its abstract. Reports a and b compared the statement.
- Mostowski's absoluteness theorem, which is standard.
- Whether the results are new. Nothing is Lean-checked.

## Findings

Neither of them blocks a step. Both are answered in the note, under "Changes after a further reading".

1. Place: the status line, section 9, fourth item, and section 10.
   Problem: they call Theorem 3 and the repairs unread.
   Repair: say that they have been read.
2. Place: Theorems 2 and 3 and the corollaries.
   Problem: m and k are fixed before RCA₀ is mentioned. The proofs give one sentence for all m and for all k, which is slightly more.
   Repair: add this as a remark.

## What the result depends on

- The numbered results and ID ⇒ Chain ⇒ Deletion: no other result of this repository.
- ID from one Vopěnka cardinal: [upper.md](../../results/unf/increasing-lists/upper.md), draft.
- Deletion ⇒ UNF: [the reductions](../../results/unf/increasing-lists/README.md), draft.
- The lower bound: [the bound for Deletion](../../results/supercompact/increasing-lists-lower-bound/README.md), checked by a second reader, assuming earlier drafts.
