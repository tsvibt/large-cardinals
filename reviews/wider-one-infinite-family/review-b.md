# Report: One infinite family of increasing lists, as a principle of its own

Written by Claude (claude-opus-5-6), an AI system under the direction of Tsvi Benson-Tilsen, on 2027-01-01, 04:10, from [results/unf/one-infinite-family/README.md](../../results/unf/one-infinite-family/README.md). The note was not yet committed when it was read: the repository stood at commit 66647bc3f340, and the SHA-256 of the note begins d9329a888c2c. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b, a separate job that took no part in the note and did not see the other report
other vendor: no. The reader is the same model as the writer, so this is not an independent reading
claim: the new results of the note: Lemmas 1 to 3, Theorem 1 (the requests with a = 0, a = 1 or a = b can be met together by a primitive recursive family, provably in RCA₀), Theorem 2 (ID is equivalent to ID with only the requests a ≥ m), its Corollary, and Proposition 1 with the chain ID ⇒ Chain ⇒ Deletion
verdict: holds with repairs named

No error was found in Lemmas 1 to 3, Theorem 1, Theorem 2 or the Corollary. The repairs concern one missing definition in section 2 and some sentences in sections 2, 8 and 9 that say more, or less, than the proofs. None of them changes a theorem.

## Checked

**The statement.** ID is the statement of the source: "every positive index survives the first round" in the [finite question](../../results/unf/increasing-lists/README.md#what-is-proved-here) with all natural numbers as indices. The case a = b is included in both. The excluded case b = 0 costs nothing. The reading of a request is right, including y ≥ b + 2 when a < b and the allowed case y = b when a = b. The law for row y uses only rows up to y, so initial parts are tables. The class is Σ¹₁ as written: the matrix is Π⁰₂.

**Lemma 1.** Every row satisfies xx = c_x, in the active and in the inactive case. The uses of the law at z = x and z = d_x are legal, since both are below d_y.

**Lemma 2.** The request (b+1, D) is legal because y ≥ b + 2. The step h(a) = h(w(a)) = w(y(a)) is the law of row w at x = y, z = a, both below D. The conclusion on the trace uses a < b at the right place. The remark on a = b is right.

**Lemma 3.** Checked for kept and not kept rows, for both reasons why a row is not kept, for m = 0, for y = m, and for inactive answers. Positions xz with x kept and z ≥ m are again at least m, so the restricted row is closed.

**Theorem 1.** All products in the cases (0,b) and (1,b) were computed again for active and inactive rows, at the end of the domain and beyond it. Small cases tried on purpose: an active row u with S_u empty, u·0 = 0 and u·0 > 0 in the row (ζ,u), ζ equal to d_x, b = 1 (where (1,b) is the request (b,b)), b = N, and a place ζ that equals the image of itself. The set Z is closed in the way the proof needs: if u < d_x ≤ x < b and ζ < d_u, then uζ is in Z when u is active, and equals ζ when it is not. The count of new rows is right. The construction is primitive recursive, and the law is a Π⁰₁ statement proved by induction on a Δ⁰₁ condition, so RCA₀ is enough. The example with N = 4 was recomputed.

**The weaker deletion rule.** All positive indices survive every round in the infinite family. A finite number of rounds uses finitely many witnesses, so the finite form follows.

**Theorem 2 and the Corollary.** The request (a+m, b+m) has b + m > m because b ≥ 1. In the Corollary row m is inactive and answers (m,m), and the requests (b,b) with b < m are answered by the rows put in front.

**Proposition 1 and Chain.** The four implications, once the root is defined (finding 1). The step (4)⇒(2) needs that a well-founded computable tree has a computable rank ρ; then ρ + 1 is computable and the root does not have rank ρ + 1. The induction I_j ⊇ [1, n_{r−j}] is right. ID ⇒ Chain needs only a bound on finitely many answers, so ACA₀ is more than enough.

**Small cases by hand.** The statements for sizes 1 and 2 are right, also when S_1 is empty.

**By computer.** The script of the note ran in 7.7 seconds and printed what the note says. A separate program, written for this report without the note's code, enumerated all tables. It finds 2,647 through index 5, the number in the source, and 33,194 through index 6. None of these meets all five requests of sizes 1 and 2; four is the most. The example through 7 meets all five. The same program rebuilt the construction of Theorem 1 and checked every row in about 3,400 random steps. These are checks of examples and not proofs.

**Citation.** [Hamkins, Theorem 8](https://arxiv.org/pdf/1606.03778#page=7) was opened. Its clauses (1) and (4) say what the note reports, for inaccessible δ.

## Not checked

- The upper bound from a Vopěnka cardinal and the lower bound for Deletion. They were compared with their sources for statement and status only. The note reports both correctly.
- The proof of Hamkins's theorem. The paper says only that it follows the argument for its Theorem 6.
- Mostowski's absoluteness theorem and the fact on ranks of computable trees are standard. I used them from general knowledge, and did not open a textbook.

## Findings

All are minor.

1. Place: section 2, definition of a history, and Proposition 1, clauses (3) and (4).
   Problem: the tree has no root as defined. There are two tables through 1, with S_1 = {0} and with S_1 empty, and each gives a history of length one. So "the root of 𝒯" is not defined, and "rank at least ω" in the description of Chain is not either.
   Repair: count the empty sequence as a history, and make it the root. Then the proof and "rank at least ω is the same as histories of every finite length" are right as they stand. Do not repair it by fixing S_1 = {0}: then (1)⇒(2) needs an extra argument, since a family for ID may have S_1 empty. Also say that max T_i means the last index of T_i.

2. Place: section 8, third row: "the maps that fix their whole domain below the last input, contribute nothing".
   Problem: for the requests (b,b) this is not shown. Theorem 1 shows that they can be met together with a = 0 and a = 1. It does not show that ID follows from the other requests, and section 9 rightly lists that as not known. For a = 0 and a = 1 the sentence is justified, by Theorem 2 with m = 2, and not by Theorem 1 alone.
   Repair: say that by Theorems 1 and 2 the first moved numbers 0 and 1 contribute nothing, and that the requests (b,b) cost nothing on their own, while it is open whether they can be dropped.

3. Place: section 8, third row: the strength "lies in the supply of maps whose first moved number ranges over all numbers".
   Problem: section 9 says that it is open whether an unbounded range is needed. What is proved is that the requests with a ≥ m suffice for each fixed m.
   Repair: say that.

4. Place: section 2, "No large cardinal follows from ID itself".
   Problem: the argument given covers only hypotheses that fail in L, such as the existence of 0♯. An inaccessible cardinal can exist in L, so the heading needs one more line for it.
   Repair: restrict the heading, or add: if κ is the least inaccessible cardinal, then V_κ is a model of ZFC without one, and ID is true in V_κ exactly when it is true in the universe.

5. Place: section 6, Corollary, and section 9, fourth item.
   Problem: pairs of first moved numbers that are not neighbors, such as {0, 2}, appear nowhere. The Corollary covers {m, m+1}, and section 9 calls three or more numbers open. A reader may think that all pairs are settled.
   Repair: say what is known for {m, n} with n > m + 1. It may be an easy addition. For the requests with a in {0, k} or a = b, insert the old numbers k, …, N after the block 0, …, k−1 and after each block to which a row moves it whole. In my program these images were always blocks of k neighbors and did not overlap. Every row passed in about 3,500 random steps for each of k = 2 and k = 3. This is a test and not a proof.

6. Place: check_small_traces.py, docstring and printed headings.
   Problem: the script calls the deletion of the first m numbers "Lemma 2". In the note it is Lemma 3. Also, the sample of later rows in the long run skips rows with more than 400 members, which the note does not say.
   Repair: change the number, and add the words "with at most 400 members" in section 7.

## What the result depends on

- Lemmas 1 to 3, Theorems 1 and 2 and the Corollary use nothing outside the note.
- Proposition 1 uses the standard fact on ranks of computable trees.
- ID from one Vopěnka cardinal: [upper.md](../../results/unf/increasing-lists/upper.md), draft.
- Deletion implies UNF: [increasing-lists](../../results/unf/increasing-lists/README.md), draft.
- The lower bound for Deletion: [increasing-lists-lower-bound](../../results/supercompact/increasing-lists-lower-bound/README.md), checked by a second reader, assuming earlier drafts.
