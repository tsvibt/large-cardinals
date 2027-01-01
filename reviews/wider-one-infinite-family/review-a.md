# Report: One infinite family of increasing lists, as a principle of its own (reader a)

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/unf/one-infinite-family/README.md](../../results/unf/one-infinite-family/README.md). The note was not yet committed when I read it. The branch was at commit 66647bc3f340, and the SHA-256 of the file I read begins d9329a888c2c. Not peer reviewed.

writer: Claude (claude-opus-5-6); the statement ID and its upper bound are by OpenAI Codex
reader: Claude (claude-opus-5-6), a separate agent that took no part in the writing and has not seen the other reader's report
other vendor: no. The reader is the same model as the writer, so this is not an independent reading
claim: Theorem 1 (RCA₀ builds a primitive recursive family with the row law that answers every request with a = 0, a = 1 or a = b). Theorem 2 (for each m, RCA₀ proves that ID is equivalent to ID with only the requests a ≥ m). Lemmas 1 to 3. Proposition 1 (in ZFC, ID holds exactly when a computable tree has rank at least every computable ordinal). ID ⇒ Chain ⇒ Deletion.
verdict: holds with repairs named

Every numbered result (Theorems 1 and 2, the Corollary, Lemmas 1 to 3, Proposition 1) and both arrows are correct. Their proofs hold, apart from the small slip in a definition in finding 3. I found no counterexample. Finding 1 is the only one where a stated conclusion goes beyond its argument, and it concerns a remark outside the numbered results. Finding 2 is an omission. Findings 4 to 7 are about wording and sources.

## Checked

**Statement and words (section 1).** The reading of a request is right, including a = b and y = b. In the row law every entry used is at most y, because xz ≤ x for every row x. So initial parts of tables are tables.

**Proposition 1.** All five arrows hold, once the root is fixed as in finding 3. For (4)⇒(2): the tree is computable, since each condition on a history is a finite check. A computable tree with no infinite branch has a computable rank β, and (4) at β + 1 contradicts this. Having histories of every finite length is the same as rank at least ω, so Chain is the case ω. It is Π⁰₂ as written.

**Chain ⇒ Deletion.** I checked the indices. If 1 ≤ b ≤ n_{r−j−1}, then b and all answers to requests at b lie in [1, n_{r−j}]. So the round keeps b. The traces asked for by Deletion are [0,a) with 0 ≤ a ≤ k, which are the requests of ID at b = k.

**ID ⇒ Chain.** RCA₀ suffices. The bound for finitely many answers is an instance of Σ⁰₁ bounding, and the lengths are reached by primitive recursion. See finding 4.

**Lemma 1.** Checked for active and inactive x. The law is used only at z = x and z = d_x, both below d_y.

**Lemma 2.** With D > max(L, y) we have b + 1 < D, and y and a are below D. So both uses of the row law for w are allowed, and y(a) lies between b + 1 and D. The conclusion h(a) ≥ w(b+1) > D holds, and d_h = b. The remark about a = b is right too.

**Lemma 3.** Checked in all cases: y kept or not, and x kept, inactive, or active with c_x < m. The new parameters are c_y − m and d_y − m.

**Theorem 1, requests (b,b) and (0,b).** All products and all cases of the law are right, and b = 1 is covered.

**Theorem 1, request (1,b).** I checked each of these by hand:

- Z lies below b, and all its members are inactive.
- The listed maps are increasing, have the stated domains, and take values below their own row. For ζ = 0 they give back the old rows.
- The four product lines hold, including ζ = d_x in line 2, v = 0 in line 4, and the reading for inactive rows.
- In the law for the row x̄, the case of ū and (ζ,v) needs uζ in Z and x(d_u) = d_h. Both hold.
- In the law for the row (ζ,u), the cases whose first argument is ζ̄ hold both for u0 = 0 and for u0 ≥ 1.

**The base theory of Theorem 1.** The construction is a primitive recursion on a code of the finite table. The statement "the table at stage s obeys the law and answers its requests" is a bounded check on that code. Σ⁰₁ induction is enough, so RCA₀ proves it.

**Theorem 2 and the Corollary.** Right. S′ is computable from S. In the Corollary row m is [0,m), which answers the one remaining request (m,m).

**Small cases (section 7).** Sizes 1 and 2 are right by hand.

**Own computation.** I read the note's script but did not run it, so its reported counts are not confirmed. I wrote a separate script.

- Lemmas 1 and 3 hold for every table through 1, 2, 3, 4 and 5. There are 2, 7, 37, 272 and 2,647 of them. The last number agrees with the count in the earlier note.
- The steps (0,b) and (1,b) of Theorem 1 were applied to every table through at most 4, with every row checked (2,112 steps).
- 3,578 further random steps passed, with every new row checked. So did finite tables of the Corollary for m ≤ 3.
- The example with N = 4 comes out as printed.
- The table through 7 in section 7 is right, and a complete search finds no table through 6.

These are checks of examples and not proofs.

**Cited theorem.** I opened Hamkins, [arXiv 1606.03778](https://arxiv.org/pdf/1606.03778#page=7), and read page 7. Theorem 8 says what the note says. For an inaccessible δ its items (1) and (4) are that δ is a Vopěnka cardinal, and that for every A ⊆ V_δ there is a stationary set of (<δ,A)-extendible cardinals below δ. The embeddings there have λ < j(κ), as upper.md uses. The paper gives no separate proof. It points to the argument for its Theorem 6, which I read and found no problem in.

**Bounds quoted in section 3.** The statuses agree with the headers of the cited files and with the summary of the upper bound in `reviews/`. The description of T agrees with its definition in the note on the lower bound. Since PA with Deletion is said there to prove the reflection principle, ACA₀ with ID proves it too, given those drafts.

## Not checked

- The upper bound from a Vopěnka cardinal, beyond its statement and its use of Theorem 8. I read the argument once and did not verify it.
- The lower bound for Deletion and the drafts under it, and Deletion ⇒ UNF.
- Mostowski's absoluteness theorem and the fact about ranks of computable trees. Both are standard, and I did not look them up.

## Findings

1. Place: section 2, "No large cardinal follows from ID itself".
   Problem: the heading speaks of all large cardinals. The argument with L excludes only what cannot exist in L, such as 0♯. It says nothing about inaccessible, Mahlo or weakly compact cardinals, which L can have. The last sentence, "Its lower bounds are about consistency and reflection only", does not follow either. For example, "T has an ω-model" is itself a Σ¹₁ sentence, and absoluteness does not prevent ID from implying it.
   Repair: add one argument. Suppose ZFC with ID proves that there is an inaccessible cardinal. Work in that theory and take the least one, κ. Then V_κ satisfies ZFC, and it satisfies ID because it has the same sets of numbers. So V_κ has an inaccessible cardinal. That cardinal is inaccessible in the universe and below κ, a contradiction. Hence ZFC with ID would be inconsistent. The same covers every notion that implies inaccessibility. Replace the last sentence by: "So a lower bound has to speak of consistency, reflection, or the existence of models."

2. Place: section 9, fourth item, with the Corollary in section 6 and "Where the construction stops".
   Problem: the list of open cases is incomplete. Theorem 1 and the Corollary treat the pairs {m, m+1}. The note calls the question open for sets of three or more first moved numbers. Pairs of numbers that are not neighbors, such as {0,2}, are covered by neither. A reader may think that all pairs are settled.
   Repair: say that the pairs {m, m′} with m′ > m + 1 are not treated. By Lemma 3 and the padding in the Corollary only {0,k} with k ≥ 2 matters. One route looks possible, but I did not check it: keep the numbers 0 to k − 1 together as a block that is moved rigidly, and insert the old material after the last number of each moved block.

3. Place: section 2, definition of a history, and "the root of 𝒯" in Proposition 1.
   Problem: every history begins with a table T₀ through 1. There are two such tables, S₁ = {0} and S₁ = ∅. So 𝒯 as defined has two least elements and no single root.
   Repair: count the empty sequence as a history and as the root. Nothing else changes. Fixing S₁ = {0} instead would need a reason in (1)⇒(2) why the family may be taken with that row.

4. Place: section 3, second row of the table.
   Problem: it cites section 2 for ID ⇒ Deletion over ACA₀, but section 2 names no base theory for this.
   Repair: say in section 2 that RCA₀ proves it, by Σ⁰₁ bounding and primitive recursion. ACA₀ is correct but more than needed.

5. Place: section 5, "So this weakening of Deletion is elementary"; also the Corollary and section 9.
   Problem: "elementary" is not defined. It can be read as "provable in elementary arithmetic", which is not shown. What is shown is a primitive recursive construction, verified in RCA₀.
   Repair: say "provable in RCA₀, by a primitive recursive construction".

6. Place: check_small_traces.py, the text at the top and the heading printed for the second part.
   Problem: deleting the first m numbers is called "Lemma 2" there. In the note it is Lemma 3.
   Repair: change the number in both places.

7. Place: section 2, (4)⇒(2), "This is a standard fact".
   Problem: no source is named, and Proposition 1 rests on the fact.
   Repair: cite a textbook that the writer has opened, or add the short proof. Suppose 𝒯 has no infinite branch and has rank at least every computable ordinal. Then a computable linear order is a well-order exactly when its tree of finite descending sequences has an order-preserving map into 𝒯. That would make the set of indices of computable well-orders Σ¹₁, which is false.

## What the result depends on

- Theorems 1 and 2, the Corollary, Lemmas 1 to 3, and ID ⇒ Chain ⇒ Deletion: no other result of this repository.
- The upper bound for ID: [upper.md](../../results/unf/increasing-lists/upper.md), draft, and Hamkins's Theorem 8.
- Deletion ⇒ UNF: [the reductions](../../results/unf/increasing-lists/README.md), draft.
- The lower bound for ID: [the bound for Deletion](../../results/supercompact/increasing-lists-lower-bound/README.md), checked by a second reader, assuming earlier drafts.

The note stays a draft until the repairs are made and read.
