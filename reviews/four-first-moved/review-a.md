# Report: No finite set of first moved numbers has strength (reader a)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [results/unf/one-infinite-family/four-first-moved.md](../../results/unf/one-infinite-family/four-first-moved.md). The note was not yet committed when it was read. The text read has SHA-256 beginning d3bbfedf9d64, and its script has SHA-256 beginning 9b755c4a85c8. The last commit before it was 194511b. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that wrote no part of the note and did not see the report of the other reader
other vendor: no. The writer and the reader are the same model, so they can share blind spots
claim: (Theorem 1) RCA₀ proves, as one sentence about all K ≥ 1, that a primitive recursive family with the row law answers all requests (a,b) with a < K, a ≤ b, b ≥ 1, and all (b,b) with b ≥ 1. (Corollary) RCA₀ proves that for every n one finite table with the row law answers all (a,b) with a ≤ b, 1 ≤ b ≤ n. (Theorem 2) There is an infinite primitive recursive set A of upper density 1 for which RCA₀ proves ID_A.
verdict: holds as written

## Verdict for each part

| part | verdict |
|---|---|
| Section 3, codes, morphisms, the commuting square (1) | holds as written |
| Lemma 1, the rank | holds as written |
| Section 5, tables and maps, with (Init), (Ext), (Fun), (Len) | holds as written |
| Lemmas 2 and 3 | hold as written |
| Lemma 4, the row law | holds as written |
| Theorem 1, Corollary, Theorem 2 | hold as written |
| Base theory and size | the claim is right. Three sentences are shorter than they should be (findings 1 to 3) |
| Section 9, what follows for ID and ZFC | follows from the quoted results, under the assumptions that the note states |
| Section 10 | reproduced |

## Checked

**The logical skeleton.** There are two inductions. The first is on the rank and gives the tables, the maps and the four facts together. It does not use the row law. The second part (Lemmas 2 to 4) uses the finished tables and maps, so there is no circle. The row law is not proved by induction on rows. For each row it comes from Lemma 3, (Ext), (Fun), (2) and (1) alone.

**Section 3.** Composition is defined in every case that can occur, with one rule for each. When ι is applied to a morphism from 0 it is read as o, and all rules respect this. The identities are neutral on both sides, which (1) needs. In (1), the components at places j > a occur twice, once inside the new code and once outside. Both copies agree on both sides. Associativity is not used anywhere.

**Lemma 1.** I computed all four parts again. Part 2 rests on the equation ρ_k(Φ,δ) = V(|γ₀|,…,|γ_{a−1}|,|γ|), which is exact. Part 3 needs X_j ≥ 1, which holds because w₀ = 1. The case j = q is the definition of w_{n+1}. I also evaluated part 3 numerically for a few small entries.

**Section 5, each call.** The calls have smaller rank: T_n⟨Φ·n⟩, the two maps with target Φ·n, and β_n(Φ) for a step M; D(Φ,γ) for a step C; the target (Φ′,δ′_a) in the case ι. Maps also use the tables at their own two ends, see finding 2.

- Step C. The kinds of Φ and δ fit together to a frame for k. Since k > n, (Init) gives T_n⟨Φ⟩ as an initial segment of D(Φ,γ) also when k is larger than the step at which the frame is used. In the case ι the values lie in D(Φ′,δ′_a), because K_{n+1} = a+1 and so (Φ′,δ′) restricted to n+1 is (Φ′,δ′_a).
- (Fun) in step C. The cases listed are all cases. In the case f = ι, f′ = k(g′), the use of (Ext) for the map of (φ′,g′) is right, and its target has smaller rank.
- Step M. Equation (3) is exact, and (4) follows. The condition b > e_a(0) is used at one place, to show that β_n(Φ·n) > ℓ_n(Φ), so that no old row is cut off. Without it the construction would fail, and the lists of section 8 satisfy it.
- The maps are strictly increasing and have their values in the new table, by (2).

**Lemma 2.** The unit map is the identity strictly below e_a(Φ), also when the gap before the constant a is not empty. So the first moved number is the constant itself, in every frame.

**Lemma 3.** In each case the morphism handed down has a target of smaller rank, and y is a point of its source table. In the case ι, y is not the last point, so y′ lies in D(Φ′,δ′_a).

**Lemma 4.** I went through all cases, with z below, at and above the domain size of x, for each kind of step that made row x. In the case z < d_x of a step M, the product xz lies below x = β_j(Ξ·j), and there G is the map for ξ·j. That is the point where (1) applies. Row x′ is the same row in T_k⟨Θ·k⟩ and in T_{k+1}⟨Θ⟩, because x′ < y. Every argument x, z < d_y is a point of T_k⟨Θ⟩, so G is defined there.

**Attempts to break it.** I looked at: codes with step numbers larger than the step where the frame is used; the same step number nested in itself; gaps before several constants filled at once; the first step with b = 1 and with a + 1 = b; d_x = 0 (this never occurs, since b ≥ 1); requests that repeat; and K = 1. None gives a problem. The growth is a tower whose height is the number of constants. This does not conflict with the Observation in the note on three first moved numbers, which says only that copies of a gap must be spread out.

**Theorem 1.** Before b is treated there are at least b+1 rows, so b < t_n, and e_a = a < b. The answer has y(a) = t_n > b, so its trace on [0,b] is exactly [0,a). The corollary follows with K = n+1, since a ≤ b ≤ n gives a < K.

**Theorem 2.** In stage s the numbers in [t,(s+1)t) are all constants, which gives the density. Each new request has b < t′ and e_a < b, so the conditions hold. Each stage at least doubles the length, so at most x+1 stages decide whether x is in A.

**Base theory.** Codes, frames and morphisms are finite objects. The construction calls itself only at arguments that are computed directly from the given argument. So the recursion is unnested, with a primitive recursive bound on its depth. Recursion with changing parameters of this kind is primitive recursive, and RCA₀ proves that such functions are total. K is an argument of one function, so one sentence about all K is proved, and the tower of height K is no obstacle. The induction statements are Π⁰₁, and RCA₀ has induction for them. No set is formed that is not computable.

**Section 9.** If ZFC proved ID, then T would prove ID, and so Deletion. By the quoted bound T would prove the reflection statement for itself, and so its own consistency. With T consistent this is impossible. I compared the quoted bound with the front page of its source. It is stated there over PA for Deletion, and the note uses it correctly.

**By computer.**

- The script of the note was read and run again. It took 16 seconds and gave all the numbers in section 10.
- I wrote a second program from the text of sections 3 and 5, without using code of the first. It composes morphisms explicitly. It tests what the first script does not test: (Init) and (Ext) for all m < n, (Fun) for two random morphisms one after the other, and the square (1). It also tests the row law in random frames after every kind of step, and that every map is strictly increasing. The codes may use any step of the list, also later ones than the frame. In 200 seconds it made 7,393 random lists of steps, 21,779 answers, 160,349 tests of the row law (71,329 in frames that are not empty), 155,738 tests of (Fun), 439,384 tests of (Ext) and (Init), and 39,793 tests of (1). Cases beyond a length of 130 were given up. Nothing failed. The program is not kept in the repository.

These runs are tests of examples.

## Not checked

- The lower bound for Deletion and the theorems of the source note were taken with the status they have. Only their statements were compared with their use.
- The remark in section 11 that the even numbers are the smallest open case is a judgement of the writer. I did not try to settle it.
- No literature was searched. The note cites no published theorem.

## Findings

None of these touches a statement or a step of a proof. They are suggestions for the wording.

1. Place: section 8, "Base theory and size", the sentence that the facts of sections 5 to 7 have the form "for all frames and morphisms of rank at most r, a decidable property holds".
   Problem: Lemma 3 says "there are k and ξ". As it stands this is an existential statement inside a universal one, and the note does not say why it is decidable.
   Repair: one sentence. The proof of Lemma 3 computes k and ξ by a primitive recursive descent, so the lemma can be stated for these values. Or: the target of ξ has rank at most that of the target of φ, and only finitely many frames and morphisms with a computable bound have that rank, since |(k;δ)| is larger than k and than each |δ_j|.
2. Place: section 5, "All tables and maps used on the right have smaller rank", and section 8, "lowers the rank at each call".
   Problem: a map for φ: Φ → Φ′ also uses the tables of Φ and Φ′ (its last point goes to the last point). The table of Φ′ has the same rank as the map.
   Repair: say that at each rank the tables are defined before the maps. By Lemma 1 (4) the table of Φ is then there too. For the depth use 2ρ for tables and 2ρ+1 for maps.
3. Place: section 5, "The table T_n depends only on the steps before σ_n".
   Problem: this is true but not argued, and the recursion for a frame for n can use tables T_k with k > n. Codes may contain later steps, and then T_n⟨Φ⟩ depends on them.
   Repair: say that every step number in a code that the recursion for T_n⟨0⟩ produces is smaller than n. State the facts of sections 5 to 7 for all finite lists that satisfy the conditions. Then the conditions for the next step can be checked from the facts for the list before it, as the lists in section 8 need.

## What the result depends on

- Theorems 1 and 2 and the corollary: only the definitions in section 1 of the [source note](../../results/unf/one-infinite-family/README.md).
- Section 9: Theorem 2 of the source note (checked by a second reader, the same model as the writer) and the [lower bound for Deletion](../../results/supercompact/increasing-lists-lower-bound/README.md) (checked by a second reader, assuming earlier drafts).
