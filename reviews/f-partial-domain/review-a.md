# Report: Between P and F: how far can a row stay alive by elementary means? (reader a)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [results/f/partial-domain-variants/README.md](../../results/f/partial-domain-variants/README.md). The note was not yet committed when it was read. The branch stood at commit 32234a0a8ff2, and the SHA-256 of the note began with fe92b54a42ec (script: 0df0a4c47909). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate run that took no part in the note and did not see the report of reader b
other vendor: no. Writer and reader are the same model, so they can share blind spots.
claim: (1) V^h is equivalent to F over PA. (2) U_φ is equivalent to P over PA for φ = f(b) with f provably total, and for φ = f(N) with f sublinear; the construction is primitive recursive when the data are. (3) If φ ≥ ε(c − b) for a fixed ε > 0, then U_φ implies M and hence G, so there is no primitive recursive bound. (4) V_r implies S_mix for fixed r, and S₁ for r up to 2^⌊K/2⌋ − 1. (5) A witness for F((r+1)k) yields a table with V_r(k) in which no four levels pass the test of V_{r−1}. Also Theorem 6 on the failures that remain.
verdict: holds with repairs named

Theorems 1 to 6 and their proofs hold. I found no false step in them. The repairs concern the text around the theorems. One of them matters: the summary in §1, the paragraph "The border" in §5 and the last sentence of §7 say more than Theorem 2 gives, and what they say beyond it is false when "elementary" means "primitive recursive" (finding 1).

## Checked

I read the whole note and the whole script line by line. I also read the sources it uses: the variants note §§1 to 5, the two-tests note, the block construction §§1 and 2, the walk note, and §§1 to 3 of the strict overlap note.

**Definitions.** The table, the levels, the arrow notation and rule 2 of F agree with the [page on F](../../principles/f.md). S₁, S_mix and G agree with their sources. In V_r, V^h, U_φ and M the row may depend on d, as in F. In S₁ and S_mix one row per triple is chosen. The note passes between the two correctly, by taking the row for the next mark after c.

**Theorem 1.** Correct. If h depends on the size, see finding 3.

**Theorem 2, Step 1 (blocks).** I rebuilt the source's proof.

- *Normalization.* R_{j(v)} sends the root at j(t) to e when j(v) ≤ j(t), so the left representative does not matter. On the right, x(j(s)) ≥ j(v) because v ≤ x̂(s).
- *Distributivity.* The case X∗Z = E uses only extensivity. The case X∗Y = E splits into X a root and X proper. In both, the caps agree because s lies above the start of Y. In the last case the conditions for survival agree by strict increase, and the caps agree by extensivity and the rule x̂∗y x̂ = x̂ ŷ on levels.
- *Order.* Only [e, ∞] starts at ∞, and the third power of a row kills exactly the levels from its start on.

I found no gap.

**Theorem 2, Steps 2 and 3.** Λ is closed under every x̂ because the lengths do not decrease and x is extensive. So the caps min(t, x̂(s)) stay in Λ. The position of b_0 in the new table is p_b, the number of levels below it, so M_b − 1 ≥ f(p_b) is the right condition. The recursion for M_i is not circular, since p_i uses only earlier lengths. In (b), N = nM exactly. PA can carry out the recursion because f is provably total. The single row works for every later d because c_{s'} lies in block c, below d_0.

**Theorem 3.** In (a), t fixes a and b because its start p is above b. Then u(q) = t(x(p)) < t(q) = d gives u(c) < d. Only the marked input p is used, and the triples of kept marks have rule 1. In (b) the m doublings need m old marks above t up to c, and two kept marks provide them. The test reaches t because t ≤ b + 2^(−m)(c − b). Dropping marks changes neither N nor c − b. The transfer of the growth bound from G to M and U_φ is right.

**Theorem 4.** In (a) the kept marks are a final segment, so the next kept mark is the next old mark. The distance bound 2^(j−1) starts with j = 1, as needed. In (b) I went through all positions of i and f relative to a, b and c. The spare mark is available each time, and the color ">" is excluded because c itself can be used for q. The row for y is tested at i < f − r only after the distances exceed r, and the text does this in the right order.

**Theorem 5.** This is the step I tried hardest to break.

- The cut value v = x(c − r) is ordinary, above c and below the next old mark, because rule 2 of F was used with that mark.
- "The last r levels below c" is read in H, where the numbering is different. The added roots put exactly c − r, …, c − 1 there, so V_r(k) holds in H.
- For an arbitrary row V of H, its rightmost generator y has ordinary first and second images, because D maps them to β and γ. That excludes the roots and e.
- D is strictly increasing up to γ, so r different levels of H below γ are killed. Since V is increasing, it also kills the r-th level of H before γ. The V_{r−1} test includes this level for every δ.

The four levels need not be marked and the row need not be a chosen one. The quantifiers are as claimed.

**Theorem 6.** The spare mark before c, or after p, keeps the order pattern, because named marks are kept marks. V does not change in the first case, and V(p') = V(p) contradicts strict increase in the second. The Ramsey bound depends on r and l, which are fixed. The consequence for l = 1 is right.

**Base theory.** Every proof is about one finite table, with finite Ramsey for fixed arity in Theorems 4(b) and 6. PA is enough. No step is circular, and no large cardinal assumption enters.

**Computation.** I reran [check.py](../../results/f/partial-domain-variants/check.py). It took one second and printed what §8 reports. I also wrote programs of my own.

- *Blocks:* 279 random block tables over small subalgebras of the classical tables with 8, 16 and 32 elements, with random nondecreasing lengths from 1 to 4. All instances of the laws, the order, the closure and the set of levels were right.
- *Theorem 5:* 96 random partial families of trimmed rows in the classical table of size 512, with r = 1 or 2. Each of the 129 rows with three ordinary levels killed the last r levels before its third one. These are not complete marked families.

## Not checked

- The growth bound for G itself. I read its proof but rely on the [summary of two reports](../2026-12-31-claude-f-variants-and-growth-summary.md).
- The construction of P, and its formalization in PA.
- The walk criterion (Theorem 2 of the walk note). I read it but did not certify it. Theorem 6 does not use it. The remarks before and after Theorem 6 do.
- The statement in §4 that two five-mark tables fail G on every four marks. The source reports it.
- Whether V_r ⇒ F holds. I have neither a proof nor a refutation.

## Findings

1. Place: §1, first bullet ("Counting up from b is elementary. Let f be any computable function"); §4, title; §5, "The border"; §7, last sentence ("a sublinear number of levels past b costs nothing").
   Problem: these passages drop the two conditions of Theorem 2.
   - Over PA, f must be *provably* total. "Any computable function" is right only as a statement about truth.
   - For a fast f the variant is not elementary in the sense used in the next bullet of §1. Let f be computable and nondecreasing, and let it dominate every primitive recursive function. Take a table for U_φ(2k) with φ = f(b), and keep the last k marks, which all lie at level k or higher. Either every kept t with b < t < c satisfies t ≤ b + f(b), and then the table satisfies M(k). Or some level exceeds f(k). So the number of levels is at least the smaller of f(k) and the least number for M(k). Both eventually dominate every primitive recursive function. So U_φ has no primitive recursive bound, and primitive recursive arithmetic does not prove it.
   - The same happens for some sublinear f. Let A be the Ackermann function in one variable, s(y) the largest j ≥ 1 with A(j) ≤ y (and 1 if there is none), and f(y) the maximum of ⌈z/s(z)⌉ over 1 ≤ z ≤ y. PA proves the condition of Theorem 2(b). Suppose a primitive recursive function bounded the number N of levels by h(k). Then s(N) ≤ log₂ k for large k, so f(N) ≥ 2^(−m)(c − b) with m = ⌈log₂ log₂ k⌉. By the proof of Theorem 3(b) the table satisfies M(⌊k/m⌋), which needs more than h(k) levels for large k.

   So "The border" compares an equivalence over PA on one side with unprovability in a weaker theory on the other side.
   Repair: in §1, §4, §5 and §7 say "for f primitive recursive, and in the second case with a primitive recursive bound for M in n". Keep the wider equivalence over PA as a separate sentence, and say that outside the primitive recursive case the variant can also exceed every primitive recursive function. Theorem 2 needs no change.

2. Place: §1, third bullet ("No argument can succeed … Theorem 5 gives tables"), and §6, "Consequence".
   Problem: Theorem 5 changes a given witness for F((r+1)k). It does not give a table without one. Existence of such witnesses for every k is known only from a large cardinal hypothesis, and existence for one k ≥ 4, r ≥ 1 already needs F(8).
   Repair: add "if F((r+1)k) has a witness" in both places. Nothing else changes: if F is true, the conclusion is as stated.

3. Place: Theorem 1, last sentence, with the convention of §2 that implications are over PA; and Theorem 3(b), "primitive recursive arithmetic does not prove it".
   Problem: if h is a function, the equivalence over PA needs h definable and PA must prove that K/h(K) is unbounded. In Theorem 3(b), φ is arbitrary. The witnessing theorem needs the test of U_φ to be primitive recursive.
   Repair: add "provably in PA" in the first place, and "for primitive recursive φ, for example φ = ⌈ε(c − b)⌉ with ε rational" in the second.

4. Place: §6, "The step that breaks" ("For l = 2 the smallest configuration not excluded is …").
   Problem: "smallest" is not argued. It is also easy to read this as the only kind of two-step failure left. Another kind occurs, in which the reading is taken at the middle mark of g and the tested mark is the end of h. In the classical table of size 1024 take g = 271: 0 → 4 → 9 and h = 115: 0 → 2 → 7. All distances between the marks 0, 2, 4, 7, 9 exceed 1, and (g∗h)(4) = 6 = 7 − 1. So Theorem 6 with r = 1 does not exclude it by the pattern alone.
   Repair: write "one small configuration not excluded", and add that W₂ needs all patterns with l = 2. The last paragraph of §6 and the remark on W₂ in §7 already say the second part.

5. Place: §7, column "status".
   Problem: "elementary" and "see the source" are not among the status words of this repository.
   Repair: for the row "i ≤ b", repeat the status of P from its page. For the row on images y(p), write "draft".

Outside the note: the [page on F](../../principles/f.md), section "Variants", says that W₁ is equivalent to S over PA. The walk note, §4, proves that W₁ is equivalent to S_mix, and leaves S ⇒ S_mix open. The note under review has this right.

## What the result depends on

- The [action facts and the growth bound for G](../../results/f/full-domain-triples/drafts/huge-P-variants.md): growth bound checked by a second reader, in two reports.
- The [block construction, §2](../../results/f/stretched-probes/README.md): draft. I went through this section and found that it holds. This report does not change the status of that file.
- The roots and cuts of the [walk note, §1](../../results/f/compatible-rows/README.md): draft. I checked these facts.
- The [walk criterion](../../results/f/compatible-rows/README.md) and the [marks-only form](../../results/f/strict-overlap/README.md): drafts, used only for the remarks around Theorem 6.
- The [construction of P](../../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md): checked by a second reader, assuming parts of four drafts; its provability in PA is a draft. It is used only to make Theorem 2 unconditional.
