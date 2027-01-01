# Report: The displayed two-row reading occurs with marks as far apart as one likes (reader a)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [results/f/partial-domain-variants/f-last-levels.md](../../results/f/partial-domain-variants/f-last-levels.md), read in the working copy at commit 046c8415089c. The SHA-256 of the note began with a892ff6dcf4a, that of the script with 63d8125aaa21. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that did not write the note and did not see another report on it
other vendor: no. Writer and reader are the same model, so they can share blind spots
claim: PA proves: for every r ≥ 1 there is a table with ordinary levels u < a < b < c, any two of them more than r apart, and rows g: a → b → c and h: u → a → c with (g∗h)(a) = c − 1. Also read: Lemma 2, Propositions 3 and 4
verdict: holds with repairs named

The repair concerns Proposition 4 and the sentences that lean on it. The claim itself, Theorem 1, needs no repair and does not use Proposition 4.

## Verdict per part

| part | verdict |
|---|---|
| Theorem 1, over PA | holds as written |
| §2, the table with 32 elements | holds as written |
| Lemma 2 | holds as written |
| Proposition 3 | holds as written |
| Proposition 4 | true as stated, but no table with an ordinary level satisfies its hypotheses. Holds in a useful form with the repair of finding 1 |
| §4, what is concluded from Proposition 4 | holds once finding 1 is repaired |
| §5 and §6 | agree with the script and with what is proved |

## Checked

**The facts used.** I proved (A1) to (A3) again from the definition of a table. In particular, a root exists at each ordinary level j. If y is at level j and s = y∗y is ordinary, then s∗y is at level j and sends j to s(y(j)) > y(j). Repeating this reaches ∞. For (A3), the output of P_j∗x at level j − 1 is either below j or ∞. It is above j − 1 when δ(x) < j, so it is ∞, and so are the outputs from j on. So Theorem 1 does not rest on a draft through these facts.

**Theorem 1 from Lemma 2.** The condition on the M_i is needed only at 1, 3, 5, whose images are 3 and 5. The distances are r + 1, r + 1 and r + 2. The blocks at 1, 3, 5 lie between neighboring marks, and 6_0 is directly below 7_0. There is no slip in the quantifiers: one fixed table T serves every r.

**Lemma 2, step by step.**

- *Labels.* (4) holds in both cases, δ(x) < j(t) and δ(x) ≥ j(t), also for j(t) = ∞. So start and action do not depend on the representative. The product is computed from the stored first components, so nothing more is needed for it to be well defined.
- *(5) and (6).* Checked for X or Y equal to 1, for a product equal to 1, and for values cut off by either cap. The equivalence "ŷ(q) < s iff x̂ŷ(q) < x̂(s)" uses strict increase in one direction and monotonicity in the other. Strict increase is available because x̂ŷ(q) is ordinary there.
- *Left distributivity.* The start of both sides is X(Y(σZ)). When it is ordinary, the cases are X∗Y ≠ 1 and X∗Y = 1, and there are no others. Each use of (3) has its hypothesis: x(k) ≥ j, v₁(l) ≥ j, j ≤ j(m₂), and j ≤ δ(v).
- *Order and levels.* The order relation is exactly comparison of starts, also when X = 1 or Y = 1. Each t in Λ is a start.
- *The map x ↦ x'.* It respects products also when x∗y = e.
- *No circle.* (5) is proved before (6), and both before distributivity. The order is read off at the end.

**Base theory.** T is one explicit finite table, so its check is a true bounded statement and PA proves it. T' is defined from T and r by an explicit finite construction, and each step above is a bounded statement about coded finite sets. No induction on r and no choice is used. PA is more than enough.

**Proposition 3.** Correct. It uses only that V = g∗h is strictly increasing while finite.

**Proposition 4.** Each step of the proof follows from the hypotheses. The hypotheses are the problem: see finding 1.

**Computation.** I read [f-last-levels.py](../../results/f/partial-domain-variants/f-last-levels.py) and ran it. It printed what §5 reports, in about 4.5 seconds. I also wrote a separate program, which is not kept. It takes only the 32 strings from the script and reads off the levels from the order relation.

- The laws, the order and the actions of g, h and g∗h in the table of §2 are as stated.
- For r = 1, 2, 3 the enlarged tables (114, 148 and 182 elements) satisfy the laws on **all** triples, with roots chosen at random. For r = 3 the note's script had tested random triples only. The configuration and the distances are as claimed.
- Lemma 2 with unequal block lengths: three choices on T and random or chosen lengths on the classical tables of sizes 2, 4, 8 and 16. All triples, the order, the levels and the formula for x' were right. Lengths that violate the condition on the M_i were rejected, and a deliberately changed table entry was caught.
- In the classical tables of sizes 8 to 512, all pairs with g: a → b → c and (g∗h)(a) < c satisfy (g∗h)(b − 1) < c and c − (g∗h)(a) ≥ b − a. This is the conclusion of Proposition 4. At size 512 there are 97,337 such pairs.

## Not checked

- How the table was found. Nothing rests on it.
- Proposition 8 of the source note, which is cited for the remark that w = c is the only form with at most four marks. I read it but did not check it again. It has its own [report](../f-partial-domain/review-c.md).
- That the classical tables arise from embeddings modulo an ordinal, which finding 1 mentions. This is standard work of Laver. I took it on trust and did not look it up.

## Findings

1. Place: §4, Proposition 4, first hypothesis ("j_{x∗y} is j_x applied to j_y") together with "j_e is the identity". Then also the sentences "So Theorem 1 needs tables of another kind" and "The table of §2 has no description as in Proposition 4", and the last sentence of §1.
   Problem: no table with an ordinary level has such a description, so the proposition says nothing. Take a root P at an ordinary level, so P∗P = e. Put k = j_P and κ = crit(k). By the hypotheses k(k) = j_{P∗P} = j_e is the identity. But k(κ) > κ, so by elementarity k(k) sends k(κ) to k(k(κ)) > k(κ). This is a contradiction. In finite tables that come from embeddings, the product agrees with application only below an ordinal. This leaves Theorem 1, Lemma 2 and Proposition 3 untouched.
   Repair: weaken the first hypothesis to agreement below γ, with γ < λ: for all x, y in T and all α < γ,
   min(γ, j_{x∗y}(α)) = min(γ, j_x(j_y)(α)).
   Keep the other two. The proof then works with W = j_g(j_h) in place of j_V. Since V(a) < c, W(κ_a) = j_V(κ_a) = κ_{V(a)} < κ_c. For α < κ_a this gives j_g(j_h(α)) = W(j_g(α)) = W(α) < κ_c = j_g(κ_b), so j_h(α) < κ_b. Apply j_g to f = j_h restricted to κ_a, as in the note. So W(κ_i) < κ_c < γ for i < b, hence j_V(κ_i) = W(κ_i) < κ_c, and V(i) < c. The count at the end is unchanged. With this version the sentences named above are right as they stand, and the classical tables built from an embedding are examples.

2. Place: §3, proof of Lemma 2, the line "From (A1) and (A2)" before item (1).
   Problem: small. That the third iterate of x̂ sends everything from δ(x)_0 on to ∞ does not come from (A1) or (A2). It is the definition of the order of a table.
   Repair: say "from (A1), (A2) and the definition of the order".

3. Place: source note, §6 ("Smallest open sub-question" and the text before it) and §9, fifth item.
   Problem: not an error of this note. The source note still lists as not shown whether the displayed configuration is possible with marks more than r apart. Theorem 1 answers this.
   Repair: a dated pointer there to this note, by the writer's side.

## What the result depends on

- Facts (A1) to (A3) of [the source note, §2](../../results/f/partial-domain-variants/README.md#2-definitions): proved again for this report.
- Theorem 1 also depends on the finite check of the table in §2, which two separate programs confirm.
- It does not depend on the block construction of the [stretched probes note](../../results/f/stretched-probes/README.md), a draft.
- No large cardinal assumption enters Theorem 1. Proposition 4 is about embeddings and is not used for it.
