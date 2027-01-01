# Report: The displayed two-row reading occurs with marks as far apart as one likes (reader b)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [results/f/partial-domain-variants/f-last-levels.md](../../results/f/partial-domain-variants/f-last-levels.md), not yet committed when read (the repository was at commit 046c8415089c). The SHA-256 of the note began with a892ff6dcf4a, that of its script with 63d8125aaa21. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that did not write the note and did not look at another report on it
other vendor: no. Writer and reader are the same model, so they can share blind spots
claim: PA proves: for every r ≥ 1 there is a table with ordinary levels u < a < b < c, any two of them more than r apart, and rows g: a → b → c and h: u → a → c with (g∗h)(a) = c − 1. Also read: Lemma 2 and Propositions 3 and 4.
verdict: holds with repairs named

## Verdict per part

| part | verdict |
|---|---|
| Theorem 1 | holds as written |
| Lemma 2 | holds as written |
| Proposition 3 | holds as written |
| Proposition 4 | true as stated, but only because its hypotheses fail for every table with more than one element. It needs the repair in finding 1 |
| §1 and §4, what is said about embeddings | rests on Proposition 4, so it needs the same repair |

## Checked

**Definitions.** The table, level and row conventions are those of §2 of the source note. The displayed configuration is the one in its §6, with w = c allowed there. Proposition 8 there says what the note says it says.

**The table of §2.** I read the script, ran it, and got the output printed in §5. Then I wrote a second program that takes only the 32 strings from the script. It computes the levels from the relation x∗(x∗(x∗y)) = e alone. It confirms:

- the identity laws, distributivity on all 32768 triples, and that the relation is a total preorder with 8 ordinary classes and e alone on top;
- the three action tables and the list of levels reached from each level;
- (A1) for every element;
- (A3) for every root at every level, in the form used in the proof of Lemma 2. So Theorem 1 does not depend on the source of (A3).

**Lemma 2.** I went through every line by hand.

- (1) to (4), with the cases t = 0_0, t = ∞, x = e and j = ∞.
- The product does not depend on the representative. 1 is the only label with start ∞.
- (5) and (6), in the cases product = 1 and product ≠ 1.
- Distributivity: the left side, and the right side for X∗Y = 1 and for X∗Y ≠ 1. Each use of (3) has its hypothesis δ(q) ≥ j.
- The order, the statement that the levels are exactly Λ, and the map x ↦ x'.

I found no gap. My program also builds the enlarged table as its own multiplication table and checks distributivity on all triples, the order on all pairs, x'∗y' = (x∗y)' on all pairs, and the configuration:

| block sizes at levels 0, …, 7 | elements | ordinary levels | triples | marks u, a, b, c | (g∗h)(a) |
|---|---|---|---|---|---|
| all 1 | 114 | 8 | 1481544 | 0, 2, 4, 7 | 6 |
| 1,2,1,2,1,2,1,1, with other roots | 148 | 11 | 3241792 | 0, 3, 6, 10 | 9 |
| 1,3,1,3,1,3,1,1 | 182 | 14 | 6028568 | 0, 4, 8, 13 | 12 |
| 1,5,1,5,1,5,1,1 | 250 | 20 | 15625000 | 0, 6, 12, 19 | 18 |
| 1,1,1,2,1,4,1,1 | 184 | 12 | 6229504 | 0, 2, 5, 11 | 10 |
| 1,2,2,2,2,3,2,3 | 277 | 17 | 21253933 | 0, 3, 7, 14 | 12 |
| all 2 | 227 | 16 | 11697083 | 0, 4, 8, 14 | 12 |

The third row covers in full the case M = 3, which the note's script only samples. In the last two rows the block at level 6 has length 2, so the value is c − 2, as the lemma predicts.

**Theorem 1 from Lemma 2.** With blocks of length r at 1, 3, 5 the marks are at 0, r + 1, 2r + 2 and 3r + 4. The condition on the M_i holds, because 1, 3, 5 are sent only to each other. The value is at 3r + 3 = c − 1.

**Base theory.** One fixed finite table, then a construction explicit in r, with a proof that uses only case distinctions on finite sets. PA is more than enough.

**Proposition 3.** Correct. It uses (A1) for V, whose start is g(u) = u < a.

**Proposition 4.** See finding 1. With the repair named there the proof goes through line by line. As a control I tested its conclusion in the classical tables of sizes 2^3 to 2^10. For all rows g: a → b → c and h: u → a → w with (g∗h)(a) < c (16110 pairs at size 2^10) we have (g∗h)(b − 1) < c, without exception.

## Not checked

- The search that found the table, and the larger table with 63 elements mentioned in §5. Nothing rests on them.
- The theorems of the source note. I read only its §§2 and 6 and the proof of Proposition 8.
- Whether the repaired hypotheses of Proposition 4 hold for the classical tables. This is a known theorem of Laver, assuming a nontrivial elementary embedding from V_λ to V_λ. I did not look it up for this report.
- That the open sub-question at the end of §4 is open.

## Findings

1. Place: §4, Proposition 4, first and second hypotheses.
   Problem: The hypotheses hold only for the table {e}. In any table x∗(x∗(x∗x)) = e for every x. By the first hypothesis the embedding of this product is j_x applied three times to j_x. Its critical point is j_x(j_x(j_x(κ_{δ(x)}))), which is an ordinal below λ if x ≠ e. By the second hypothesis it is the identity, which has no critical point. So no table with a row satisfies the hypotheses, and the proposition says nothing. The sentences "the configuration is impossible in tables whose rows come from elementary embeddings" (§1), "the table of §2 has no description as in Proposition 4" and "the rule holds for embeddings" (§4) then have no support with content. The cause is that finite tables come from embeddings only up to a bound γ.
   Repair: Ask for agreement below γ only. Write j_x·j_y for j_x applied to j_y. Replace the first hypothesis by: for all x, y and every ordinary level i, min(γ, j_{x∗y}(κ_i)) = min(γ, (j_x·j_y)(κ_i)). Keep the other hypotheses. In the proof put k = j_g·j_h in place of j_V. By the new hypothesis, k(κ_i) = κ_{V(i)} if V(i) is ordinary, and k(κ_i) ≥ γ otherwise. For α < κ_a we have k(α) = k(j_g(α)) = j_g(j_h(α)) exactly, and k(α) ≤ k(κ_a) = κ_{V(a)} < κ_c. So j_h(α) < κ_b. With f = j_h restricted to κ_a, j_g(f) is k restricted to κ_b and has its values below κ_c. So k(κ_i) < κ_c < γ for i < b, and V(i) is ordinary and below c. The last sentence of the proof is unchanged. The sentences in §1 and §4 are then justified.

2. Place: header, "Depends on".
   Problem: The header says that (A1) to (A3) rest on the action facts in §3 of the variants note. That section does not prove (A3) or the existence of a root at every level. The source note refers for this to [§1 of the walk note](../../results/f/compatible-rows/README.md#1-the-questions), which is a draft.
   Repair: Add that reference with its status. The short proof there is right. For existence, take w = L³_{z∗z}(z), with L_x for left multiplication by x. Then w has the level of z, and w∗w = L³_{z∗z}(z∗z) = e. For the action, use (A2) below j. At the predecessor of j the output is already ∞, so it is ∞ from there on. For the one table that Theorem 1 uses, (A3) is also a finite check, which I made. The note could add it to its script.

3. Place: §1, the paragraph after Theorem 1, and §6, second item.
   Problem: A reader may think that g or h could be rows chosen by V_r. In this example neither could, if there were a mark d > c. In the enlarged table g' sends the whole block of level 5 to ∞, and its lowest level 5_0 is c − r − 1. This is one level below the exempt part, so g' fails the test of V_r. The row h' sends b = 4_0 to ∞ and fails as well. So the example shows that the laws and distances allow the configuration. It does not show that the configuration can occur between two rows that pass the test of V_r themselves. The words "or the tests" in §1 allow for this, but it is nowhere said.
   Repair: Add one sentence to §6 that says so. It is a natural next question whether the configuration can occur with both rows passing their own test for some d > c.

## What the result depends on

- (A1) and (A2): [action facts, §3](../../results/f/full-domain-triples/drafts/huge-P-variants.md#3-basic-action-facts). Short, and I rechecked the argument.
- (A3) and the roots: see finding 2. Draft, rechecked here.
- Proposition 8 of [Between P and F](../../results/f/partial-domain-variants/README.md), checked by a second reader. It is used only for the remark after Theorem 1, not in a proof.
