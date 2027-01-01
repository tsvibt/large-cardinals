# Report: The displayed two-row reading occurs with marks as far apart as one likes (reader c, on the repaired text)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [results/f/partial-domain-variants/f-last-levels.md](../../results/f/partial-domain-variants/f-last-levels.md) at commit 12c7dd6a9ba7. The SHA-256 of the note began with a63d33ed7ba2, that of the script with 63d8125aaa21. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6). The repairs are by another instance of the same model
reader: Anthropic Claude (claude-opus-5-6), a fresh instance that wrote neither the note nor the repairs, and opened reports a and b only after it had gone through every proof
other vendor: no. Writer and all three readers are the same model, so they can share blind spots
claim: PA proves: for every r ≥ 1 there is a table with ordinary levels u < a < b < c, any two of them more than r apart, and rows g: a → b → c and h: u → a → c with (g∗h)(a) = c − 1. Also read: the proof of (A3), Lemma 2, Proposition 3, and Proposition 4 in its new form with its example
verdict: holds as written

The verdict is for the theorem, the lemma, the propositions, the example and the proofs. Two remarks outside the proofs needed a word. I made both changes, and they touch no proof.

## Verdict per part

| part | verdict |
|---|---|
| Proposition 4, new form | holds as written |
| "Why only below γ" | holds as written |
| The four-element example | holds as written |
| The remark on larger classical tables after the example | holds with the repair named (finding 1) |
| Proof of (A3) | holds as written |
| Lemma 2 | holds as written |
| Theorem 1, over PA | holds as written |
| §2, the table with 32 elements | holds as written |
| Proposition 3 | holds as written |
| §4, what is concluded from Proposition 4, and the use of rule (E) | holds as written |
| §5 | agrees with the script, which I ran |
| §6 | holds with the repair named (finding 2) |

## Checked

**Proposition 4, line by line.**

- *(7).* If V(i) is ordinary, the third hypothesis gives j_V(κ_i) = κ_{V(i)} < γ. Two numbers with the same minimum with γ, one of them below γ, are equal. So k(κ_i) = κ_{V(i)}. If V(i) = ∞, both are at least γ. The hypothesis is used only at the ordinals κ_i, which is all that it gives.
- *k(j_g(α)) = j_g(j_h(α)).* This is exact, for every α < λ. It comes from applying j_g to a piece of the graph of j_h. The bounded agreement is not used here.
- *The bound on f.* For α < κ_a the embedding j_g fixes α, because κ_a is its critical point. So k(α) = j_g(j_h(α)) ≤ k(κ_a) = κ_{V(a)} < κ_c = j_g(κ_b). Hence j_h(α) < κ_b. This uses V(a) < c, and it is the only place where that is used.
- *Applying j_g to f.* The domain becomes j_g(κ_a) = κ_b. The values lie below κ_c. The function f is an element of V_λ, since it is a subset of κ_a × κ_b. And j_g(f) is the part of k on κ_b, by the definition of k as a union.
- *The end.* All κ_i with i < b lie below κ_b, since the κ_i increase with i. So k(κ_i) < κ_c < γ, and (7) gives V(i) < c. The count uses strict increase of V while it is ordinary, which is (A1).
- *What is not used:* h(u) = a, u < a, and w. The proposition holds for every row h with (g∗h)(a) < c. For r with b − a > r it excludes c − r ≤ (g∗h)(a) < c, as stated. If all embeddings of V_λ are the identity, the proposition is true with nothing to say.

I tried to break it with V = e, with b = a + 1, with h(a) = ∞, and with values of k between the κ_i. None of these gives a counterexample. V = e is the case where k moves no κ_i, and there V(i) = i < c for i < b.

**The example.** I checked the laws and the order of the table with a program. 1 and 3 are at level 0, and 2 is at level 1. Then I went through all 16 products by hand with the two rules in the note. Exact agreement holds for 1∗1, 2∗1 and the products with 4. For 1∗3 both sides fix κ_0 and send κ_1 to at least γ. For 2∗3 both sides send κ_0 to at least γ. The other five have critical point at least γ on both sides. Also j·j sends κ_1 = j(κ_0) to j(j(κ_0)) = γ, and (j·j)·j sends κ_0 to (j·j)(κ_1) = γ. So all three hypotheses hold.

**(A3).** The new root: with s = z∗z, the level of s is z(j) > j. So s fixes level j, and w has level j. Then w∗w = s∗(s∗(s∗s)) = e by distributivity and reflexivity. The action: P fixes levels below j and sends the others to ∞. At i = j − 1 we have δ(x) ≤ i, so x(i) ≥ j. This is where δ(x) < j is used. From there on monotonicity gives ∞. The start P(δ(x)) is δ(x). Nothing is missing. For j = ∞, which Lemma 2 also uses, the statement is trivial because P_∞ = e.

**(A1) and (A2).** The note takes them from a variants note. I proved them again from the definition of a table, so nothing here rests on the status of that note.

**Lemma 2 and Theorem 1.** I went through every line: (1) to (6), the independence of the representative, both cases of distributivity, the order, the levels and the map. Each use of (3) has its hypothesis. The distances are r + 1, r + 1 and r + 2.

**Base theory.** One finite table with a true bounded check, then a construction explicit in r. PA is more than enough.

**Proposition 3.** If V(a + r) < c, then r + 1 different levels lie from V(a) up to c − 1. This contradicts c − r ≤ V(a). Correct.

**§6, the two rows of the example.** The level c − r − 1 is 5_0, and g' sends it to ∞. The mark b = 4_0 is below c − r, and h' sends it to ∞. Correct.

**Computation.** I read and ran the script. It printed what §5 says. A separate program, which is not kept, took only the 32 strings and found:

- the laws, the order with 8 ordinary levels, and (A3) for every one of the 14 roots and every x;
- exactly one pair of rows g: a → b → c, h: u → a → w in T with (g∗h)(a) < c. It is the pair of the note, and it breaks the conclusion of Proposition 4, as §4 says;
- the tables of Lemma 2 on all triples, with other roots than the script uses, for the block lengths (1,1,1,1,1,1,1,1), (1,2,1,2,1,2,1,1), (1,3,1,3,1,3,1,1), (1,1,1,2,1,3,1,1), (1,1,1,1,1,2,3,3) and all 2. The order, the starts, the levels and the map were right each time.

**A control of Proposition 4, and its limit.** In the classical tables of sizes 4 to 128 the conclusion held for all pairs g: a → b → c and h with (g∗h)(a) < c. When b = a + 1 the conclusion says nothing new, since then b − 1 = a. The cases with b − a > 1 are the real test. There are 31, 189 and 889 of them at sizes 32, 64 and 128. In none of them does h have the form u → a → w with u < a. With that form I found no pair with b − a > 1 at any size from 8 to 1024. So the tests in reports a and b, for h of that form, say little. The proof does not need them.

## Not checked

- How the table was found. Nothing rests on it.
- Proposition 8 of the source note, cited for a remark after Theorem 1. I read its statement and part of its proof. It has its own [report](../f-partial-domain/review-c.md).
- That the classical tables come from one embedding. I searched once and opened no source that states it in full, so none is cited. The note says that nothing rests on it, and this is so.
- Whether the questions called open are open in the literature.

## Findings

1. Place: §4, the remark after the small example, on the larger classical tables.
   Problem: small. From 32 elements on, the classical tables are not tables in the sense of §2. In the one with 32 elements, 1∗(1∗(1∗1)) = 16, which is not the identity 32. So they are not examples for Proposition 4 as it is stated.
   Repair: say so. Made.

2. Place: §6, third item, the last sentence.
   Problem: small. The sentence speaks of levels below c − r for both rows. For h: u → a → w the test of V_r is about levels below w − r. So it matches the sentence before it only for w = c.
   Repair: add "with w = c". Made.

## Comparison with reports a and b

I read them after my own pass. Each gap they name is closed in the present text:

| finding | state now |
|---|---|
| a1, b1: the old Proposition 4 was empty | closed. The new hypotheses are met by a table with two ordinary levels, and the proof holds |
| a2: the source of the third iterate | closed. The line before (1) names the definition of the order |
| a3: the source note still lists the question | closed. There is a dated pointer in its §9 |
| b2: the source of (A3) | closed. The header names it, and the proof is in §3 |
| b3: both rows fail the test of V_r | closed. §1 and §6 say so. Finding 2 above makes the question exact |

## What the result depends on

- (A1), (A2) and (A3): proved again for this report.
- Theorem 1 also depends on the finite check of the table in §2, which the script and the separate programs of three readers confirm.
- Proposition 4 is in ZFC and speaks about given embeddings. Theorem 1 does not use it and needs no large cardinal.
