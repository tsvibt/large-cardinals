# Report: One whole word, sharps give the determinacy back, and the exact strength of RW_1 (reader c, the repaired text)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [rw-one-word-converse.md](../../results/rw/replay-windows/rw-one-word-converse.md) at commit 73288f3 (SHA-256 beginning 84ddce97378f). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6), for the first text and for the repairs, in separate jobs
reader: Anthropic Claude (claude-opus-5-6), a separate job that wrote no part of the text it read and no earlier report. It read the earlier reports only after forming its own verdict
other vendor: no. The writer and all three readers are the same model, so they can share blind spots
claim: (Theorem 1) ACA_0 proves equivalent: determinacy of Σ¹₁ bit games with set parameters (T_1), the same for games on numbers, "every real has a well-founded blueprint", "every real has a sharp"; winning strategies are recursive in a blueprint for the parameter. (Lemma 2) T_1 has the same arithmetical theorems as the union of ACA_0 + Ch(n). (Theorem 3) PA proves RW_1 ↔ 1Con(T_1). (Theorem 4) PA proves RW_1 ↔ ∀n 1Con(S_n), and T_1 and PA + {1Con(S_n)} have the same Π⁰₂ theorems. (Corollary 5) If T_1 + RW_1 is consistent, PA + RW_1 lies strictly between T_1 and T_1 with Σ¹₃ induction in Π⁰₂ theorems. (Proposition 6) ACA_0 + ∀n Ch(n) proves RW_1 and Con(T_1 + RW_1).
verdict: holds as written

## Verdict for each part

| part | verdict |
|---|---|
| Theorem 1, (iii) to (i) and (ii), and the recursive strategies | holds as written |
| Theorem 1, (i) to (iv), assuming Theorem 3(c) of one-whole-word.md | holds as written |
| Lemma 2; from right to left with the same assumption | holds as written |
| Theorem 3, both directions, assuming sections 3.1 to 3.4 of replay-windows.md | holds as written |
| Theorem 4; the direction from RW_1 and the second sentence assume Theorem 3(c) of one-whole-word.md | holds as written |
| Corollary 5, with the assumptions listed in section 6 of the note | holds as written |
| Proposition 6(a) and (b) | holds as written |
| Proposition 6(c); the last inclusion assumes Theorem 3(c) of one-whole-word.md | holds as written |
| Proposition 7, added to the note by this reader | not read by anyone else; draft |

## Checked

**Blueprints.** Formula (1) and Tarski's clauses hold, also for names that use different indices: dummy variables can be added by (B2). A term at the indices of an m-point order is a term in all of c_0, ..., c_(m-1).

**Theorem 1, sections 2.1 to 2.5.**

- The node u_i has length at most i, so it is settled before B names the ordinal of round i.
- If B has the strategy, the later round on a path gives the smaller ordinal. I checked the direction of the rule.
- If A has it, the ordinal of an old node in q* changes as new nodes appear. Formula (1) is used for each position alone, so this does no harm. All ordinals in q* are below c_m, and 0 is below c_m.
- The tree P of positions that follow the strategy has no branch in M, because a branch would be a play won by B. Only the values of the rank function at the p_i are taken out of M.
- Cases tried: the empty tree, no node seen yet, a play on numbers, a position where B has just left the tree.
- No comprehension beyond arithmetical is used. The order W is given by the play and R.

**Lemma 2.** The index n runs over true numbers and the chain is longer, so a_(n+1) exists. Terms may have nonstandard length, and nothing uses that they do not. Fact 3 is what moves well-orders of C to the big model, and it uses only ZFC in one structure. In fact 4, indiscernibility of h_b follows because the parameters sit below all indices that are moved. The structure need not have the true numbers, and the proof does not say that it does. Only (iii) to (i) of Theorem 1 is used, so there is no circle.

**Theorem 3, from 1-consistency.** I checked H clause by clause through one round: new bit play, resumed play, each side of Keeper, the new start, the cut. Each clause is kept. In the first round no row is tested, and the first cut passes the last 1 of a quiet first row. The k copies use no induction for H, and PA can write the proof for each k.

**Theorem 3, from RW_1.** U contains only true Π⁰_m sentences, so consistency of PA is never used. This matters, since ACA_0 does not prove it. K is above e and is the first bound of the cut, so e lies in the cut. Facts about R, such as "if R(1,K,N) then Keeper has a winning strategy on each board", are themselves true sentences of bounded complexity. I followed sections 3.1 to 3.4 of replay-windows.md at one whole word and found no formula that grows along the run.

**Theorem 4.** In (a) the number n may be a variable of T_1. In (c) the chain has a numeral as length, and a sequence of sharps is a chain by (iv) to (iii) inside ZFC.

**Corollary 5 and Proposition 6.** Bit k of a_i is the bit of a_(i+1) at the code of the sentence "k is in b". Iterating this gives the whole chain from its last member. Ch(n) is Σ¹₃ without a choice principle. Both uses of Gödel's theorem have the right hypothesis. Proposition 6(a) uses only the direction of Lemma 2 that is free of the source note. So the list in section 6 of what would survive without Theorem 3(c) there is right.

**The gaps named before.**

| gap | closed? |
|---|---|
| a1, b1: H without the clause on live rows | yes |
| b2: Lemma 2 used beyond its bound | yes, by the form with D_0 in section 1 |
| a3, b3: "in the negative" | yes |
| b3: the smaller upper bound | yes, Proposition 6, now read |
| a2: Theorem 4(a) without Theorem 3(b) of the source note | yes |
| a4, b4: nonempty orders in (B3) | yes |

## Not checked

- Theorem 3(c) of the source note and the outside theorems under it. I read its proof for what is used here and did not referee it again.
- The textbook facts listed in section 6 of the note. I know them as standard and opened no textbook.
- Manthe's paper. I opened only its abstract page. It agrees with the note that Woodin's conjecture is open. The page references in the note rest on the earlier reports.
- Corollary 9 of fewer-replay-points.md, a draft, which only the remark on RW_2 uses.
- There is no script for this note and I ran none.

## Findings

1. Place: the end of section 2, "Where the sketch was changed".
   Problem: it says that (B3) is used for one order for each play. Case 2.5 also uses finite orders, to see that the answers are numerals. No step depends on the sentence.
   Repair: made in the note.

2. Place: after Proposition 6, "I do not know whether the last inclusion in (c) is proper".
   Problem: no error. The question has an answer by a usual argument: Σ¹₃ induction along a cut-free derivation shows that ACA_0 + "every real has a blueprint" + ∀n Ch(n) is consistent. So the inclusion is proper if E is consistent.
   Repair: added to the note as Proposition 7, with its proof, as a draft. It is my own, so this report does not count as a reading of it.

## What the result depends on

- [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md), Theorems 1(c), 2 and 3(c): checked by a second reader of the same model, assuming the outside results named there.
- [replay-windows.md](../../results/rw/replay-windows/replay-windows.md), sections 3.1 to 3.4: read as part of the claim on all fixed depths, which is checked by a second reader.
