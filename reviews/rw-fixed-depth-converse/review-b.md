# Report: The exact strength of Replay Windows at each fixed depth, and of the single statement (reader b)

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/rw/replay-windows/rw-fixed-depth-converse.md](../../results/rw/replay-windows/rw-fixed-depth-converse.md). The note was not yet committed when it was read: the repository stood at commit 4bddb3eef0e9, and the SHA-256 of the file began with 2318537af298. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), in a separate instance that did not write the note. The other report in this folder was not opened.
other vendor: no. The reader is the same model as the writer, so the two are not independent.
claim: Lemmas 1 and 3, Theorems 2, 4 and 7, and Corollaries of the note. In words: over PA, RW_{2m-1} and RW_{2m} are each equivalent to 1Con(D_m) for each fixed m; D_{m+1} proves RW_{2m}; RW is equivalent to 1Con(Z_2 + PD); ZFC with the operation M_{2m-2}^# on all reals proves RW_{2m}; and a conditional transfer to ZFC with finite chains of that operation.
verdict: holds with repairs named

Theorems 2 and 4, Lemmas 1 and 3, the corollary on strict increase, and Corollaries 5 and 6 hold as written, as far as this reading goes. The one repair that touches a statement is in Theorem 7(a) for m at least 2: the fact (Corr) is used in a setting where the published proof of the cited lemma takes something for granted (finding 1). The other findings are about wording.

## Checked

I read the whole note. I also read sections 1 to 4 of [replay-windows.md](../../results/rw/replay-windows/replay-windows.md), sections 1 and 4 of [rw-one-word-converse.md](../../results/rw/replay-windows/rw-one-word-converse.md), section 5 of [fewer-replay-points.md](../../results/rw/replay-windows/fewer-replay-points.md) and section 4 of [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md).

**Lemma 1.** The quantifier count is right: 2m-2 alternating set quantifiers end with a universal one, and the last existential one goes into the normal form. At even depth the last universal word disappears by equation (1). At m = 1 the prefix is empty.

**Theorem 2, upper half.**

- I followed the three clauses (H1) to (H3) through one round, for both sides and both parities of the index. The residual condition is existential exactly when Keeper writes, for side B after negation.
- Resuming just before any whole word is covered, since (H2) is kept for every recorded prefix.
- A quiet row recorded in round i is tested only on intervals that start at t_i or later, and t_i is beyond its 1s. So (H3) makes all tests succeed, and step 4 is a contradiction.
- No induction for H_d is used when k is a numeral. The maximum needs arithmetical induction only, because (H2) for i = d is arithmetical.

**Theorem 2, lower half.** The sentence R(d,K,N) has fixed complexity. The run is a recursion on numbers from one satisfaction relation, so ACA_0 has it. Comprehension is obtained before Lemma 1 is used inside the cut, from tables that ignore the whole words. So there is no circle.

**Lemma 3.** I checked the order of the bits. B announces n with bit n+1. A's answer is bit n+2 and comes before B's bit n+2, so B's word Y may depend on the answer and A's answer cannot depend on Y. This is the order that the proof needs. Both payoffs stay in the class at m = 1.

**Strict increase.** H_{2m} is an existential set quantifier in front of a Pi^1_{2m} formula. "The strategy wins" is Pi^1_{2m} for side A and Pi^1_{2m-1} for side B. Bounded and unbounded number quantifiers over the history are universal and are absorbed. So Lemma 3 for D_{m+1} gives exactly the induction needed. Part (b) uses Theorem 2 at the odd index 2(m+1)-1 = 2m+1, which is right.

**Theorem 4.**

- *Mirror lemma.* I tried to break it with starts of different sides, with prefixes that come from different bit plays, with i = d, and with i = 0. At each step exactly one of the two next words is Keeper's, so the other start can copy it. The finished rows then contradict each other. The lemma needs only that every recorded prefix lies in a completed play, which the schedule gives.
- *(V0) to (V2).* Each direction uses the mirror lemma at i+1 and the fact that on the losing side every word occurs. Both directions are right.
- *The table of 4.5.* A word with no 1 in the cut stands for the number 0. Its table never reads a 1 beyond the cut, so the default is used at all lengths in the cut, as it should be. Finitely many choices are constant from a common time in the cut on. At most two words are spent for each connective, so the bound d - i >= 2 depth is enough, and the clause leaves d - i' >= 2 depth for the part.
- *Independence of i.* The induction is over all i and all assignments at once. That is needed, and the note does it.
- *The axioms.* Comprehension comes from determinacy for the formula chi, whose depth is included in D. So d is fixed before the run, and there is no circle. The order of players agrees with that of Z_2 + PD.
- *Upper half.* With full comprehension and the scheme of determinacy the payoff with k words is itself an instance, so Lemma 1 is not needed there.

**Corollaries 5 and 6.** Each use of the second incompleteness theorem is for a theory that contains PA and proves the principle. Exchanging the players turns Pi^1_{n+1} into Sigma^1_{n+1}, with n = 2m-2.

**Theorem 7.** (b) is a short formal argument and is right. In (a) I checked compactness (the chains are nested, so one chain of nonstandard length exists), the closure of C, and the induction in step 2. It uses (Corr) upward and downward, and for each level below n+1. In step 3 two further members of the chain are used, and they exist because the length is above every natural number. An arithmetical definition of nonstandard complexity does no harm, since P(a_j) is a model of ZFC inside the model.

**Outside text.** I looked at the HTML copy of Müller, Schindler and Woodin, arXiv 1902.05890, through a reading tool: Definitions 1.15 and 1.16, Lemmas 1.17 to 1.19 with their proofs or sketches, Theorem 2.1 and Corollary 2.2. Corollary 2.2 says what section 5 says. The case n = 0 is credited there to Martin and Harrington. Lemma 1.18(1) is stated for one countable omega_1-iterable premouse with n Woodin cardinals that satisfies ZFC without Power Set, as the note says.

**Small cases.** The note has no script. I wrote a small one for this reading, with two tests, and did not keep it.

- Random formulas in negation normal form of depth at most 2, over numbers 0 to 2 and sets of 3 bits. The value computed by (V0) to (V2) from the table of 4.5 was compared with the truth of the formula, for i = 0 and i = 1 and with one spare word. 1200 comparisons, no difference.
- The game of Lemma 3 with two values of n and one-bit witnesses, for all 16 choices of psi. A always wins, and the winning answers are exactly the truth values.

These test the bookkeeping only. They say nothing about cuts or iterability.

## Not checked

- The published proofs about mice, and the definition of iterability used there. (Strat) and (Up) were read as hypotheses, and I give no opinion on whether they are true.
- Formal proofs in ACA_0 and PA. I checked the list of points that the note gives, and that each induction is arithmetical.
- Priority.

## Findings

1. Place: section 6, (Corr), and its use in Theorem 7(a) for m >= 2.
   Problem: (Corr) is claimed as a theorem of ZFC about one x with its mouse. Lemma 1.18 is indeed stated for one premouse. But its proof is given only as "the proof of Lemma 1.17" with another absoluteness theorem in it. For even n that proof uses uniformization for Pi^1_{n+1}, which it gets from boldface Pi^1_n determinacy, and this from the existence of M_{n-1}^#(z) for *all* reals z. Lemma 1.17 has such a hypothesis for all reals. Lemma 1.18 does not, and S^m_k gives only the members of a finite chain. I expect that one M_n^#(x) gives M_{n-1}^#(z) for every real z, by making z generic over an iterate, but neither the note nor the passage that I read says so. The case m = 1 is not affected.
   Repair: say in Theorem 7(a) that it assumes (Strat) and (Corr), or that it rests on Lemma 1.18(1) exactly as published. Add the sentence above as the point to verify. Or give a reference for the step from one M_n^#(x) to all M_{n-1}^#(z).

2. Place: section 6, "About (Strat)", last sentences.
   Problem: the remark says that a strategy found in P(a_j) cannot be transferred because "sigma wins for A" is Pi^1_{n+2} and (Corr) stops at Sigma^1_{n+1}. Lemma 1.17(1) of the same paper, for even n, gives correctness for Sigma^1_{n+2} (its hypothesis is for all reals). P(x) has the same reals as M_n^#(x), so the transfer of "sigma wins" is then available. What is missing is a different thing: that P(a_j), or a later P(a_i), contains a strategy that it takes to be winning.
   Repair: mention Lemma 1.17(1) and name the existence of the strategy as the gap. Nothing in Theorem 7 uses the remark.

3. Place: section 6, second item of "Where (Up) breaks".
   Problem: the complexity bound for Pi^1_{n+1}-iterability is taken from the proof of Lemma 1.19, which is about odd n. Here n is even. The bound itself is stated there without a restriction on n. For even n one can say more. "There is a countable x-premouse that is Pi^1_{n+1}-iterable and not n-small" is Sigma^1_{n+2}. So by Lemma 1.17(1) it holds inside M_n^#(x). Hence at even n the weaker notion does not pin down the mouse.
   Repair: add the parity, and this consequence. It supports the caution in the note.

4. Place: section 6, last sentence of "About (Strat)", and the definition of Sh_m at m = 1.
   Problem: Theorem 1 of the source note gives strategies recursive in a well-founded blueprint. Here the real y is the theory of the structure M_0^#(x). The passage from one code to the other is not mentioned.
   Repair: one sentence. The blueprint is read off from the theory, since the measure decides which formulas hold of increasing indiscernibles.

5. Place: section 3, last line.
   Problem: "RW_3, RW_4 are equivalent and stronger, and so on" has no hypothesis there. It needs the consistency of the theories D_m.
   Repair: add "if the theories D_m are consistent", as in the summary at the top.

6. Place: section 4, proof from right to left.
   Problem: step 2 of section 2 refers to Lemma 1, which is for a fixed m. With d = k the reader may look for a uniform version.
   Repair: say that the scheme of Z_2 + PD applies directly to the payoff with k words, so Lemma 1 is not used.

## What the result depends on

- [replay-windows.md](../../results/rw/replay-windows/replay-windows.md), sections 1, 2, 3.1 to 3.4 (draft, apart from the two claims named in its header; the claim on equation (3) is checked by a second reader).
- [rw-one-word-converse.md](../../results/rw/replay-windows/rw-one-word-converse.md), section 4 and fact (F): checked by a second reader, the same model as the writer.
- [fewer-replay-points.md](../../results/rw/replay-windows/fewer-replay-points.md), equation (1) and the lemma on normal forms: checked by a second reader, the same model as the writer.
- [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md), the paragraph on arithmetical comprehension in section 4 (checked by a second reader, the same model as the writer). I read this paragraph and it holds with d whole words that the table ignores.
- Published: Müller, Schindler and Woodin, for Corollary 6 and Theorem 7(a).
