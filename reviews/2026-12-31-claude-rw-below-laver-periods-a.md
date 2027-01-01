# Report: RW equals its registration form over PA, and lies strictly below LT

Written by Claude (claude-opus-5-6) on 2026-12-31 from [replay-windows-audit.md](../results/rw/replay-windows/replay-windows-audit.md), sections 1, 2 and 5, at commit 82e4558c5b5e. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), report a of two; I have not seen the other report
other vendor: yes
claim: (1) PA proves RW ↔ Q, for each fixed number d of whole-word moves and for the single sentences with d = k. (2) PA proves LT → RW. (3) If ZFC with infinitely many Woodin cardinals is consistent, PA does not prove RW → LT.
verdict: holds as written

The verdict on (2) and (3) takes two outside theorems on trust: Theorem A of Hu's preprint, and the Martin–Steel theorem inside the upper bound for RW. Part (1) uses neither. I found no error and no gap. Four minor points stand.

## The claim as I understood it

**The games.** In RW there is one fixed causal table F with a start word as an extra input. Each output becomes a new start, and Keeper must at once commit to a side and a bit strategy for it. In Q there are no start words. Instead, Challenger brings any new causal table at the beginning of each round, after seeing everything so far, and Keeper commits to a side and a bit strategy for that table. Replays from saved word boundaries, the common cuts, and the exemption of a new row in its birth round are the same in both. Each sentence says: for every k ≥ 1 there is N > k such that Keeper wins on every board.

**Part 1** says that these sentences are equivalent, provably in PA. The sizes N need not agree. From RW to Q the proof uses RW at a larger budget K and keeps its N. It passes through a third sentence U: one explicit table for each size, with only the seed and its direct outputs allowed as starts.

**Parts 2 and 3.** Write W_ω for ZFC with infinitely many Woodin cardinals. Write T_H for ZFC with a separate axiom "there is an n-huge cardinal" for each standard n ≥ 1. LT says that the first-row periods of the Laver tables are unbounded. By Hu, PA proves that LT is equivalent to uniform Π⁰₂ reflection for T_H. The audit shows that T_H proves RW and Con(W_ω). So PA + LT proves both. If PA also proved RW → LT, then W_ω, which proves RW, would prove LT and hence its own consistency.

## Checked

**Q gives RW (2.1).** At the start of round j the Q side has registered the sections of F at the seed and at the outputs of rounds 1 to j − 1. These are exactly the starts available in RW. RW asks for the new designation before the cut, and Q asks for it after. This does no harm: the cut is Keeper's own move, and no move of Challenger lies between. The designation after the last round is never used. The values of k, d and N are unchanged. RW gives U by restriction.

**The seed (2.2).** From time 2 on, every seed row has a 1 at each even time. Rounds 2 and 3 inspect two neighbouring nonempty intervals, which together contain an even time. So B is impossible at the seed when K ≥ 3. With A at the seed, Challenger writes y, and so controls every odd position of the output. This yields every start with ones at the even positions. In particular its second bit is 1, as both other branches need.

**The jump (2.3).**

- Side B. The two x-words agree up to c, so B's reply y up to c is the same, and so is i. The two rows are complementary from p on. Both are inspected in round 4, at times after p.
- Side A, h(0) = 0. The row is 0 from the mark on. It is born in round 2 and fails in round 3. The cut after round 2 is at least T + 2 ≥ p, as needed.
- Side A, first zero at i > 0. An interval that meets both live rows has a time at least i − 1 and a time at most i − 1, so it contains i − 1. Rounds 4 and 5 both need this, and they are disjoint.
- Hence h is all ones. Playing 2^c − 1 forces the round 3 cut to be at least 2^c − 1 ≥ 2^T − 1.
- The bound on the slot positions is exact: the largest position for length n is 2^{(D+2)n+2} − 1. At T = 8 and D = 8 the inequality needed is 82 ≤ 255, and it persists for larger T.

**The simulation (2.4).** I followed the two timelines. Let b_j be the cut after the second physical round of block j, and e_j the cut at the end of that block. The jumps give e_j ≥ L_D(b_j).

- *Live row, window (b_{j−1}, b_j].* The first physical round of block j gives a hit at some time t with e_{j−1} < t < b_j. Every slot of length at most b_{j−1} lies at or before e_{j−1}. So the slot at t has length n with b_{j−1} < n ≤ t < b_j, and the target row has a 1 at n.
- *Quiet row, same window.* A target 1 at n would be written at a physical time t with b_{j−1} < n ≤ t ≤ e_j. The physical row was born in an earlier block, in the round that ended at some b_i ≤ b_{j−1}. So every time in (b_{j−1}, e_j] has been inspected, and the 1 would be a physical hit. This uses the two jumps that come after the target cut. That is allowed, because Keeper's winning continuation exists.
- The budget 12k covers the last block. In the first block no earlier target row exists. D ≤ K ≤ T holds at every jump. Extra whole-word moves come after the real ones, so the alternation and the saved boundaries agree.
- *The diagonal.* From U at k' = 12k with D = 12k one gets Q with k rounds and d = k. No quantifier changes place. N is chosen for 12k before any table appears.

**Base theory of part 1.** For given k, d and N all objects are finite and coded by numbers. The cases are finite searches, and the simulation is an induction on the number of target rounds. Nothing outside PA is used, and d may be nonstandard.

**Hu's theorem.** I looked up version 1 of the preprint. Theorem A says that PA proves LT equivalent to uniform Σ⁰₁ reflection and to uniform Π⁰₂ reflection for T_H. Its T_H has one axiom for each n ≥ 1 (Definition 14.1, by normal ultrafilters, with the measure of order n giving the usual embedding with closure under sequences of length κ_n). This is the form the audit uses. RW is Π⁰₂ because its matrix is primitive recursive, and Con(W_ω) is Π⁰₁.

**From a huge cardinal to W_ω (section 5).** Let j : V → M have critical point κ, let λ = j(κ), and let M be closed under sequences of length λ.

- λ is inaccessible in M, and by closure also in V. So V_λ is a model of ZFC.
- For each γ < λ with γ ≥ κ, the set j″γ belongs to M. It gives a normal fine measure on P_κ(γ), and this measure lies in V_λ. So V_λ satisfies that κ is supercompact.
- A supercompact cardinal is a limit of Woodin cardinals. I proved this again. Take i : V → N with critical point κ and N closed under sequences of length 2^κ. The restriction of i to P(κ) is in N. So N contains the extender derived from it, of length i(κ), and sees that κ is superstrong. Hence superstrong cardinals are unbounded below κ, and each superstrong cardinal is Woodin. A search summary gives the statement as Exercise 34.1 in the Jech chapter that the audit cites. The chapter itself did not load.
- So V_λ is a set model of W_ω. T_H therefore proves Con(W_ω). It also proves RW, because RW holds in V_λ by the upper bound, and V_λ has the true natural numbers.

**The last step.** PA knows that T_H proves RW and Con(W_ω), since these are two actual proofs. Reflection for these two sentences gives PA + LT ⊢ RW ∧ Con(W_ω). If PA ⊢ RW → LT, then W_ω proves RW, hence LT, hence Con(W_ω). Gödel's second theorem excludes this when W_ω is consistent. The lower bound for RW is not used, as the audit says.

**Small cases.** A short program of my own, in exact arithmetic:

- the explicit table of 2.2 produces every requested start at N = 10, whatever x and the tail are;
- with c = 2, all 16 answer tables h, side B for every i, all cut sequences and N from 7 to 12 agree with the case analysis of 2.3 (9,240 cases);
- for 300 random causal tables at N = 2048, with 0 to 2 physical tail words and ignored extra tracks, every physical hit and miss transfers to the target row as 2.4 says (1,859 windows).

These runs test the local steps, not whole strategies. Winning boards of the needed size are far too large to build.

## Not checked

- The proof of Hu's Theorem A. It is a recent preprint, and its author states that AI systems generated the draft and the Lean development. I read its statement, its conventions and sections 14, 17 and 18, not the whole proof.
- The Martin–Steel theorem. I read the upper proof in section 2 of [replay-windows.md](../results/rw/replay-windows/replay-windows.md) and saw no problem. For its full check I rely on the [summary of two reports](2026-12-31-claude-rw-upper-woodin-summary.md), which I read for that purpose.
- Sections 3, 4 and 6 of the audit. The claim does not depend on them. The comparison of schemes and every lower bound for RW are outside this report.
- The Lean proof. I read the definitions in [Game.lean](../lean/replay-windows/Replay/Game.lean) and the file [Simulation.lean](../lean/replay-windows/Replay/Simulation.lean) down to `replay_equiv`. They match the words, and `RW ↔ Q` there is about the ordinary numbers only. I ran no build and did not read the files it imports.

## Findings

Errors: none. Gaps: none. Minor: four.

1. Place: section 2.4, last paragraph, "All operations are finite searches, padding and bounded simulations formalizable in PA".
   Problem: minor. The statement inside PA is the part that Lean does not cover, and it gets one sentence. The induction is not named.
   Repair: state the invariant. After j blocks the target history is the image of the physical one, the cuts satisfy e_j ≥ L_D(b_j), and the physical position is winning with K − 12j rounds left. Then say that the induction is on j.
2. Place: section 2.4, step 1, "whose address fits".
   Problem: minor. The reader must see that no needed slot falls outside the word.
   Repair: add that every slot of length at most b_j lies at or before e_j ≤ N.
3. Place: section 5, "Thus T_H can use this transitive rank to prove both".
   Problem: minor. Two facts are left to the reader: that RW passes from V_λ to the universe because V_λ has the same natural numbers, and that PA verifies "T_H proves RW" because this is one fixed proof.
   Repair: one sentence for each.
4. Place: section 5, the citation of Jech, chapter 34.
   Problem: minor. The cited statement appears to be an exercise (34.1), so the reader finds no proof there.
   Repair: name the exercise, or give the short argument through superstrong cardinals above.

One remark outside the argument. The principle page says that the newer Steel guide still lists strictness below LT as open. I see no mathematical conflict. The argument here is on paper and conditional on Hu, and nothing in Lean covers it.

## What the result depends on

- The upper bound W_ω ⊢ RW, [replay-windows.md](../results/rw/replay-windows/replay-windows.md), section 2: checked by a second reader, assuming the published Martin–Steel theorem. Needed for (2) and (3).
- Hu, *Classical Laver tables and the Wholeness Axiom*, version 1, Theorem A: a preprint, draft in this repository. Needed for (2) and (3).
- The explicit table in section 3.1 of the same draft. The audit restates it in full in 2.2, so nothing else from that section is used.
- Part (1) depends on no other result.

## Confidence

About 97 percent for part (1), helped by the separate Lean proof of the same equivalence over the ordinary numbers. About 97 percent that (2) and (3) follow from the two cited theorems. Without that condition my confidence in (2) and (3) is that in Hu's preprint, which I cannot judge here.

What would change it: an error in Hu's direction from LT to reflection, which would remove the support for both (2) and (3); an error in the upper bound for RW; or a mismatch between the order of moves in RW and in Q that I read wrongly.

No status was changed. The task for this report excluded that.
