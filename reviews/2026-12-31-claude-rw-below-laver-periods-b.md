# Report: RW equals its registration form over PA, and lies strictly below LT

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/rw/replay-windows/replay-windows-audit.md`, sections 1, 2 and 5, at commit 82e4558c5b5e. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not named in the source)
reader: Claude (claude-opus-5-6)
other vendor: yes. The reader took no part in the work and has not seen the other report on this claim
claim: PA proves RW ↔ Q. PA proves LT → RW, by Hu's Theorem A. If ZFC with infinitely many Woodin cardinals is consistent, PA does not prove RW → LT
verdict: holds as written

The last two parts of the claim rest on Hu's Theorem A (a preprint) and on the published Martin–Steel theorem. The verdict takes both on trust.

## The claim in my own words

**The two games.** In RW one public causal table F is fixed. Every output word becomes a new start, and Keeper permanently picks a side and a bit strategy at each start. In Q there are no starts. At the beginning of each round Challenger registers any causal table, having seen the whole history, and Keeper picks a side and a bit strategy for it. Saved plays, labels and the common inspection schedule are the same. Each sentence says: for every k there is an N > k such that Keeper wins k rounds against every opponent. The number d of whole-word moves equals k in the single sentences.

**Part 1.** PA proves RW_d ↔ Q_d for every d, and also RW ↔ Q for the single sentences with d = k. The proof goes Q → RW → U → Q. Here U is RW restricted to one explicit table and to starts issued by the seed.

**Part 2.** PA proves LT → RW.

**Part 3.** Let W_ω be ZFC with infinitely many Woodin cardinals. If W_ω is consistent, PA does not prove RW → LT. "Strictly below" means exactly this non-provability. It does not say that LT is false or that RW is true.

## Checked

**Q → RW → U (2.1).** Holds, with the same N.

- The point to watch is the order of moves. RW asks for the designation of a new start at its birth, before the cut of that round is announced. Q asks for it at the start of the next round, after the cut. Keeper makes both choices, and no opposing move lies between them. So Keeper can compute the cut first and then the designation.
- At round j, RW offers j starts and Q offers j registrations, and they match. The last start is never used.

**The explicit operation (2.2).** It is causal in every branch. At the seed, side B fails: two consecutive nonempty inspection intervals after time 1 contain an even time, and the first row has a 1 there. So A is forced, and Challenger controls every odd position of the issued start through y.

**The five-round jump (2.3).** I rechecked each case, including the order of birth rounds and inspections.

- The mark p ≤ T + 2 is below the cut by the end of the second round. It fits below N because five cuts remain.
- Side B: the two x-words get the same replies y_1 to y_c. The rows are complementary after p, and both are inspected in round 4.
- Side A, first wrong answer at i > 0: the interval of round 4 and the interval of round 5 would both contain i − 1, but they are disjoint.
- Side A, all answers 1: the round 3 interval reaches 2^c − 1, which is at least 2^T − 1.
- These are different continuations against one winning strategy. So they only restrict the stored bit strategy, as the text says.

**Two jumps cover all slots (2.3).** The bound L_D(T) is right, and the numerical inequality holds from T = 8. The condition D ≤ T holds because the physical clock starts at K, and K ≥ D and K ≥ 8.

**The twelve-round simulation (2.4).** The round count is right: one round to issue, one to play, ten for two jumps, and 12k ≤ K.

- Live rows: the first round of a later block starts after all slots of length up to b_{j−1}. So its hit has slot length n > b_{j−1}, and n is at most the physical time of the hit, which is below b_j.
- Quiet rows: each row has been inspected without interruption since the cut that ended its birth round. The jumps in the same block bring all slots of length up to b_j under inspection. The last block needs its ten jump rounds for this reason, and it has them.
- Extra tail moves come after the first d, so the alternation of sides and the saved boundaries agree. This covers the case d = k with D = K = 12k.
- d = 0, k = 1, and replays of an older registration cause no problem.

**PA as the base.** All objects are finite and coded: tables, strategy trees, histories. "Keeper wins" is a bounded minimax predicate. The steps use least-number arguments on finite functions and induction on rounds for such predicates. Nothing uses standardness of k or d. So the uniform sentence, and nonstandard k in a model of PA, are covered.

**LT → RW (5).** The steps are as follows.

1. Hu's Theorem A was looked up in the preprint. It states, over PA, that LT is equivalent to uniform arithmetic Σ⁰₁ reflection and to uniform arithmetic Π⁰₂ reflection, for T_H = ZFC plus one axiom for each n ≥ 1 saying that an n-huge cardinal exists. Its statement of LT is the one on our page. This is what the audit uses.
2. Let j : V → M witness that κ is huge, with λ = j(κ). Closure of M under λ-sequences makes λ inaccessible in V. The normal measures derived from j for degrees below λ lie in V_λ. So V_λ is a transitive model of ZFC in which κ is supercompact.
3. V_λ has infinitely many Woodin cardinals. The audit cites Jech for "a supercompact is a limit of Woodins". I did not open Jech. I checked the conclusion by another route, given below.
4. So T_H proves that some transitive set satisfies W_ω. Hence T_H proves Con(W_ω). It also proves RW, because W_ω proves RW and arithmetic is absolute to V_λ.
5. RW is Π⁰₂ and Con(W_ω) is Π⁰₁. Reflection gives both from LT, over PA.

**Direct route for step 3.** V_λ ⊆ M, so κ is superstrong. Let A ⊆ V_κ. For each γ with κ < γ < λ the extender of length above γ derived from j lies in V_λ, hence in M. It shows in M that κ is γ-strong for j(A), because j(A) ∩ V_κ = A. By elementarity some α < κ is γ-strong for A at every γ < κ. So κ is Woodin. That fact is visible in V_{κ+1} ⊆ M, and κ < j(κ), so Woodin cardinals are unbounded below κ.

**RW does not give LT (5).** Suppose PA proves RW → LT. W_ω proves RW and extends PA, so it proves LT, and then Con(W_ω). By Gödel's second theorem W_ω is inconsistent. This uses a formal derivation of RW in W_ω, not only the truth of RW in some model. It does not use the draft lower bound for RW.

**The upper proof used here.** I read section 2 of `replay-windows.md`, because both directions of part 2 and part 3 need "W_ω proves RW". The compactness step holds: failure sets are clopen, nested and nonempty before a Challenger move, and every extension of a bad position is bad before a Keeper move. The ZFC form handles all d at once by recursion on the tail, with projective determinacy as one sentence about sets of reals.

**Small computations of my own.** A fresh implementation of the operation in 2.2 was used.

- Reading a requested table back through an issued start was correct at all 77,940 output bits tested. The cases had D from 0 to 3, some with ignored extra tracks.
- For c = 2 and c = 4, all positions of the first wrong answer and all choices of four cuts up to 2^c + 8 were run: 83,415 cases, no violation of the jump lemma. This is the side A case only.
- The transfer of live hits held at 13,860 random hits with D = 0.
- The inequality before "since" in 2.3 was checked for 8 ≤ T < 400.

These are local checks. They do not test a full contest.

## Not checked

- The proof of Hu's Theorem A. Only its statement and the definitions around it were read. It is a preprint.
- The proof of the Martin–Steel theorem.
- Jech, chapter 34. The step that cites it was proved another way above.
- Sections 3, 4 and 6 of the audit. They were read but not checked, and this claim does not use them.
- Lean. I saw the statements `Replay.fixed_equiv` and `Replay.replay_equiv` in `lean/replay-windows/Replay/Simulation.lean`. I ran no build, and did not compare the Lean definitions with the words. The paper proof above does not rely on them.
- No earlier report on RW was read.

## Findings

No error and no gap. Three minor points.

1. Place: 2.1, "Easy directions". Grade: minor.
   Problem: RW requires a designation before the cut of the same round is announced, while Q gives it afterwards. The text says only that the cut "is already determined".
   Repair: say that Keeper first computes the cut from the Q strategy, then asks it for the designation, and announces them in the order RW requires.
2. Place: 2.4, last paragraph, "formalizable in PA". Grade: minor.
   Problem: this is asserted in one sentence. The claim is about PA, so the reader should be told the induction.
   Repair: state the invariant. After j blocks there is a physical history with a winning continuation of at least K − 12j rounds, a matching target history whose past tests all succeeded, and a physical cut of at least L_D(b_j). Each clause is about finite coded objects, so ordinary induction on j applies.
3. Place: 5, "LT correction", "can use this transitive rank to prove both". Grade: minor.
   Problem: two facts are left unsaid. The upper result must be used as a formal proof of RW in W_ω. And RW passes from V_λ to V because it is arithmetic.
   Repair: add one sentence for each.

## What the result depends on

- W_ω proves RW: `results/rw/replay-windows/replay-windows.md`, section 2. Its header says "checked by a second reader", assuming Martin–Steel. I also read that section, as said above.
- Hu, *Classical Laver tables and the Wholeness Axiom*, version 1, [Theorem A](https://hexagonmath.org/pdf/2612.03816v1#page=2). A preprint. This repository has not checked it, and `principles/lt.md` gives it the status draft.
- Martin and Steel, *Projective determinacy*. Published, taken on trust.

Part 1 depends on none of these.

## Confidence

Part 1: about 97 percent. Parts 2 and 3, given Hu's Theorem A and Martin–Steel: about 96 percent. I give no number for Hu's theorem itself.

What would change the verdict: a flaw in Hu's Theorem A, which would remove parts 2 and 3 but leave part 1. Or a history in the twelve-round simulation in which a target row is inspected between two physical cuts that I have treated as continuous.

This report changes no status line.
