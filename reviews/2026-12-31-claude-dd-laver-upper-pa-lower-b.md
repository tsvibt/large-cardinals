# Report: Delayed deletion between the Laver period statement and reflection for PA

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/delayed-deletion/statement/delayed-deletion.md`, sections 1 to 6, at commit 955a9dd2d97b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work and saw no other report on this claim
other vendor: yes
claim: PA proves that unbounded first-row periods of the Laver tables (LT) imply Delayed Deletion (DD), and that DD implies uniform Sigma_1 reflection for PA. Also, the 26-mask board grown from 01101 admits no left-distributive choice of answers.
verdict: holds as written

Result: [Delayed deletion and the strength of finite filters](../results/delayed-deletion/statement/delayed-deletion.md). Principle page: [DD](../principles/dd.md).

## The claim as I understood it

A mask of width N is read as the increasing list a of the positions of its ones, with the value N when the list has ended. Write d(a) for the first position that a moves. A board is a finite set of such maps in which every pair a, b has some c with c∘a = a∘b and d(c) = a(d(b)). No agreement between the choices for different pairs is asked.

- **DD:** for every k there are a width N and a board with a member j such that d(j) = 0 and j applied k times to 0 is still below N.
- **LT:** for every k, some Laver table of size 2^n has first-row period at least 2^k.
- **Reflection:** for every Sigma_1 sentence, if PA proves it then it is true, as one sentence of arithmetic.

The claims are that PA proves LT ⇒ DD and DD ⇒ reflection, and that in the 26-mask board no function picking one answer for each pair is left distributive.

## Checked

**Translation (sections 1 and 2).** The list kept by A then B is a∘b, so the rule is equation (1), including the case where nothing is newly lost. A finite set closed under some answer for each pair gives a completed run, and the reverse is immediate.

**Composites (section 2).** I derived both cases again. For b = b1 b2 the answer c1 c2 works, since d(uv) = min(d(u), d(v)) holds for these maps. For a = a1 a2 the answer works by substituting one equation into the other, and d(c) = a1(a2(d(b))). The two inductions on word length end. The identity causes no trouble.

**LT ⇒ DD (section 2).** I did this without the cited source. Let o_m(r) be the exponent of the period of row r in the table of size 2^m. Then r*x is 0 modulo 2^m exactly when o_m(r) ≤ v_2(x). Three things follow:

- v_2(r*x) = a_r(v_2(x)), and a_r(i) is the i-th level at which the period of row r doubles, or N.
- d(a_r) = v_2(r), because only the row divisible by 2^m has full period 2^m.
- Left distributivity at the argument 2^i gives a_{r*s}∘a_r = a_r∘a_s, and d(a_{r*s}) = v_2(r*s) = a_r(d(a_s)).

For long orbits: a value of a_1 that is below N does not change at higher levels. LT makes the next value visible at some higher level. The induction on the number of passes is on a Sigma_1 formula, so PA (and less) is enough.

**The 26-mask board (section 3).** The two rows of the table force the product of 10100 and 01100 to be both 00100 and 00110. All the other products used have one possible value, or several values that lead to the same result. The argument does not need the answers to be on the board, so it excludes every choice among all 32 masks.

**Copying (section 4).** Transport of a marked path keeps the first moved position and the arrows when the last point stays below N. I checked the three operations, the distance bound c − a ≥ 2^M (b − a), the count M·2^M in operation 2, and the whole four-pass example with 257.

**The estimate (section 5).**

- Zero: M·2^M ≥ max(2, n+1).
- Successor: the deleted action turns the M-step line into M successive witnesses based at c. Repeated doubling gives 2^M consecutive charts with the same a and b. The first chart receives the original line. Each later one receives a line of length at least max(2, its numerical input), so the induction hypothesis applies n+1 times. Each chart is strictly shorter than the whole.
- Limit: a, b, c lie below p, so they are fixed. Pivots of parents numbered below t are below p and fixed. The pivot of a child of t is p itself and moves to the end of the preceding copy, which is the right pivot for the copied child. The result is the chart of α[n], where the last child of t is removed and t is repeated n+1 times.
- Measure: it decreases in every case, and the forest identity holds when γ is itself a limit.

**The charts from one orbit (section 6).** The maps s_i exist for i < L with the stated action. Shifting the inputs from left to right realizes any index map with nonnegative, nondecreasing displacements, and the first moved position is right when the first displacement is positive. For node i the displacements are p, 1+iM, 1+iM, where p = M+1 for a root and p = 2+tM for parent t. They are nondecreasing since t < i. The initial arrow has displacements 1, M, 1. It does not fit that construction, and the text correctly builds it another way. The input line and the formula n²+2n+2 are right.

**Formalization in PA.** For a fixed board all charts, lines and inputs n ≤ M are bounded, so the strong induction on (N+1)(x_k − c) + N − k is on a Sigma_1 statement ("a finite computation exists"). No induction along ordinals is hidden. Nonstandard i, n and N do no harm.

**The cited theorem.** I read the statement in the arXiv source of Freund, 1512.05122. Theorem 3.12 is proved in IΣ1: if F_{ω_n} is total and n ≥ 2, then every Pi_2 sentence provable in IΣ_n is true. The introduction states it with the quantifier over n inside IΣ1, which is what is needed. Its proofs use {ω_n}(K) = ω_{n−1}^{K+1} and F_{β+1}(k) = F_β^{k+1}(k). These agree with the conventions of the note, so no comparison between two hierarchies is missing. The step from PA to the fragments is the standard one and is uniform in the proof.

**By a small script of my own** (not the repository's checker):

- 01101 grows, with the stated tie-break, to 26 masks, and 01011 to 8. Both rows of the table in section 3 are right among all 32 masks. 01011 is not a record at level 5.
- A full search over all choices of answers gives the largest number of passes 0, 1, 2, 2, 3 for widths 1 to 5. This confirms the least widths 1, 2, 3, 5.
- Equation (1), d(a_r) = v_2(r) and the enumeration claim hold in the Laver tables of levels 1 to 7.
- The copying rule for parent numbers equals α[n] for all forests with 2 to 7 nodes whose last node has a parent, and n from 0 to 4.
- The displacement conditions of section 6 hold for all forests with at most 5 nodes and M from 2 to 5.

## Not checked

- Sections 7 and 8, apart from a first reading. This verdict does not cover the versions with one, two or three ranks.
- The proof of Freund's Theorem 3.12, and the facts he takes from Sommer about the arithmetized fast-growing functions. I took them on trust.
- The papers of Hu, Dougherty and Qi. I did not open them. Sections 2, 4 and 5 prove what they use, so the argument does not rest on them. The basic facts about Laver tables (existence, projection, periods that are powers of two, each in PA) I took as known.
- The repository's script `check-delayed-deletion.py`. I read it and did not run it.
- I took the definitions of DD and LT also from `principles/dd.md` and `principles/lt.md`. I read no other write-up in the repository.

## Findings

No error and no gap. Three minor points; none affects the claim.

1. Place: section 5, "Induction measure" and the end of "Limit" ("If we discarded some copies ... Otherwise").
   Problem: minor. The second case never occurs. Since M ≥ max(2, n), always 2^M > n+1, so some copies are always discarded and the right endpoint always drops. The remark that the second component of the measure is important "because a copy can leave the right endpoint unchanged" is therefore misleading. The argument given for the case is correct.
   Repair: use the single measure x_k − c, or say that the second component is only a safeguard.
2. Place: section 6, "On finite codes the tree evaluation satisfies the usual defining equations".
   Problem: minor. This is where the computation trees of the note are identified with the arithmetical formula for F that Freund's theorem uses. That IΣ1 proves the recursion equations for that formula is a cited fact in Freund's paper (from Sommer), and the note gives no source for it.
   Repair: cite it, and say that the conventions (n+1 iterations, n+1 copies, ω_0 = 1) agree with Freund's.
3. Place: section 4, operation 1.
   Problem: minor. It needs a line with at least one step. All its uses have that.
   Repair: say "of positive length".

## Confidence

About 96 percent that sections 1 to 6 prove the claim, given Freund's theorem. What would change it: a failure of the identification in finding 2, an error in Freund's theorem, or a chart in which copying breaks a parent pointer. I looked for the last one by hand and by script and found none.

## What the result depends on

No other result in this repository. Outside it: Freund's Theorem 3.12 (published on arXiv), for the last step to reflection only. The bound that every board for L passes has width above 2^{F_α(n)} does not use it.

The status lines were left unchanged, because this job was asked only to report. The combined verdict belongs in a summary.
