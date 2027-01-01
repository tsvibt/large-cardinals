# Summary of two reports: delayed deletion implies reflection for stationary partition cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-dd-lower-stationary-partitions-a.md), [report b](2026-12-31-claude-dd-lower-stationary-partitions-b.md) and [the text they read](../results/delayed-deletion/lower-bound/delayed-deletion-large-cardinal-bound.md) at commit f7fa3ba3827b. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: PA proves that DD implies uniform arithmetic Σ₁ reflection for T. Here T is ZFC with one axiom for each n ≥ 2, saying that arbitrarily large κ satisfy the stationary partition property P_n. This is the display in section 1 of the text.
verdict: holds as written

The verdict is conditional. It assumes the parts of [Hu's preprint, version 1](https://hexagonmath.org/pdf/2612.03816v1) that the text uses without change. Much of the proof lies there. No error and no gap stands. Seven minor points stand, all about wording or missing detail. The status stays draft; the reasons are at the end.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written, taking Hu's preprint as correct | 0 | 0 | 5 |
| b | Claude (claude-opus-5-6) | holds as written, assuming the cited sections of Hu | 0 | 0 | 4 |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step of the proof. They differ in coverage.

- **Hu's preprint.** Report a read its sections 1 to 9 and 12, and compared each place where the text says "same", "unchanged" or "replaces". It saw no error, but it did not referee the preprint. Report b did not open the preprint. So only one reader has compared the text with its source.
- **The other uses of Hu's stronger comprehension.** Report b says that such a use, in a place the text does not replace, would change its verdict. Report a looked at Hu's sections 9.1 and 9.2 and found only the use that the text replaces.
- **Section 9, the growth of the least width.** Report a checked it. Report b read only its arithmetic, and its verdict does not cover it. So the combined verdict does not cover it either.
- **Is the definition of records circular?** Report a says no. Report b also finds no circle, but says that the text can look circular. This is point 5 below.

## Points that stand, all minor

The number of each finding in its report is in brackets. Line numbers are those of the text at the commit above.

1. **The action J in condition (4): section 4, line 133** (part of a1). "Every action J" does not say J ∈ M, although (3) says W ∈ M. Section 2, line 66, already limits the later construction to M, so the meaning is fixed. Repair: write J ∈ M.
2. **Totality of f: section 9, line 319** (a2). The comparison s ≤ f(k) needs the value f(k) in the surrounding arithmetic. The text says only that T proves totality. The value exists by the reflection just proved, applied to "f halts at k". Repair: say so. This concerns section 9 only.
3. **Bounds in the comparison: section 5, lines 170 and 206** (a3). The height and the number of edges are described, not written as formulas. The text says that they come from a recursion on the formula, and this is right. Report a's count is also right: with m from section 3 and g for the cost of guarded complementarity, two rejected readings close within m + 2 + g edges. Repair: write the recursion out. It matters because the proof must cover nonstandard formula codes.
4. **Which qualification is used: section 4, step 4, line 160** (b1). The step names only the inputs as fully qualified. Storing S₁ uses step 2, and the conflict with S₂ uses step 3. Both need the cell of the record itself to be eligible. Section 3 speaks of "fully qualified arguments", which can be read to include the record. Repair: say that the record is fully qualified too.
5. **Order of definition: section 4, lines 126 to 163** (b2). The parameters of a record at time v may lie in higher cells at the same time v. The enumeration in section 3 treats those cells later. There is no circle, because the finite set of all possible labels exists before any record is defined. The last sentence of section 4 says only that the bits do not consult themselves. Repair: one sentence that the whole set of labels is built first, and that the descent on time then shows that each record belongs to it.
6. **"Preserves the chain": section 6, line 218** (b3). An action J can send later columns to the missing value s. Then only the visible first part of the chain is preserved. The argument needs no more than that. Repair: write "the visible initial part of the chain".
7. **Letters used twice** (a5, b4). Examples are K (starter and rejection), B (base column, guarded sign, segment, set in section 7), H (height, qualification, homogeneous set) and L₀ (a command in section 4, a constructible universe in section 7). Each use can be recovered from its context. Repair: rename.

## Points judged mistaken, in whole or in part

- **The action W in the definition of S_i** (part of a1). Report a says that W ∈ M must be added. It follows already. W fixes every position below a_c, and all entries of the base column B lie below p_c < a_c. So W fixes B, which is the definition of M.
- **The induction on arity** (a4). Report a says that the text does not state that n is a parameter of one fixed formula. Section 8, item 2, line 296, says it in substance: the induction is PA induction on a formula about the satisfaction predicates, the arity numeral and the map on codes, and it covers arities that are not standard. A pointer from section 7 would help, but nothing is missing.
- **The missing `Depends on:` line** (part of a5). [AGENTS.md](../AGENTS.md) asks for it in a new result. This is an imported file, and its table "Proof dependencies" in section 1 gives the same information.

## What I checked again

I went through these steps by hand. I did not read the whole proof again as a third reader, and I did not open Hu's preprint.

- **Section 2.** The orbit indices for B → LB, and the two indices 4 + 2e and 5 + 2e for eligibility.
- **Section 4.** Steps 2 to 5 for the stored bits, with the remark in point 4.
- **Section 5, both closures.** In the first, W meets all of (3) at F. In the second, Q, D and I agree on T₀ and T₁, so the three low qualifications are tests at the same two positions. Q is an allowed action for (4), since QT₂ ≤ QT_b ≤ T_(b+1) < s. The last bound of I is visible, since QWO_b < QT₂ < s. Both reports name this section as the one new comparison, and I found no fault in it.
- **Section 7.** The induction step, above all that κ ∈ j(B) says exactly that g is constant on [H]ⁿ.

## Not checked by anyone here

- Hu's preprint as a referee would check it. Its label enumeration, its Lemmas 5.2, 5.4, 6.1, 6.2, 8.1, 8.2, 9.1 and 9.2, and the recursion for formula signs carry much of the weight. Report a says that a Lean formalization accompanies the preprint, and that it did not look at it.
- The uniform production of proofs that the constructible universe satisfies ZFC. Both readers took this standard fact on trust.
- The comparisons of T with work of Friedman, Corazza and Taranovsky. The proof does not use them.
- Any test of section 5 by computer. The boards that the two readers built are too small for it.

## Status

The status stays **draft**. The verdict "holds as written" can lead to "checked by a second reader" only if the whole argument was read ([README.md](README.md)). That is in doubt here, for two reasons.

1. Large parts of the argument are in Hu's preprint. Report b did not open it and says that it could not have noticed a misquoted step. Report a read those parts without refereeing them.
2. The preprint is recent, and nothing in this repository checks it. This differs from assuming a long-published theorem. The text does not cite a finished theorem from it. It changes the inside of its proof.

What would settle it: a reader, preferably not a Claude model, who puts Hu's sections 5 to 9 beside sections 3 to 6 of the text. The points most in need of care are the label laws in Hu's sections 5 and 6 and the uses of comprehension in Hu's sections 8 and 9.

I changed no header, no principle page and no other report. There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits the text can take the seven points from here. One sentence elsewhere is now out of date: the table on [the principle page](../principles/dd.md) says that no independent audit of this bound is recorded. The next job that edits that page should link this summary there and keep the word draft.
