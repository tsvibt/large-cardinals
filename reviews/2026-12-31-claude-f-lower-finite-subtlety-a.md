# Report: Two copies and all finite degrees of subtlety

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/f/full-domain-triples/drafts/F-all-finite-subtleties.md` and `results/f/full-domain-triples/reports/F-lower-bound-audit.md` at commit 82e4558c5b5e. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the source), both files
reader: Claude (claude-opus-5-6), one of two readers who did not communicate
other vendor: yes
claim: assuming the two-copies interpretation, PA + F proves uniform arithmetic Σ⁰₁ reflection for ZFC with unboundedly many cardinals that are each m-subtle for every positive m
verdict: holds as written

The verdict is for the draft read together with the audit, and it assumes the two-copies interpretation, which is itself a draft. Read alone, the draft leaves open the points in findings 1 to 4. The audit supplies each of them.

Short names below: **S** is the draft on finite subtlety, **A** is the audit, **L** is [the two-copies draft](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), **Hu** is [the preprint](https://hexagonmath.org/pdf/2612.03816v1) whose finite calculus L adapts.

## The claim as I understood it

F says: for every k there is a finite left-distributive table with k marked levels such that every three marks are visited in turn by a row, and for every four marks a < b < c < d some such row for a, b, c also keeps everything below c below d.

An m-list on a limit ordinal ρ gives each m-element subset s of ρ a subset of min(s). The ordinal ρ is m-subtle if, for every m-list and every closed unbounded set C, some m+1 points of C give values that agree below the smaller minimum. T∞ is ZFC plus one sentence: above every ordinal there is one δ that is m-subtle for all positive m at once. The number m ranges over the natural numbers of the model, so it may be nonstandard.

The claim is that PA proves one sentence: if F holds, then every Σ⁰₁ sentence with a T∞-proof is true. The quantifier over proofs is inside PA.

The interpretation that is assumed gives a structure of labels with satisfaction defined in arithmetic. In it there are an ambient Zermelo universe V and two transitive ZF segments N_c ≺ N_d of heights κ < λ. They share their natural numbers, and every subset in V of a member of a segment is in that segment. The new work has four parts: copy a label that was supplied late, lower the arity of a list by one using only two cutoffs, run this inside one finite realization for as many steps as the assigned value of m, and pass finite homogeneous tuples to the constructible universe of N_d.

## Checked

**Read in full:** S; A; L; Hu §§2.2, 2.3, 5 to 9 (looked up for this report); Friedman, *Subtle cardinals and linear orderings*, definitions and Lemmas 1.1 to 1.3 (looked up); the script `check-subtle-step.py`, which I ran.

**Followed line by line, with the result that each step follows:**

1. *The seed (A, L1; L §§1, 6A).* I recomputed the order of the 2H+4 marks, the rows R_i, the estimate P_i T_i < T_{i+1}, and the bound P²x < N₁ for every x < b. The interval clause of F is used twice, for A²(x) < d and for A(t) < d. The edges O → T and PO → T, the eligibility of c at O with p_c = a_c, and the final transport away from the base are correct.
2. *Pairing (S §3; A, L4).* The position-seven witness Q of O → F\* keeps everything except the last column. Q fixes c because the coordinates of c lie below O₀. The label x, extended to (F\*)₀, is fully qualified at QO because that prefix agrees with F\* through index six. The inclusion Qx ⪯ x at time QT₀ has the direction that (2) needs. Older pairs stay pairs because (Q▷P)Q = QP. The target cell moves from d to Qd, and nothing assumes otherwise.
3. *Agreement (S (3), (4)).* With I = Q▷P one has IQ = QP, Ic = Qd, and IT_j = QPO_j for j < r. Then Ix ⪯ I(x̄ at T₀) = QPx̄, and its extension to QT₀ is exactly Qx'. The unchanged tuple y is qualified at QT through Q▷Q. Only prefixes below position r are used, so no image of a whole column is assumed. Old parameters may be named after O, because only their cells must lie below p_c. The cost is a_q + 1 edges for closure and one more for the command, which gives b = a_q + 2.
4. *The set calculation (S §4).* Badness passes from (Y,f) to (Z,g), by removing maxima. This does not use the hit. The hit passes to Z' by the chain f'(s∪{κ}) = g(s) = g'(s) ∩ min(s∪{κ}), with min replaced by the right ordinal at arity zero. Only Update is transferred between the cutoffs. Section, which mentions both cutoffs, is used only as a premise. The start (full reservoir) and the stop (a club that misses the reservoir, closed at κ) are correct. Coding works for nonstandard m, because an internally finite subset of a limit ordinal is bounded.
5. *From truth on names to finite chains (S §§5, 6).* An outer command is selected exactly when no named tuple meets its premises and its inner command. So the five rules need only truth in the label structure, for named inputs, whether or not those inputs are really paired. I checked the use of a rule on a chain with L ≥ 1 edges: the inner command must fail at the last column, by an action J. Acting by JQ on the earlier columns keeps L−1 edges, old data and outer commands, and gives the new tests at the new start. The new tuples need no names. J may move c, and all data move with it.
6. *The two column heights (S §2, A L2).* The filter at height H−1 is needed, because complementarity is used on short columns. I redid the proof that the records pass it. Simultaneous readings at a column with a successor store the first bit there by eligibility. Simultaneous rejections refute the second bit by a prefix through index six. Both work at height H−1 ≥ 7, with the same slots and actions.
7. *Length (S §7).* Presence of the number p at T₀ gives, by Hu Lemma 5.2, a chain of p short edges in the same table. The total spent is 2(b+2) + n(b+3), which is less than (b+4)(n+2). The formulas do not depend on n. The induction is on the actual value n, over finite searchable states, so PA has it. This is the step where a hidden external induction could have entered, and I found none.
8. *Descent to L (S §8, A L6).* Lists and clubs of the constructible universe of N_d are lists and clubs in V. The homogeneous set is not claimed to be constructible. Only m+1 of its points are used, and that finite set is constructible by induction in N_d. The order of quantifiers is right: one κ serves all m. Regularity and uncountability of κ come from Friedman's Lemma 1.1, whose hypotheses hold here. Reflection from N_d to N_c uses one fixed sentence with one old parameter.
9. *Uniformity (A, "Uniform proof codes").* The descent uses a fixed finite list of formulas, so it adds no uniformity problem. What varies is the supplied axiom instance and proof. Satisfaction for the label structure is one arithmetic predicate with its clauses proved by induction on codes. The passage from ZF to ZFC in the constructible universe generates a separate ZF-proof for each scheme instance and uses no truth predicate for a proper class. Induction on proof lines then gives one PA proof.
10. *The strengthenings in A.* I also followed the shortcut giving limits of such cardinals, the second run with the reservoir of points that already have the property, and the argument for strictness over PA. I found no error.

**Small computations of my own.** In 6,000 random trials (lower ordinal 4 to 6, upper ordinal larger by 1 to 3, starting arity 1 to 4, arbitrary upper values allowed above the lower ordinal) I ran the whole descent, 15,021 reductions. Each time κ stayed in the upper reservoir, the reservoirs agreed below κ, and homogeneity pulled back. At the end every subset of the last reservoir was homogeneous for the first list. The supplied script checks single reductions only, with upper ordinal larger by 1. I checked the edge count for b and n up to 199. I recomputed the size-32 table: rows 17, 13, 3, 2 realize the four triples on marks 0, 1, 2, 4, and row 17 sends the levels below 2 to at most level 2, below 4.

None of this tests pairing, stationarity or the logical transfer.

## Not checked

- L as a whole. I read all of it. I rechecked its seed, the endpoint repair, the two-cutoff comparison and the facts about the segments (§§1, 6A to 6C, 7A). I did not redo the two closures in L §3, the set interpretation in §5, or the Mahlo part in §§7B to 7D in full detail.
- Hu's Lemmas 5.4, 6.1 and 6.2 and Propositions 7.3 and 7.4. I read the proofs and used the statements with the weaker hypotheses that L needs. Hu is a preprint.
- S §9, the comparison with Friedman's Proposition B. It cites Theorem 4.18 of his 1998 Annals paper. The linked copy could not be opened safely, so I did not compare the statement. The claim reviewed here does not use it.
- The cited lecture notes on constructibility and the other links. I took the standard facts on trust.
- There is no formal check of any part of this argument, and I read no Lean file.

## Findings

Errors: 0. Gaps: 0. Minor: 5.

1. Place: S §2, "The one modification to enumeration", the sentence that forbids two rejections "on fully qualified inputs".
   Problem (minor): read literally, "inputs" are the two arguments. The legality proof also needs the recording label to be fully qualified, since it uses that label's two bits and the eligibility of its cell.
   Repair: say "on fully qualified triples", as A does in its second revision row.
2. Place: S §7, the choice of the common realization before the table.
   Problem (minor): the finite list omits the literal tests that x has cell c and that m is a bottom label. Rule II and the pairing need them as separate tests. They cannot be read off from a signed conjunction at a finite column.
   Repair: add them, as in A's third revision row. They are true of the chosen names.
3. Place: S §7, "a fixed height threshold covering the ranks".
   Problem (minor): the comparison needs a witness at a position strictly above all ranks, so the short height must exceed the largest rank by one.
   Repair: use A's prescription, h ≥ R+1 and H = h+1.
4. Place: S §8, the paragraph that begins "For (1) use the proof transformation".
   Problem (minor here, a gap if S is read without A): one sentence covers the passage from ZF to ZFC for all scheme instances and the induction on proof codes. A proof for each standard instance would not give the reflection sentence.
   Repair: cite or include steps 1 to 6 of A, "Uniform proof codes".
5. Place: S §5, "The new witnesses and tests therefore work at the new start, using ranks strictly less than r".
   Problem (minor): this covers only the new tests. Old tests and premises may have rank r or more. They hold because the whole starting column survives JQ, not because its first r entries agree with those of JE.
   Repair: add that sentence. The next lines of S already say "by covariance".

## What the result depends on

- L, `results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md`, Parts 1 to 6 and 7A: **draft**. If a step of it fails, this result falls with it.
- The constructible translation in A, steps 4 to 6: **draft**, read here.
- Hu's preprint, §§5 to 9: outside work, not refereed as far as I know.
- Friedman's Lemma 1.1 on list characterizations: published source, looked up.

So the strongest status this report can support is "checked by a second reader, assuming the two-copies interpretation, which is a draft". I changed no status.

## Confidence

About 90 percent that the step from the two-copies interpretation to this theory is correct, and about 80 percent that the whole implication from F is correct as proved. The difference is the risk in the parts I assumed. These are my own estimates.

What would change my mind: a label record that fails the filter at height H−1; a retained test or past column lost when a command is used; a formula in the agreement list in which a label of cell c other than the paired ones occurs as a parameter; or an error in Hu's compression lemma under the weaker hypotheses used here. A formal proof of the pairing lemma, the agreement step and the use of a command on a short chain would raise it most.
