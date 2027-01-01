# Report: How long can a finite increasing map keep moving?

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/delayed-deletion/commuting-squares/finite-squares.md` at commit 4a9622ee2520. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6), one of two separate readers from the same vendor
other vendor: yes
claim: PA proves that principle P (the form of Delayed Deletion with commuting squares of finite increasing maps) implies uniform arithmetic Σ₁ reflection for ZFC with a proper class of strongly uplifting cardinals. This is the second implication of display (2) in §1.
verdict: holds as written

**Scope of the verdict.** The argument is an adaptation of Boyang Hu's preprint *Classical Laver tables and the Wholeness Axiom*, version 1. I opened that preprint and read its §§3.1 and 5 to 9, which are the parts used here. I followed the steps that this file takes over and found no error in them. That is one reader's pass over an unpublished text, not an independent confirmation of Hu's theorem. Counts: 0 errors, 0 gaps, 5 minor points. No status was changed with this report.

## The claim as I understood it

Fix a size s. A map here goes from {0,…,s} to itself, sends s to s, and is strictly increasing until it reaches the value s. Its critical point c(f) is the first point it moves, or s if there is none. A family F of such maps is admissible if for all f, g in F some h in F has hf = fg and c(h) = f(c(g)). Different choices of h need not agree with one another in any way. P says: for every n there are s and an admissible family with a member f for which 0 < f(0) < … < fⁿ(0) < s.

Let T be ZFC with the axiom that strongly uplifting cardinals are unbounded in the ordinals. The claim is that PA proves: if P holds, then for every T-proof of a sentence "there is y with θ(y)", with θ bounded and with numerals as parameters, such a y exists. The quantifier over proofs is inside PA, so nonstandard proofs are covered.

The route has five parts.

1. A long orbit gives a long "trial": columns of positions, each joined to the next by partial moves, and one map P that shifts the whole chain (§3).
2. In a trial one defines labels with a positive and a negative reading. A new kind of label, a record, stores a short prefix of one column and some parameters. It codes a given formula on all labels below a cell (§5).
3. If the desired witnesses were missing in arbitrarily long trials, a complete selection of facts would give an arithmetically defined structure with an elementary self-map h. Its segments give models N₀, N₁, N₂ of ZF. Inclusion and h are both elementary from each one to the next (§6).
4. In the constructible parts C₀, C₁, C₂, the cardinal κ₀ is strongly uplifting in C₁, with h(A) as the larger predicate. Inclusion brings a proper class of such cardinals down to C₀ (§6.1).
5. The supplied proof is evaluated in C₀, and its witness is read off as a real number in one finite trial (§6.2).

## What I read

- The whole file, §§1 to 7, line by line.
- Hu's preprint, §§3.1 and 5 to 9 (pages 7 and 10 to 29). The rest of its first 29 pages I only skimmed.
- `principles/dd.md` and `definitions/strongly-uplifting.md`, for the statements.
- A published summary of the Hamkins and Johnstone definition of strongly uplifting, by web search. It agrees with the definition used in §6.1. I did not open their paper.

After I had my verdict, I opened the first part of the report `2026-12-31-claude-dd-lower-stationary-partitions-b.md` to see the house format. It concerns the sister claim and mentions this file. I have not seen the other report on the present claim.

## Checked

**§1.** The first condition on h fixes it on the range of f, and the second then follows from c(h) ≥ f(c(g)), as stated. The values D(1) = 2, D(2) = 3, D(3) = 5 and the forced contradiction at s = 4 are right, by hand and by my own search. P and the board form of DD are the same statement in different notation.

**§3, closure and edges.** The closure of F under composition satisfies (1), in both orders of induction. I used c(uv) = min(c(u), c(v)) and the monotonicity of f. Property (3) follows. Images of edges are edges. Edges compose: J fixes S because S_H < T₀, and the strict step JT_r < JV_(r-1) needs T_r < V_(r-1) and JV_(r-1) < s, which both hold.

**§3, orbit lemma.** A lift of f through fᵃ fixes the points below u_a and shifts later orbit points by one. Applying the shifts from the largest source downwards moves each listed point by exactly its own displacement. The condition b_i ≥ 2b_(i-1), with all sources below b₀, makes the displacements increase and gives the last inequality of an edge. The largest index used is N(H)/2. P moves all blocks except the last, together with both cells, and fixes the base column. Both cells are eligible at the first synchronized column. The bound for admitting x ≤ H is correct.

**§4, the parts taken from Hu.** I went through the compression rule, Lemma 6.1, Lemma 6.2, the guarded signs (6.4) and the chain of comparisons (6.5), looking for any use of left distributivity (Hu's (3.4)). There is none. They use composition, one lift at a time, and property (3). Hu uses (3.4) only for the shift stored inside his records, as this file says.

**§5.1, readings.** I checked each property separately.

- Growth in the inputs: a counterexample for the larger pair is one for the smaller pair.
- Transport by L: any lift of W through L has column L(A) and parameters LWp. It fixes the points below L(a_c).
- Hu's condition (6.2): if W witnesses the reading for Lλ, then WL witnesses it for λ, with literally the same column and parameters. The range of inputs is the same, since L fixes p_c.
- Fixed slots: if L fixes the points below v, then Lλ = λ, because every stored coordinate lies below v and the parameters obey the slot rule.

**§5.2, admission.** The definitions are not circular. The label domains are enumerated first, without reference to records, so a bit of a record may refer to readings at earlier times. The change of source from Lλ to λ passes through two negations and uses a lift of L through the later action. In step 2, the lift of W through Q fixes the points below T₀. It therefore leaves the record's source unchanged and sends T_j to QWAᶜ_j for j ≤ 5. This contradicts KD_i(T). The clash conditions and the count of two further edges follow as in Hu's Proposition 7.3.

**§5.3, first closure.** W is a legal candidate at F, since W(O_b) < F₂. An offending action J satisfies J(F₂) < s, so JW acts on the whole chain through Tᵐ. At time JW(T₀) the comparison JWu ⪯ Ju ⪯ w₁ ⪰ w₂ holds with all terms at the same time. The two descriptions of the parameters agree by the slot rule. The pair JWu is low-qualified by transport, so the comparison bound applies. The pair u in the command needs no qualification of its own.

**§5.3, second closure.** This is the step that replaces Hu's use of coherence. Q is allowed in (5), since Q(T₂) ≤ T_(b+1) < s. I(T_i) = QW(O_i) for i ≤ b, and the rejection has rank at most b − 1, so it passes to the column QA. Its parameters are those of QW because IQ = QW and Q only extends the parameters from O₀ to T₀. At positions 0 and 1 the three maps Q, I and a lift of Q through itself have the same values on T. So all three pairs are low-qualified on the same column. The lift of Q through itself fixes the points below Q(O₀) = T₀, so it leaves u as the plain extension. The pair (u, Iu) then violates (5). Only one lift of each map is ever used, and no two lifts are compared.

**§5.3, conclusion.** I wrote out the four conflicts: two rejected readings, two readings, and each reading against the opposite formula sign. Each follows from the two closures. Because exactly one sign of each formula is selected later, this gives both directions of (4).

**§6, construction.** One lift P′ of P through J keeps the chain, the cut p_c, the relation P′(Jc) > Jc, membership in M, and every old pairing, by P′J = JP. Advancing the start keeps the earlier edge of a record, by composition. Lemma 8.1 and Lemma 8.2 of Hu use no stored shift. The replacement for the binary part of Hu's Lemma 9.1 is right: s is fixed by h, the relation is coded at c₀, which lies in B₁, with the image parameters, and existence is then pulled back to B₀. Hu's §§9.1 and 9.2 use only this unary and binary comprehension.

**§6.1, strong uplifting.**

- κ₀ is regular in C₁: h sends a cofinal map from α < κ₀ to one with the same domain and the same values, which cannot be cofinal in κ₁.
- κ₀ is a strong limit in C₁: the constructible power set of α, as C₁ computes it, already lies in C₀, and h fixes it and all its elements. So no surjection from it onto κ₀ exists.
- The ordinals of C₁ are exactly those below κ₁, so κ₁ > θ for every θ in C₁. The order of quantifiers is the right one: every θ and every A, then γ and A*.
- Every code and every assignment for V_κ₀ that C₂ has lies in the old rank, so h fixes it. Transfer of the one satisfaction formula by inclusion and by h then gives full elementarity inside C₂. Also hA ∩ V_κ₀ = A.
- The existence statement has parameters κ₀, A, θ in C₁, so it reflects by inclusion to C₁. "Above every ordinal of C₀" then reflects to C₀.

No set that codes h is used.

**§6.2, base theory.** Openness is one fixed arithmetic predicate. The selection is made by induction on its history, and satisfaction in the auxiliary structure is read from the selected signs. So the truth definition has fixed complexity, and induction on the lines of a nonstandard proof is an instance of PA induction. Passing to L is a syntactic translation that PA verifies. The extra axiom is a single sentence. C₀ and N₀ have the same ω.

**§7.** The bounds for the witnesses, the step from n to N(H), and the consequence that a consistent T does not prove P follow.

**By computer, with my own scripts.** I did not run the code in the file.

- The least sizes for 1, 2 and 3 steps.
- Condition (1) for the 26 maps at s = 5, and every entry of the table in §2. These 26 maps are the maps of the Laver table at that size.
- Condition (1) for the Laver maps at sizes 2 to 8 (all pairs up to size 7, and 6000 random pairs at size 8).
- Transport of edges by every possible lift, for columns with two entries, at sizes 5 to 8. This gave 209 cases. There were no cases for taller columns or for composition of edges at these sizes, so those rest on the proof alone.
- All index calculations of the orbit lemma for H = 6, 7, 8, 9.

These sizes are far too small to contain a trial. The computer checks therefore say nothing about §5.

## Not checked

- The Hamkins and Johnstone paper itself. Only the definition is used, not a theorem.
- The standard facts that L satisfies ZFC in every model of ZF, uniformly in the axiom codes, and that PA verifies this. I took them as known.
- Hu's sections from 10 onwards. The argument does not use them.
- The growth statement of §7 as a separate claim, beyond the reading above. The remark in §1 that P follows from the unbounded Laver periods was read and looks right, but it is not part of the claim.

## Findings

All are minor. None affects the argument.

1. Place: References, item 1.
   Problem: minor. The preprint is called "arXiv:2612.03816v1". The link and the stamp on the document say "hexagon:2612.03816v1".
   Repair: correct the label.
2. Place: §6, "Assume failure at every length".
   Problem: minor. Hu's trials are determined by a table. Here the admissible family, or the monoid made from it, is a further part of the data of a trial and may change from one failing trial to the next. The label domains depend on it. This is harmless, since the family is a finite object and the action J never changes it. But the text does not say that a realization includes the family.
   Repair: add the family to the data of a trial.
3. Place: §4, "the submonoid fixing B pointwise".
   Problem: minor. Hu asks that every point up to B_H be fixed. The two conditions agree because the maps are strictly increasing until s and never lower a point. The text leaves this out.
   Repair: one sentence.
4. Place: §5.2, before step 1.
   Problem: minor. The ranks of D₁ and D₂ are not stated. They matter, because the bits are evaluated on the six positions of a cell. Both ranks are four, and their rejections have rank five, so the six positions are enough, as in Hu.
   Repair: state the ranks.
5. Place: §6.1, strong limit condition.
   Problem: minor. The statement that the constructible power set of α belongs to Y₀ is given without a reason. It needs C₀ ≺ C₁: the power set that C₀ has is still the power set in C₁.
   Repair: add this reason.

## Confidence

About 90 percent that the implication is proved by this text together with the cited sections of Hu. I am most confident in §3 and §6.1, and in the two closures of §5.3. The remaining doubt is mainly in the long chain of interfaces with Hu's §§6 to 9, where a slip in a rank, a time or an edge count is easy to miss on paper.

What would change the verdict: an error in Hu's §§5 to 9; a place where two different lifts of one map are silently treated as equal (I looked for one at every step and found none); or a time at which a label in a comparison is not yet defined.

## What the result depends on

- Hu's preprint, §§5 to 9, as adapted. It is an outside text and has no status in this repository.
- No other result in this repository.
