# Report: A full rank embedding from the simultaneous rows of F

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/f/columns-and-reflection/F-full-rank.md` and sections 1 to 4.1 and 10.3 of `results/f/exact-structural-reflection/F-super-A2.md`, at commit 82e4558c5b5e. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: assuming the earlier lower-bound chain for F, PA + F proves uniform arithmetic Σ⁰₁ reflection for T⁺ (formula (14) of the first file), and on the way the same for E_full (formula (1)).
verdict: holds as written

The verdict is conditional. It covers the new argument and the imported sections named above. It does not cover the earlier chain listed under "What the result depends on", which is assumed and is still a draft.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

## The claim as I understood it

F says: for every k there is a finite left-distributive table, with its rows ranked by a total preorder, and k marked levels below the top. Every three marks a < b < c have a row that starts at a and sends a to b and b to c. Given a further mark d > c, one such row also keeps every level below c below d.

R(T) says that every Σ⁰₁ sentence proved by T is true. E_full is ZFC plus the existence of inaccessibles λ < μ and an elementary u from V_λ to V_μ with u(crit(u)) = λ.

T⁺ is ZFC plus one sentence. For arbitrarily high p there are arbitrarily high q such that p < q are inaccessible and one graph f works as follows. For arbitrarily high extendible d, f is an elementary map from V_q to V_d with critical point p and f(p) = q. The quantifier order is "one f, then all bounds for d". The proof does deliver that order.

The argument has four parts.

1. A finite construction in F's table gives two nested uses of one row P. It also gives a weakened past edge from O to the present chain. That edge keeps the short fixed interval needed for labels below the second cell.
2. The record of P then codes a function on all of V_λ. One fixed formula about satisfaction compares V_λ with V_μ. This gives u in a choiceless universe.
3. A forcing iteration restores Choice. Two conditions are joined in it. One lifts u below μ. The other lifts a second map j′ with critical point μ.
4. Four reflections between elementary ranks turn the two lifts into T⁺.

## Checked

All of this was recomputed by hand, line by line.

**Section 1.**
- Composition of a weakened edge with a true edge, including the stricter demand at position one.
- The first calculation: start and two images of every R_i, D fixing through u, D(M_H) ordinary, the values U_0 = u and U_i = D_{i-1}(M_i), the witness at each position, and both bounds in (3).
- The second calculation: K on L_i, on c and below b; R′_i and D′_i(m) = K Z_0⋯Z_i(c) < n; the witnesses at positions i+1; all of (4). Every triple or quadruple taken from F there consists of marks in increasing order.

**Section 2.**
- The mark order, and the count 3H+11.
- That J, Z*_i, L_i, Z_i satisfy the input conditions of (4), including strictness and L_0 = u.
- Formula (5), and the passage from positions i+1 of (5) to positions i of the weakened edge.
- The separate position-one witness. Its composite is one row that fixes below U_0, sends U_0 to YU_0, and sends YU_0 below YU_1. This uses that U_1 = M_1 is an original mark, which (3) supplies.
- (6), (7) and (8), the availability of the chain from S, the order of the three cells, their eligibility, and the fact that the transported pair for X has critical cell exactly 𝔟.

**Section 3.**
- Late pairing with a witness that fixes only below ℓ. The cell of x is below 𝔡, whose coordinates are below ℓ, so the fixed-cell lemma applies.
- The comparison. The identities I𝔠 = Q𝔡, I𝔡 = Q𝔟 and IT_i = QD′_i hold on the needed prefix. The common upper bound in (9) is right: Ix and Qx′ both lie below Im, and Im is fully qualified at QT because m is fully qualified at T. Low qualification of m uses the true position-one witness. The old arguments are qualified through Q ▷ Q_1, which does fix below T_0. The command is used only at its allowed image Q.
- The substitutions in the graph proof. I went through sections 2 to 4 of the bounded-embedding draft with the new cutoffs. The stored functions, the graph search, the complementarity argument with two pairings of one left label, and both record closures survive. Each later witness there comes from a true edge.

**Section 4.** The three segments are actual ranks of the envelope. Satisfaction at the second cell is one fixed formula, so the comparison covers all internal formula codes at once. The inaccessibility of κ, λ, μ and the chain V_κ ≺ V_λ ≺ V_μ follow as said.

**F-super-A2, sections 1 to 4.1 with the change of 10.3.**
- The minimum lemma, and the cofinality argument that excludes θ.
- The bounds on g when g(t) is only the first strongly inaccessible above t+ω.
- The transfer of dependent choice to the larger rank, and the agreement of the two recursions.
- Both size bounds for the master condition, the lift stage by stage, and elementarity of its union.
- That these apply to j′. For this g(θ′) must exist. The further pair in section 2 gives an inaccessible strictly above θ′+ω.

**Section 5.** The recursion agrees below κ, λ, μ, and these are direct limits. The prefix of u(q) at λ is the restriction of q to κ. The supports are bounded also at ρ = μ, because sup u″λ < μ. The number of values at each coordinate is below λ. The padded lower condition has bounded support below λ′, and the upper one is empty below λ′, so they join. The full lift goes through the syntactic forcing relation on V_λ and V_μ. This is legitimate because both are regular direct limits and u is elementary for all codes. The graph of U lies in M_μ.

**Section 6.** All four reflections, with their parameters. In particular U, κ, λ, γ all lie in M_μ, so the same graph is kept while d varies. Also the comparisons T⁺ ⊢ R(E_full) and E_full ⊢ R(D_ω) as given in the text.

**Section 6.1.** The range statement and its example. The main claim does not need them. I found no fault.

**Looked up.**
- Hu's preprint, sections 5 to 6.3 and 15 to 16. Lemmas 5.4, 6.1, 6.2, 15.1, 16.1 and 16.2 are used within their hypotheses or with the changes the drafts state.
- Bagaria and Lücke, corrected version, Lemma 8.1. Its statement matches the use in section 6. I also followed its seed argument.

**Small cases.** I wrote a script to test the two calculations of section 1 in the classical Laver tables with 32 to 1024 elements. No choice of rows there met the hypotheses at the tested heights, so the test was empty and supports nothing. The finite part rests on the hand check.

## Not checked

- The earlier chain as a whole. I read the parts used here to check that the new pieces fit. I did not referee them.
- Hu's sections 7 to 9, on records, the selected structure and the interpretation of sets, in the original. I relied on the drafts' account of them.
- The uniform treatment in PA of arbitrary, possibly nonstandard, proof codes. Section 6 imports it and says so. I checked only that the new part adds a fixed number of comparisons and one fixed sentence.
- F-super-A2 sections 4.2 to 9, 10.1, 10.2, 11 and 12. They are not used for this claim.
- The notes cited as F-almost-huge, F-almost-huge-with-extendibles and their reviews. With the change of section 10.3 they supply only routine facts here: that the bounded forcing tests are absolute, and how a rule is pulled back along a surjection. I checked those two facts directly.
- The sharper outlook remarks in section 7.
- Other reports in `reviews/` were not read.

## Findings

No error and no gap was found in the part covered. Three minor points:

1. Place: F-full-rank section 2, the sentence before (5), "The endpoints of (4) survive by n < M_H and (3)".
   Problem: minor. Display (3) bounds only images of levels below u. Survival of n under D needs the earlier sentence that D(M_H) is at most N_1.
   Repair: cite that sentence instead of (3).

2. Place: F-full-rank section 3, "Late pairing".
   Problem: minor. The text does not say what becomes of the threshold. After the action, ℓ becomes Qℓ, while 𝔡 stays fixed. The next pairing needs 𝔡 below the new threshold.
   Repair: add that Qℓ ≥ ℓ and Q𝔡 = 𝔡, so the condition persists.

3. Place: F-super-A2 section 10.3, "The same two bounds follow".
   Problem: minor. Section 3 cites another note for these bounds, and section 10.3 replaces that citation by one clause. A reader who imports only these sections needs the short argument.
   Repair: for a bound t < κ, V_θ sees the inaccessible κ above t+ω. Reflect this to V_κ, then transfer "above every t there is one" up to V_θ. For t = θ use κ′. For the pair j′ use the critical point of the next pair.

Counts: errors 0, gaps 0, minor 3.

## Confidence

About 85 percent that the new argument is right, given the imports. The finite part and sections 5 and 6 are the firmest. Section 3 is the least certain, because it is written as a list of changes to other drafts.

What would change the verdict:
- A place in the record construction that uses the edge from O to the chain with fixation all the way below O_0, at a position above one. I looked for one and found none.
- A failure in the earlier interpretation, or in its formal treatment of proof codes. That would remove the bound in PA, but not the set-theoretic sections 5 and 6.

## What the result depends on

- `results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md`, sections 1 to 6 and 7A: draft.
- `results/f/full-domain-triples/reports/F-lower-bound-audit.md`, L1 to L4 and the section on proof codes: an AI referee report on the draft above.
- `results/f/exact-structural-reflection/F-bounded-embedding.md`, sections 2 to 6, 8.1, 9.1 and 10: draft.
- `results/f/exact-structural-reflection/F-super-A2.md`, sections 1 to 4.1 and 10.3: draft, read here.
- `results/f/columns-and-reflection/F-uniform-reflection.md`, sections 4 and 6: draft. Needed for the comparison with D_ω, and cited for the forcing translation.
- `results/f/columns-and-reflection/F-linear-columns.md`: draft. Its method is restated in full in the file read.
- Hu's preprint, sections 5 to 9, 15 and 16: outside this repository, read in part.

If the status is raised later, the line should name these assumptions. This job changed no status.
