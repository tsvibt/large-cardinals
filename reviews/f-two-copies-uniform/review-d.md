# Report: The two-copies lower bound for F as one proof in PA (reader d, sections 3 to 10)

Written by Claude (claude-opus-5-6) on 2027-01-01 from [two-copies-uniform-proof.md](../../results/f/full-domain-triples/two-copies-uniform-proof.md) at commit f3f83c37e7f5. Not peer reviewed. An adversarial reading, in limited time (under ten minutes), of one named part.

writer: Anthropic Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), reader d, a fresh job that wrote no part of the note. It had seen the summary of the earlier reports before it read the note, but not their details
other vendor: no. The writer and all readers so far are the same model, so they can share blind spots
claim: The lemmas of sections 3 to 10 of the note are correct as stated, with the costs and ranks given there: numbers, tests and commands, compression, labels, the two signs, records, the cost of the axioms of 𝒜, soundness with costs (Theorem 9.7), and the interpretation of Z and ZF in 𝒜. Theorem 9.7 is read as resting on sections 1 and 2.
verdict: holds as written

I could not break it. I went through each lemma line by line and looked at each step for an action that leaves the table, a position beyond the prefix on which a witness is known, a parameter read at the wrong time, a label used outside its range, a circular definition, and a cost or rank that does not add up. I also read sections 1 and 2, because everything else uses them, and found no fault there.

## Checked

**Sections 1 and 2 (needed below).** All lemmas were followed by hand. In 2.2 I checked the row of Y_i∗(A∗Z_i), the bound D_i(M_{i+1})<s with D_0 the identity, and the case H=1. In 2.3 I checked that the last fresh action makes both the eligibility witness and the second copy's action permitted, and that the count of blocks is ℓ+3.

**3.1.** The witness at position H of B→T need not be permitted. It is used only to move a chain. The moved witnesses fix everything below T_0, so they are permitted. The strict bound Z^n_{H−1}<T_H holds, also for n=0.

**4.1, 5.1, 5.2, 5.3.** In 5.2 the attack was on the things that move with the chain. The action is JQ, and Q fixes everything below T^0_0. So the retained sources, the first copy and the two constants go to their images under J, which are the values used in the failing command. The premises have rank at most r−1, and only the positions below r are matched. That is enough. The case m=0 works.

**Section 6.** The recursion is well founded: each filter uses lower cells at the same time, or later times. An action that fixes the time t gives no new demand that a record could miss. In 6.1 the filter (L2) is applied to JX with J▷L, which is permitted and fixes everything below J(a_c).

**Section 7.** I recomputed 7.2 from the cost of the parts, for one part and for two. The worst growth is 3 per level. In 7.4 only u' and u'' need low qualification, as the note says.

**Section 8, the record construction.** This got the most attention.

- *8.1.* Under L the witness W becomes L▷W, and a bad pair for the image under J is a bad pair for W under JL. The last claim uses WL as a witness, and needs only that L fixes everything below a_c.
- *Bits.* They use later-built labels at earlier times. This is no circle, because the sets Λ are complete first, and the record enters the bits only through its readings.
- *8.2.* The range can only grow from J(c) to JL(c), which is the direction that the proof uses. The opposite direction would be needed for L_0, and there the note stores a pair.
- *8.3.* I=Q▷W fixes everything below T_0, so it fixes λ and c. The images I(T_j)=QW(A_j) are known for j≤5 only. Ranks 3, 4 and 5 are used, so this is exactly enough for KD_2.
- *8.4.* (L3) is proved with the inputs only low-qualified, which is more than is asked. The part on two rejections needs no later column. The part on two readings needs T_5<T'_0 only.
- *8.5(a).* u at C_0 lies between the times T^+_0 and W(T^0_0). All values compared at JW(T^0) are slots of the same u, by (4.1). The frame that contradicts 7.4 has length N.
- *8.5(b).* Q is known to match positions 0 to b, and the passage from Q(A') to Q(C) uses positions up to b. KB^± has rank b−1. The low qualification of u itself at Q(A'_{≤1}) uses T_0=A'_0 and T_1=A'_1, which is why the reading fixes two positions.
- *8.6.* The source does not mention the pair, so 5.2 applies. K=2+(N+ρ+3)+1=3ρ+8.
- *Remark 8.7.* The changed 8.2, 8.3 and 8.4, the new cell for (A2), and the slack of 1 that remains in (9.8) are right.

**Section 9.** I checked each rule, including names that disappear from the conclusion, and the axioms kind by kind. In 9.4 the chain has height H−1, and C has rank at most 2e+9. I checked the step with the raised last entry separately. The columns Z^k have height H−1, where filter (L3) says nothing. This does no harm, because the argument there uses only commands and 4.1, and never 7.2. In 9.5 every statement stays on positions below r=2e+8, and nothing is claimed about Q(T_H). The cells in y⃗ lie below 𝔠, so both Q and I fix them. In 9.6 the retained source is the edge T^0→T^1, and the formula may contain 𝔠 and 𝔡, since they enter the record as parameters. In 9.7 the total is at most m with slack 2.

**Section 10.** I checked WF (i) and (ii), (10.1), the invariance of WF, each axiom of Z, the relativized axioms (Lemma 10.2), collection and Replacement. Each use of (A5) has a formula without 𝔠 and 𝔡, and parameters below 𝔠. In Lemma 10.3 the set U₁ sits in the cell 𝔠 itself, and it is used only below 𝔡.

**By program.** A short program of my own replayed the cost recursion of 7.2 and the constants of sections 7 to 9 for e<400, and (9.8) and (11.1) for n<3000, also with the extra 1 of Remark 8.7. There was no failure. A second one tested Lemma 1.2 on all 1764 pairs of the 42 level actions of the classical Laver table with 64 elements, with the usual critical points as levels. There was no failure. My first run of this test did fail. The cause was the test: in that table U_x(x)=e is false for 3 elements, so it is not a table in the sense of section 1 until the levels are given another way. Lemma 2.1 was met in 4 cases only, which is no real test.

## Not checked

- The main theorem as a whole. This verdict covers sections 3 to 10 only. I did not assess section 11, apart from the formula for g, or section 12.
- The translation of proofs in Proposition 10.4 as a program. I checked only that each template is uniform in the supplied formula.
- The claim that PA proves each totality and each induction used. I saw nothing that needs more than induction on statements about finite objects, but I did not write the formulas out.
- The other two claims that rest on these lemmas, and whether they use them within their hypotheses.
- Any example of a label, a record or a frame. None small enough to compute is known to me, so sections 6 to 9 were checked by hand only.
- The Lean package, Hu's preprint, and the table of changed lemmas in section 0.

There is no step that I suspect and could not settle. The reading was short for a text of this density.

## Findings

No defect, and no repair is needed. Two remarks on wording, which change nothing:

1. Place: section 9, (A3).
   Problem: the formula φ must not have Z as a free variable. The display φ(x⃗,x,y) implies it but does not say it.
   Repair: optional. Add "Z not free in φ".
2. Place: section 10.2, the paragraph on Replacement.
   Problem: "functional on s" has to mean that each member of s has exactly one value, because Lemma 10.3 assumes that a value exists for each member.
   Repair: optional. Say so. The version for partial functions follows by Separation.

## What the result depends on

- The statement of [F](../../principles/f.md), through sections 1 and 2 of the same note.
- No other result of this repository. [The finite-subtleties lemma](../../results/f/full-domain-triples/f-finite-subtleties-lemma.md) uses these lemmas, and not the other way round.
