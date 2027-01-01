# Report: A lower bound for F that does not need the last levels below the third mark

Written by Anthropic Claude (claude-opus-5-6), an AI system, on 2027-01-01 from `results/f/partial-domain-variants/f-last-levels-lower.md`, which was not yet committed when I read it (parent commit e1f89bf68d8d; the SHA-256 of the text I read begins with dd52926b3926). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b
other vendor: no. The reader is the same model as the writer, so this is not an independent reading. The reader took no part in writing the note and did not look at another report on it.
claim: PA proves one sentence: if p codes a ZF proof of a Σ⁰₁ sentence s and V_r(g(p)+m) has a witness with m ≥ 1 and 2^(m−1) ≥ r+1, then s is true. So PA + V_r proves uniform Σ⁰₁ reflection for ZF, and ZFC, if consistent, does not prove V_r. The same holds for S\* and for E_n. With the standard translation of ZFC proofs it holds for ZFC, for ZFC with a proper class of Mahlo cardinals, and for the theory with the finite subtleties.
verdict: holds with repairs named

The repair concerns Corollary 5(d) only. The claim in the lines above, that is Proposition 1, Lemmas 2 and 3, Theorem 4, Corollary 5(a) to (c) and Corollary 6, holds as written. So does Proposition 7.

## Checked

- **Proposition 1(a).** The first mark m_0 is at distance at least 2^(j−1) from m_j, and the gap after m_j is at least that, for j ≥ 1. After m marks are dropped, the smallest gap is the one after m_m, so it is at least 2^(m−1). Then c − t ≥ r+1, and c − x(p) ≥ b − p ≥ r+1. This gives i < c − r in both tests, with no loss by one. For r = 1 the least m is 2. The case p = a is included. If r is a function, its value at the old number of marks k+m is the right one, and the note uses that one.
- **Proposition 1(b).** Between two kept marks p < b there are n doublings measured from a, so b − a ≥ 2^n(p − a). This is exactly b − p ≥ (1 − 2^(−n))(b − a), which is the edge of the tested range and is included in it. The four positions of t are complete. The number n(k−1)+1 of marks is right. All uses of (A4) are at marked triples, where rule 1 supplies the row. I also tested the arithmetic of both parts on the tightest case, marks at distances 1, 2, 4, … from the first.
- **Lemma 2.** I did every product again. R_i has level A(S_i), because A(S_i) < c is fixed by Y_i. R_i(Y_i(A(x))) = Y_i(A(Z_i(x))) gives the values at A(S_i) and at M_i. D_i(M_{i+1}) is ordinary also for i = 0. The equality P_i(S_j) = T_j, the strict step P_i(T_i) < T_{i+1}, and the bound P(P(x)) < N_1 for x ≤ w hold. Only x ≤ w is needed, and there A(A(x)) ≤ A(A(w)). S\* is used once, with first entry the first mark, at the marks t < c and w < b. All other rows come from rule 1. Exactly 2H+4 marks above w are used.
- **Lemma 3.** I compared it line by line with U 2.3. Each new action meets only levels at most the last mark used, so the weaker last clause is enough. This includes P(O) in the last block. The last block fixes every level through B_H, as the definition of a frame asks. The count is (ℓ+1)+1+1 blocks.
- **Theorem 4.** I read U §§1 to 11 for hidden uses of marks or of the rules of F. They occur in U 2.2, in U 2.3 and in the first line of the proof of U 9.7, and nowhere else. The definition of a table in U §1 is that of B.
- **Corollary 5(a) to (c).** For r(k) = 2^⌊k/2⌋ the choice m = ⌊k/2⌋+2 and k ≥ 2j+4 works, with equality k − m = j at k = 2j+4. The step S(2k) ⇒ S\*(k) agrees with the definition of S in §1 of the two-tests note, also for the last kept mark. Part (c) is Gödel's theorem with Con(ZF) → Con(ZFC).
- **Corollary 6.** In the Θ-note, rules and marks enter only through U 2.3, in its Theorem 6.1, with k of the same form. Lemma 1.1(b) there uses only the definition of a frame.
- **Proposition 7.** The color "equal" needs five marks. In the case "below" the mark q between b and c exists because every other element is kept. M\* is applied to x_bc only if c is not the last mark of the table, and it is used only then. The case p = a is treated apart, as it must be, since a is not in the homogeneous set.
- **Script.** I read it and ran it again. The output is the same as in §8. It tests what §8 says, and no more.
- **A small script of my own.** On the classical tables with 2^3 to 2^10 elements, for 32000 random triples of elements A, Z, Y, I tested these equations on all levels, the top included: the level and the action of A∗Z, R(Y(A(i))) = Y(A(Z(i))) for R = Y∗(A∗Z), (R▷A)R = RA, the fixing clause for R▷A, and (R▷A)(R▷A)(i) = R(A(A(i))) for levels i that R fixes. There were no failures. These tables contain no rows as Lemma 2 needs them, so this tests the equations and not the lemma.

## Not checked

- I read U §§1 to 11 for the uses of the rules and of marks. I did not referee its §§3 to 10 again. The same holds for §§1 to 6 of the Θ-note. Their status is taken over.
- The standard translation of ZFC proofs into ZF proofs is taken on trust, as the note says.
- B Theorem 3(b) and Theorem 4 are cited in §§1, 6 and 7 as background. I read their statements only.
- No literature was looked up. No Lean file was read.

## Findings

1. Place: §5, Corollary 5(d), "no function that ZF proves total bounds f_r", and in its proof "Let h be a function that ZF proves total" and "u provably total in ZF".
   Problem: the word "computable" is missing. Without it the statement is false. Let u(k) be the least number of levels of a table for V_r(k) if there is one, and 0 otherwise. This function is defined by an arithmetic formula, and ZF proves that it is total. If V_r is true, then u = f_r, so u bounds f_r. The proof needs "h(x) is defined" to be a Σ⁰₁ sentence, and that fails for this u. U 11.3, which the proof follows, does say "computable".
   Repair: write "no computable function that ZF proves total, that is, no function given by a program that ZF proves to halt on every input, bounds f_r". Say the same of h and u in the proof. With this the proof is correct: h is computable if u is, its totality is provable, and x = i gives the contradiction.

2. Place: Corollary 6, last sentence of the statement. (Wording only.)
   Problem: "The same holds for ZFC, and for ZFC with a proper class of Mahlo cardinals" does not say which function takes the place of g.
   Repair: for ZFC it is g_C of Corollary 6.4 of the Θ-note. For Mahlo cardinals, first translate the proof into one in T_∞ by Corollary 6.5 there, and then apply g_∞.

I found no other gap, and no counterexample to a lemma.

## What the result depends on

- `results/f/partial-domain-variants/README.md`, facts (A1), (A2), (A4): checked by a second reader.
- `results/f/full-domain-triples/two-copies-uniform-proof.md`, §§1 to 11: checked by a second reader.
- `results/f/full-domain-triples/f-finite-subtleties-lemma.md`, for Corollary 6 only: checked by a second reader, assuming the standard translation of ZFC proofs into ZF proofs for its Corollaries 6.3 to 6.5.

All these readers are the same model as the writers.
