# Report: A lower bound for F that does not need the last levels below the third mark

Written by Anthropic Claude (claude-opus-5-6), an AI system, on 2027-01-01 from `results/f/partial-domain-variants/f-last-levels-lower.md` at commit 49df9146e90f. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6); the repairs after reports a and b are by another instance of the same model
reader: Anthropic Claude (claude-opus-5-6), reader c, who wrote no part of the note. I read reports a and b only after reaching the verdicts below. The list of changes in §9 of the note names their findings, and I had seen it
other vendor: no. The reader is the same model as the writer, so this is not an independent reading
claim: PA proves one sentence: if p codes a ZF proof of a Σ⁰₁ sentence s, and V_r(g(p)+m) has a witness with m ≥ 1 and 2^(m−1) ≥ r+1, then s is true. So PA + V_r proves uniform Σ⁰₁ reflection for ZF, and ZFC, if consistent, does not prove V_r. The same holds for S\* and for E_n. If V_r is true, no computable function that ZF proves total bounds its least sizes. Corollary 6 extends this to larger theories, and Proposition 7 says what is left when only marks are tested.
verdict: holds as written

This is the first reading of the corrected Corollary 5(d), the reworded ends of Corollary 6 and §6, and the new sentence in §8.

## Verdict per part

| part | verdict | assumed |
|---|---|---|
| Proposition 1 (a), (b) | holds as written | facts (A1), (A2), (A4) of the note "Between P and F" |
| Lemmas 2 and 3 | hold as written | §§1 and 2 of the two-copies note |
| Theorem 4 | holds as written | §§3 to 11 of the two-copies note |
| Corollary 5 (a) to (c) | holds as written | the same |
| Corollary 5 (d), corrected text | holds as written | the same |
| Corollary 6, with the functions now named | holds as written | §§1 to 6 of the note on finite subtleties, and the standard translation of ZFC proofs into ZF proofs |
| Proposition 7, and the reworded end of §6 | holds as written | nothing beyond §2 and the finite Ramsey theorem |
| §8, the new sentence | right, recomputed for 2^3 to 2^8 elements | |

## Checked

- **Does an older step secretly use an exempt level?** No. I read the two-copies note, called U, from §1 to §11.
  - Rule 2 of F occurs in U 2.2 only, in the choice of A. It is used there at three kinds of levels: the mark t, the levels A(S_i), and the levels A(x) for x below b. The last kind can be exempt.
  - Lemma 2 uses the last kind only for x ≤ w. Since A is increasing, A(A(x)) ≤ A(A(w)) < d. This is the test of S\* at the mark w, which is below b.
  - All other rows, Z_i and Y_i, come from rule 1.
  - U 2.3 uses the last clause of 2.2 for levels that were made before the new block. They are at most w.
  - U 9.7 takes the frame from 2.3, and 11.1 cites 9.7. U §§3 to 10 speak of the base column, available columns, words and the two copies. The base column is used as a list of levels. That its entries are marks is never used.
- **Lemma 2, recomputed.**
  - R_i has level A(S_i). It sends A(S_i) to M_i, and M_i to Y_i(A(t)) < N_i.
  - D_i(y) < N_1 for y ≤ M_i, and D_i(M_(i+1)) is ordinary, also for i = 0.
  - P_i(S_j) = T_j for j ≤ i.
  - P_i(T_i) < T_(i+1) uses A(A(S_i)) < d < M_(i+1), which (2) gives because S_i ≤ w.
  - For x ≤ w, D_H fixes x, so P(P(x)) = D_H(A(A(x))) < N_1.
  - A is used with first entry S_0 only. This is the first mark, as S\* asks.
- **Lemma 3, clause by clause against the definition of a frame.** P∘P is applied to entries of B and of the U^i, all at most w. P(O) = P(P(B)) is below N_1. In the last block L is applied to levels at most the new w, P(O) and the T^i included. The coordinate p of the cell becomes L(B_0) > B_H, so L▷P and the witness for eligibility are permitted actions. 𝔠 < 𝔡 holds as B_5 < P(B_0). The blocks number (ℓ+1)+1+1, and with the H + 1 marks of B this is the k of the lemma.
- **Order of the quantifiers between r and the sizes.** The number g(p) depends on the proof p only. Then m is chosen from r, and after that the table is given. If r is a function, its value is taken at the full number of marks, before any are dropped, and the condition 2^(m−1) ≥ r + 1 is asked for that value. So there is no circle. In the example r(k) = 2^⌊k/2⌋, m = ⌊k/2⌋ + 2 gives 2^(m−1) = 2r(k) ≥ r(k) + 1, and k − m = ⌈k/2⌉ − 2 ≥ j for k ≥ 2j + 4. A row may depend on d in V_r, in E_n and in S\*. No step asks for one row for all d.
- **Proposition 1, at the edges.** The smallest gap after m marks are dropped is the one after m_m, at least 2^(m−1). A level at distance exactly r + 1 below c is tested, because the test is for i < c − r. In (b) a level at distance exactly η is tested, and b − p ≥ η is all that is known, so the "≥" in the definition of E_n is needed, and it is there. The case of a t between a and b, and the case p = a, are free.
- **Base theory.** The inductions in Lemmas 2 and 3 and in U 9.7 are about one finite table and bounded numbers. H, ℓ, m and r are variables. If PA proves that r is total, its value at a nonstandard number is a number, and a suitable m exists. So Theorem 4 and Corollary 5(a) are single sentences of PA. In (b), n and the number r are fixed.
- **Corollary 5(b), the two-test form S.** I compared it with §1 of the two-tests note. Every other mark of 2k is kept, starting with the first. Each kept c has an old mark after it, also the last one. Rule 1 for all kept triples follows.
- **Corollary 5(d).** For a program h that ZF proves total, "h(x) is defined" is a Σ⁰₁ sentence. Theorem 4 puts a witness that codes the value below the number of ordinary levels, and dropping marks does not change the table. So h(x) ≤ f_r(q(x)). In the diagonal step h depends only on u and on the list of the q_i, not on q. So there is no circle, and i is found afterwards. f_r need not be monotone. The example u after the proof is right and does not conflict with the corrected statement.
- **Corollary 6.** Theorem 6.1 of the note on finite subtleties takes the frame from U 2.3, with H = 2max(n, e₀) + 12 and m = (n+4)(ρ+3) + c₀. Its test Pair and its §§1 to 5 speak of frames only. Its Lemma 6.2 and Corollary 6.5 are about theories and mention no table. The function for ZFC needs U 9.7 alone. The route for Mahlo cardinals is as its Corollary 6.5 gives it.
- **Proposition 7.** To exclude "equal", five elements are needed, and X has at least that many. In the case "below", d is kept after c, so c is not the last old mark and x_bc passes the tests at marks. Then x(x(p)) < x(q) < c⁺ ≤ d. In the case "above", A(S_i) and A(w) lie above all kept marks between b and c, as the end of §6 says. Both places named there are the only uses of the missing test.
- **Attempts to break it.** H = 1, w = S_H, r = 0, k ≤ 3, c the last mark, p = a, r so large that V_r tests nothing at the given size (then the condition on m fails, as it must), and nonstandard r. None gave a counterexample.
- **A small script of my own.** On the classical tables with 2^3 to 2^8 elements I computed the order of §2 from its equation. It agrees with the usual levels up to 16 elements. From 32 on the label 1 breaks it, and from 64 on other labels do as well. From 2^4 to 2^8 elements the numbers of triple rows (2, 7, 13, 22, 32), of pairs A, Z (0, 0, 1, 7, 22) and of pairs with A(t) ordinary (0) agree with §8.

## The findings of reports a and b

Read after the verdicts above.

| finding | closed? |
|---|---|
| a1 and b1: Corollary 5(d) false without "computable" | yes. The statement and the proof both say it, and say what it means |
| a2: the missing test is used at two places | yes, both are named, and there is no third |
| b2: the functions for ZFC and for Mahlo cardinals | yes, and they agree with the source |
| the reviser's own addition to §8 | right, see above |

## Not checked

- U §§3 to 10 and the note on finite subtleties, §§1 to 5, were read for what they use. Their lemmas were not refereed again, and their status is taken over.
- The standard translation of ZFC proofs into ZF proofs, Gödel's theorem, the constructible sets and the finite Ramsey theorem were taken on trust.
- The background quoted in §§1, 6 and 7 from "Between P and F", Theorems 3 and 4, was compared with the statements there. Its proofs were not refereed.
- I read the script of the note and did not run it. My own script repeats a part of its counts. Neither tests Lemma 2, since no table that meets its hypotheses is known.
- No literature was looked up and no Lean file was read.

## Findings

None in the mathematics. The status line of the note said that the repaired passages had not been read. It is brought up to date with this report.

## What the result depends on

- `results/f/full-domain-triples/two-copies-uniform-proof.md`, §§1 to 11: checked by a second reader.
- `results/f/partial-domain-variants/README.md`, facts (A1), (A2), (A4): used by parts that are checked by a second reader.
- `results/f/full-domain-triples/f-finite-subtleties-lemma.md`, for Corollary 6 only: checked by a second reader, its Corollaries 6.3 to 6.5 assuming the standard translation of ZFC proofs into ZF proofs.

All those readers are the same model as the writers.
