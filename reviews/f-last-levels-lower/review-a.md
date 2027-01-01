# Report: A lower bound for F that does not need the last levels below the third mark

Written by Claude (claude-opus-5-6) on 2027-01-01 from results/f/partial-domain-variants/f-last-levels-lower.md, which was not yet committed when it was read (the branch stood at commit e1f89bf68d8d; the file read has a SHA-256 that begins dd52926b3926). Not peer reviewed.

writer: Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), a fresh reader who took no part in the note and saw no other report on it
other vendor: no. The reader is the same model as the writer, so this is not an independent reading
claim: PA proves, as one sentence: if p codes a ZF proof of a Σ⁰₁ sentence s, m ≥ 1, 2^(m−1) ≥ r + 1, and V_r(g(p) + m) has a witness, then s is true. The same holds for S\* and for E_n. Hence PA + V_r proves uniform Σ⁰₁ reflection for ZF, and ZFC does not prove V_r if ZFC is consistent. The same bounds hold for the larger theories of Corollary 6, assuming the standard translation of ZFC proofs into ZF proofs.
verdict: holds with repairs named

The claim above, and every statement except Corollary 5(d), holds as written. Corollary 5(d) is false if it is read literally, and needs the word "computable" (finding 1). No other argument rests on it.

## Checked

I read the whole note, U §§1 to 11, the definitions and §§3 to 5 of B, and §6 of the Θ-note, and recomputed the following by hand.

- **Proposition 1(a).** (A4) for m_0 < m_j < m_(j+1) needs a row for this triple, which rule 1 gives. The gaps m_(j+1) − m_j ≥ 2^(j−1) start at j = 1, so after m marks are dropped every gap is at least 2^(m−1). Both tests of (1) then lie at levels below c − r. The row may depend on d in V_r and also in S\*, so no quantifier is exchanged. For r = 1, m = 2 is enough.
- **Proposition 1(b).** The marks 0, n, …, n(k − 1) number k, and the first mark is kept. A kept p strictly between a and b has n further old marks up to b, which gives b − p ≥ (1 − 2^(−n))(b − a). The test at the unmarked level x(p) is allowed, because E_n tests all levels at distance at least η below c. If t lies between b and c, then c − t ≥ t − a > η.
- **Lemma 2.** All rows used exist: S_i ≤ w < b < t, and c < M_i < N_i. A is used with first entry S_0 only. I recomputed the level and the two values of R_i, the bound D_i(y) < N_1 for y ≤ M_i, the equations P_i(S_j) = T_j, the strict step P_i(T_i) < T_(i+1), and the last clause. Each strict step compares images where the larger one is ordinary. The exempt levels are not touched.
- **Lemma 3.** In each of the three uses, every level to which P, P∘P or L is applied is an entry of an older column or of 𝔠, hence at most the last mark used. The base column of Lemma 2 is always the first H + 1 marks, so S\* is enough. The result meets each clause of the definition of a frame in U §2, including P ∈ 𝓜, eligibility with a witness in 𝓜, P(O_H) < s and 𝔠 < 𝔡. The count of blocks is (ℓ + 1) + 1 + 1.
- **Theorem 4.** I read U §§3 to 11 for any use of marks or of a rule of F, and also searched the text for the words. The only entry is U 2.3, in the proof of 9.7. The name Check_F in 9.7, 11.1 and 11.3 serves only to give the frame. The order of quantifiers is right: g does not depend on the table, and the frame is found in the given table.
- **Base theory.** H, ℓ, r and m are variables. The inductions (on i ≤ H in Lemma 2, on the number of blocks in Lemma 3, on the nodes of the refutation in U 9.7) are about one finite table and are available in PA. Nothing is done separately for each standard number.
- **Corollary 5(a), (b), (c).** For a function r the value is taken at the full number of marks, and this matches the use of Proposition 1(a). In the example, ⌈k/2⌉ − 2 ≥ j for k ≥ 2j + 4. S(2k) ⇒ S\*(k) keeps the first mark, and the needed old mark after c exists. (c) is Gödel's second theorem with the relative consistency of ZFC.
- **Corollary 5(d).** The diagonal argument is right for computable functions. f_r need not be monotone for it.
- **Corollary 6.** Θ-note 6.1 uses the table through U 2.3 alone, with k of the same form. A search of its §§1 to 6 finds no use of marks or rules elsewhere.
- **Proposition 7.** The color "equal" needs five elements to be excluded. In the color "below" an old mark q between kept b and c exists, and the test at q gives x(x(p)) < c⁺ ≤ d. In the color "above", (3) is the color itself.
- **Attempts to break it.** I tried H = 1, k ≤ 3, w = S_H, p = a, c the last mark, r = 0 and r growing with k. None gives a counterexample.
- **Script.** I read f-last-levels-lower.py and ran it again. It prints the nine lines of §8 exactly. It tests what §8 says, and no more.

## Not checked

- U and the Θ-note were taken with the status they have. I read U §§3 to 11 for what they use and did not verify its lemmas again. Of the Θ-note I read §6 and searched §§1 to 5.
- The finite Ramsey theorem, Gödel's theorem, the constructible sets and the translation of ZFC proofs were taken on trust. Nothing was looked up on the web.
- The lemmas of B that are only quoted for comparison (bounds for S₁ and M).
- No table that satisfies the hypotheses of Lemma 2 is known, so the lemma has no computational test.

## Findings

1. Place: §5, Corollary 5(d), "no function that ZF proves total bounds f_r", and the first line of its proof.
   Problem: this is false for functions given by arbitrary formulas. Let u(k) be the least number of ordinary levels of a table for V_r(k) if there is one, and 0 otherwise. ZF proves that u is total, and u bounds f_r when V_r is true. The proof needs h and u to be computable: it uses that "h(x) is defined" is a Σ⁰₁ sentence. U 11.3 has the word.
   Repair: write "no computable function that ZF proves total", meaning a program that ZF proves to halt on every input, and say the same of h and u in the proof.

2. Place: §6, last paragraph, "the proof of Lemma 2 breaks at one place, A(A(S_i)) < d".
   Problem: a matter of wording. The same missing test, A(A(w)) < d, is also used in the last clause of Lemma 2, and Lemma 3 needs that clause for P∘P.
   Repair: say that one test is missing, x(x(p)) < d, and that it is used twice: in the strict step and in the last clause.

## What the result depends on

- results/f/full-domain-triples/two-copies-uniform-proof.md, §§1 to 11: checked by a second reader.
- results/f/full-domain-triples/f-finite-subtleties-lemma.md, for Corollary 6 only: checked by a second reader, assuming the standard translation of ZFC proofs into ZF proofs.
- results/f/partial-domain-variants/README.md, facts (A1), (A2), (A4): checked by a second reader.

All those readers are the same model as the writers.
