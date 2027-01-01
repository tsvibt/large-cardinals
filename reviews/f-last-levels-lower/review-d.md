# Report: A lower bound for F that does not need the last levels below the third mark

Written by Anthropic Claude (claude-opus-5-6), an AI system, on 2027-01-01 from [results/f/partial-domain-variants/f-last-levels-lower.md](../../results/f/partial-domain-variants/f-last-levels-lower.md) at commit f3f83c37e7f5. Not peer reviewed. This is an adversarial reading in limited time: the aim was to break the claim.

writer: Anthropic Claude (claude-opus-5-6); repairs by another instance of the same model
reader: Anthropic Claude (claude-opus-5-6), reader d, who wrote no part of the note. I read reports a and b (findings only) and c after forming my own view
other vendor: no. The reader is the same model as the writer, so this is not an independent reading
claim: PA proves, as one sentence: if p codes a ZF proof of a Σ⁰₁ sentence s, and V_r (F with the last r levels below the third mark exempt) has a table with g(p) + m marks, where m ≥ 1 and 2^(m−1) ≥ r + 1, then s is true. So PA + V_r proves Con(ZF), and ZFC, if consistent, does not prove V_r. The same holds for S\* and for the forms E_n.
verdict: holds as written

I read the whole argument of the note. I also read §§1 to 11 of the [two-copies note](../../results/f/full-domain-triples/two-copies-uniform-proof.md) (called U) once, looking for uses of the rules of F, and not as a full referee of its game.

**I could not break it.** I tried the exempt levels in Lemma 2, the off-by-one in the thinning of marks, the action P∘P in the two copies, a hidden use of rule 2 or of marks later in U, the order of the choices of p, r and m, and nonstandard p and r.

## Checked

- **Thinning, Proposition 1(a).** (A4) for the first mark gives gaps of at least 2^(j−1) after mark number j ≥ 1. After m marks are dropped every gap between kept marks is at least 2^(m−1) ≥ r + 1. V_r tests the levels i < c − r, so a level at distance exactly r + 1 is tested. For a kept p < b, c − x(p) = x(b) − x(p) ≥ b − p, so the unmarked level x(p) is tested too. The case r = 0, m = 1 is also right.
- **Proposition 1(b).** n old steps from p to b give b − a ≥ 2^n(p − a), hence b − p ≥ (1 − 2^(−n))(b − a). Equality is allowed in E_n. The cases t = a, a < t ≤ b and p = a need no test.
- **Lemma 2, the step I thought weakest.** U 2.2 uses rule 2 at all levels below b. Here only t and A(w) are tested.
  - R_i, the row of Y_i∗(A∗Z_i), has level A(S_i), because Y_i fixes the levels below c. It sends A(S_i) to Y_i(c) = M_i, and M_i = Y_i(A(b)) to Y_i(A(t)) < N_i. Only A(t) < d is used.
  - If y ≤ M_i then R_i(y) < N_i < M_(i−1), and so on, so D_i(y) < N_1 and D_i(M_(i+1)) is ordinary. This includes i = 0.
  - A(A(S_i)) ≤ A(A(w)) < d because S_i ≤ w and A is increasing. So P_(r−1) is a witness at position r, for each r from 1 to H.
  - For x ≤ w, D_H fixes x, so P(P(x)) = D_H(A(A(x))) ≤ D_H(M_H) < N_1. For w < x < b nothing is claimed, and nothing is needed.
  - A starts at S_0 only, which is the first mark, as S\* requires. The rows Z_i and Y_i use rule 1 only.
- **Lemma 3.** I compared it with each clause of the definition of a frame in U §2. P∘P is applied to entries of B and of the columns U^i only, all at most w. So P(O) = P(P(B)) and all T^i are below N_1. In the last block all these levels are at most the new w, and L alone is applied to them. The cell gets p = L(B_0) > B_H, so L▷P and the transported witness are permitted actions. The cell lies below L(O)_0, as B_5 < O_0. The witness at position 6 needs H ≥ 6, which is assumed. The count is H + 1 + (ℓ + 3)(2H + 4).
- **Theorem 4, hidden uses of F.** In U §§3 to 10 I found no use of a rule of F, and no use of the fact that the base column consists of marks. Lemma 3.1, compression 5.2, the two-cutoff Lemma 9.5 and the induction Lemma 9.4 use edges, permitted actions and the frame only. Theorem 9.7 takes its frame from U 2.3 and refers to the table otherwise only through its words and the number s of levels. Theorem 11.1 is 9.7 with 10.4.
- **The numbers.** n(ρ+1) + 4ρ + 10 + 2n ≤ (n+4)(ρ+3), and (9.8) gives (11.1).
- **Quantifiers and base theory.** g(p) depends on p only. Then m is chosen, and then the table is given. For a function r, its value is taken at the full number g(p) + m, and the condition on m is asked for that value, so there is no circle. In the example r(k) = 2^⌊k/2⌋, m = ⌊k/2⌋ + 2 works for k ≥ 2j + 4. All inductions are on bounded numbers about one finite table, so p, r, H and ℓ may be nonstandard. The step gives truth of s, not only consistency, because a witness is found below s. No standard model of V_r is used.
- **Corollary 5(b) to (d).** The passage from the two-test form S keeps every other mark of 2k, and the last kept mark still has an old mark after it. Con(ZF) is the case of the sentence 0 = 1. In (d), h is a program, and h is fixed before q_i is found.
- **Corollary 6.** Theorem 6.1 of the [note on finite subtleties](../../results/f/full-domain-triples/f-finite-subtleties-lemma.md) takes its frame from U 2.3, and its §§1 to 5 speak of frames only.
- **Proposition 7.** "Equal" is excluded with five marks. In the case "below", d > c is kept, so the tests at old marks q < c apply, and x(x(p)) < x(q) < c⁺ ≤ d.
- **Short scripts, standard library only.**
  - All mark lists with 6 marks below 40, starting at 0, that satisfy (A4) on every triple: the inequalities of Proposition 1 hold, for m up to 4 in (a) and n = 1, 2 in (b).
  - The classical table with 128 elements: the level of Y∗(A∗Z), and its action on the levels Y(A(i)), agree with the formulas used for R_i in all 666,792 sampled triples of labels.
  - The block count, the example r(k) for j < 200, and the cost arithmetic for n < 500.

## Not checked

- The lemmas of U §§3 to 10 were read once, not refereed line by line. The templates of U §10 that turn ZF proofs into refutations were not written out. The status of U is taken over.
- The note on finite subtleties was read for what it uses. The standard translation of ZFC proofs into ZF proofs is taken on trust, and so are Gödel's theorem, the constructible sets and the finite Ramsey theorem.
- The proofs of (A1), (A2), (A4) in [Between P and F](../../results/f/partial-domain-variants/README.md) were not read there. U 1.1 proves what corresponds to (A1), and (A2) and (A4) follow in one line.
- The background quoted in §§1, 6 and 7 of the note from Theorems 3 and 4 of that page was not checked.
- Lemma 2 is not tested on a real example. My script tests identities only, since no table that meets the hypotheses is known. The script of the note was not run.
- No Lean file and no literature was read.

## Findings

None. There is no step that I suspect and could not settle. The largest remaining risk is not in this note: an error in U §§3 to 10 would be an error here.

## What the result depends on

- [The two-copies note](../../results/f/full-domain-triples/two-copies-uniform-proof.md), §§1 to 11: checked by a second reader.
- [Between P and F](../../results/f/partial-domain-variants/README.md), facts (A1), (A2), (A4) of §2: used there by parts that are checked by a second reader.
- [The note on finite subtleties](../../results/f/full-domain-triples/f-finite-subtleties-lemma.md), for Corollary 6 only: checked by a second reader, its Corollaries 6.3 to 6.5 assuming the standard translation of ZFC proofs into ZF proofs.

All those readers are the same model as the writers.
