# Report: The two-copies lower bound for F as one proof in PA (reader c, the repaired text)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [two-copies-uniform-proof.md](../../results/f/full-domain-triples/two-copies-uniform-proof.md) at commit 679d8ecd366d. The SHA-256 of the text read begins with cbab14b6284a. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader c, a fresh job. It wrote no part of the note and opened reports a and b only after its own reading was finished
other vendor: no. The writer, the job that made the repairs, readers a and b, and this reader are all the same model, so they can share blind spots
claim: There is a primitive recursive g such that PA proves, as one sentence: for every code p of a ZF proof of a Σ⁰₁ sentence s and every w with Check_F(g(p),w), s is true. If s is "there is y with θ(y)", θ bounded and relational, a witness y lies below the number of levels of w, the top not counted. Here g(p) = H+1+(m+3)(2H+4), H = 2n+12, m = (n+4)(3n+7), and n is the size of the translated refutation.
verdict: holds as written

The verdict covers sections 1 to 11. It does not cover the claims of section 12. The table gives each part its own verdict.

## Verdict for each part

| part | verdict |
|---|---|
| §§1 to 3: tables, columns, the fresh edge, frames, numerical support | holds as written |
| §§4 and 5: tests, commands, compression and its cost | holds as written |
| §6: labels, Lemma 6.1 | holds as written |
| §7: signs, Lemmas 7.1 to 7.4 | holds as written |
| §8: records, Lemmas 8.1 to 8.6 | holds as written |
| Remark 8.7: the first game, and Z from it | holds as written |
| §9: the theory 𝒜, the rules, Lemmas 9.1 to 9.6, Theorem 9.7 | holds as written |
| §10: Z and ZF inside 𝒜, Proposition 10.4 | holds as written, as an argument by templates. No program for the translation was written by anyone |
| §11: Theorem 11.1, Corollaries 11.2 and 11.3 | holds as written |
| §12, ZFC | could not be checked here. It uses a standard fact, a translation of ZFC proofs through the constructible sets, which the note cites and does not prove. I did not look it up |
| §12, a proper class of Mahlo cardinals | could not be checked. It rests on section 7 of the two-copies draft, which I did not referee |
| §12, the finite subtleties | no proof is claimed. The one lemma named there is open |

## Checked

I worked out every step of §§1 to 11 again by hand. These are the places where I tried hardest to break the text.

- **Lemma 1.2.** The action J▷K depends on the chosen words. Only the two stated facts are used later, and both hold for every choice, also for a = 0 and for J(a) = s.
- **Lemma 2.2.** The level of R_i is A(S_i), which lies strictly between b and c because i ≥ 1. The strict step P_i(T_i) < T_{i+1} needs D_i(M_{i+1}) below the top, and this holds also for i = 0. The count 2H+4 is right.
- **Lemma 2.3.** The witness of eligibility is not permitted before the last action L. After it, all of L▷P, L▷Q and the new edges are permitted or available, because L(B_0) > B_H.
- **Lemma 3.1.** The witness Q from B to T is used only through 1.2. The transported witnesses fix everything below T_0.
- **Lemma 5.2.** The argument moves the whole frame by JQ: the two copies, the retained sources, and the records made from them. The record goes to the record of the moved source, so the values agree. The case m = 0 is fine.
- **§6.** Each filter looks only at the candidate, at lower cells at the same time, and at later times. The case where an action fixes the time t and still moves t₁ and t₂ is covered: the slot is then the label itself, and the condition is one on its own table.
- **Lemma 7.2.** I computed the costs again. They are m+2 for both signs and m+3 for both rejections, also for two parts of different cost. The step to m+1 in (3) needs m ≥ 1, which holds because the base cost is 1.
- **Lemma 7.4.** Only the middle pair and the last pair have to be low-qualified.
- **Lemmas 8.1 and 8.2.** An action L that fixes everything below a_c can raise p_c when p_c = a_c. In both lemmas the inclusion of ranges goes in the direction that is needed.
- **Lemma 8.3.** I = Q▷W fixes everything below T_0, so it fixes the source and the cell, and it moves T on positions 0 to 5 to QW(A). That is enough for commands of ranks 3 and 5.
- **Lemma 8.5.** In (a) the order of times is T^0_0 < T^+_0 < C_0 < W(T^0_0). In (b) the parameters agree because the values of x⃗ at T_0 are Qx⃗ and IQ = QW. All tests that pass from Q(A') to Q(C) have rank at most b.
- **Lemma 9.4.** The rank of C is one more than the rank of Kα. The list with one raised entry is exactly what makes J an allowed action for C. It ends below the next column, so Lemma 4.1 applies. The induction on k is on a decidable statement about one table, so n may be nonstandard.
- **Lemma 9.5.** Only positions below r = 2e+8 are used. The step fails if 𝔠 or 𝔡 occurs in θ, and the axiom excludes that.
- **Theorem 9.7.** The largest leaf cost is 4ρ+10+2n. The sum is m−2. Formula (11.1) is (9.8) written out.
- **§10.** Both directions of (10.1), invariance of well-foundedness, every axiom of Z, and the relativization to 𝔠. In Lemma 10.3, (A5) is used twice, each time for a formula without 𝔠 and 𝔡 whose parameters lie below 𝔠. Replacement follows for a formula that is functional on the given set, as the note says.
- **Base theory.** For a given table, "closes at cost m" is primitive recursive, since all frames, labels and values over the table are bounded. So every induction is on a primitive recursive statement with parameters, or on a Π⁰₁ statement. PA proves all of it. No infinite structure is used, and no instance of F other than F(g(p)).

**Definitions.** F(k) in §1 agrees with [the page for F](../../principles/f.md). The row of rule 2 may depend on d in both texts.

**Script.** I read and reran [the check script](../../results/f/full-domain-triples/check-two-copies-uniform.py). It ran in 0.7 seconds without a failure. It tests what §13 says and nothing about labels, records or frames.

## The gaps named in reports a and b

I read the reports and §14 after my own pass, and went back to each place.

| gap | closed by the present text? |
|---|---|
| "x is a number" hid a quantifier over cells (a1, b1) | yes. It is now the atom x =_N x. The new clause in (A1) is true and lies in 𝔅. So Lemma 9.2 covers the number axioms, N_θ and the places in 9.4. §10 gets from the clause what it needs: a number has the bottom cell, and every other label fails x =_N x |
| Remark 8.7 used a cell that its game forbids (a2, b2) | yes. The new cell has p_d = T^0_0 < T^1_0 = a_d and lies above all coordinates at T^0. The larger constant gives the sum m−1, so (9.8) still suffices |
| recursion clauses without bounds (b3) | yes. The bounds are true of ordinary addition and multiplication, and §10 uses them correctly |
| (∃−) without a label name (a3, b4) | yes. A new name gets the value 0 or **0**, which is present and fully qualified at every time. The same device covers cuts |
| Lemma 9.6, case 2 (a4) | yes. Lemma 9.2 is no longer applied to a formula that contains φ |
| size of π (a5) | yes. The three bounds used in 9.7 follow from the definition |
| number of levels (b5) | yes |
| letters (a6, b6) | yes. I found no place where the renaming changed a meaning |

I found nothing wrong in what was added.

## Findings

None that needs a repair. One remark, which changes nothing:

1. Place: §11, the form ŝ.
   Problem: when terms are replaced by graphs, the number y has to bound the values of the terms as well as the witnesses. The text says only "witnesses".
   Repair: none needed, if the values of terms are counted among the witnesses, as is usual.

## Not checked

- Hu's preprint. I did not open it. The comparison with Hu in §0 is taken on trust. The proof does not use it.
- The translation of proofs in 10.4 as a program, and the standard facts behind it: turning a Hilbert proof into a refutation with cut, and the normal form of a Σ⁰₁ sentence, both inside PA.
- The remark in §13 that induction for Σ₁ formulas should be enough.
- The claims of §12, as the table says.
- The Lean package. I did not compare it with the note.
- No label, record or frame has ever been computed. §§4 to 9 rest on reading by hand.

## What the result depends on

The main theorem uses only the statement of F. The claims of §12 depend on [the two-copies draft](../../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), [the audit](../../results/f/full-domain-triples/reports/F-lower-bound-audit.md) and [the finite subtleties draft](../../results/f/full-domain-triples/drafts/F-all-finite-subtleties.md), which are drafts.
