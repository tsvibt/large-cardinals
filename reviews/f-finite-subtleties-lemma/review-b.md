# Report: The finite subtleties as one cheap sentence

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from [the note](../../results/f/full-domain-triples/f-finite-subtleties-lemma.md). The note was not yet committed. The text read has SHA-256 beginning `ff67bd02f9c6`. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b, a separate job that took no part in the work
other vendor: no; writer and reader are the same model and may share blind spots
claim: Let Θ say, in the interpreted universe, that for every positive m every m-list on κ has a homogeneous set that is stationary in κ. There are fixed e₀ and c₀ such that PA proves: for every table and every H ≥ 2e₀+12, D^−_Θ closes at cost c₀ at height H. So the soundness theorem 9.7 of [the source note](../../results/f/full-domain-triples/two-copies-uniform-proof.md) (called U) holds for 𝒜+Θ with the stated parameters, and 𝒜+Θ proves that the constructible sets of the smaller segment satisfy "above every ordinal there is a δ that is m-subtle for every positive m". Corollaries 6.3 to 6.5 were read too.
verdict: holds as written

I found no false step and no gap. The findings below are four remarks on wording. None changes a statement, a rank, a cost or the order of the argument. I did not open the other reader's report.

## Checked

I read the whole note, U §§1 to 11, and the earlier draft on the finite subtleties. I worked out each step of §§1 to 6 again by hand.

**Definitions and ranks.**

- "Pair" depends on T only through position r, and T_r enters only in the last clause of a witness at position r. So raising is right.
- D^±_φ has rank at most 2e+6 = r−2. The command in 2.1 has rank at most 2e+7 = r−1. α has rank r+1 and Kα has rank r+2. C has rank r+3, which is H−1 when H = r+4. So the bound H ≥ 2e+12 is used exactly, with nothing to spare.
- The constants 𝔠, 𝔡 move with the action in every command. This is how U treats them, and 1.1, 2.1 and 3.1 all need it.

**Lemma 1.1.** Covariance: J▷P is permitted because J(p_𝔠) ≥ p_𝔠 > B_H. The image of x' is the image of the copy, by the slot law and (J▷P)J = JP. For q=0, clause 1 follows from O_r ≤ O_H and P(O)→T^0.

**Lemma 1.2.** I looked for a place where the last column E has to stay visible. There is none. Q comes from position 7, sends T^m below Q(E_0), and Q(O) equals E in positions 0 to 6. That is what G, of rank 6, reads. Q need not fix 𝔡, and the text does not claim it. The composition O→T^0→E uses only positions up to 7, and it needs O_r < T^0_0, which clause 1 gives.

**Lemma 2.1.** The anchor may differ from the two copies of the frame. Only P(𝔠)=𝔡 and the witnesses are used, so this does no harm. The direction Ix ⪯ Qx' is right: both sides are slots of x̄ at time Q(T_0) under IQ = QP. Only positions below r of Q(T) are used. The case of rank 0, where there is no witness, is covered by the last sentence of U 4.1.

**Corollary 2.2.** An agreement sentence has the free names x, x', which the condition holds fully qualified. The cost does not depend on H, because every lemma of U §9 has its cost in terms of e alone.

**Lemma 3.1.** An action J that is allowed at the raised entry Z_{R+2} is allowed in C, which has rank R+2. Kα(i+1) moves along J, since J(Z_{R+1}) is visible. All numbers used are at most n, so they are present. Labels at height H−1 are never compared.

**Section 4.** Smallest cases and internal quantifiers:

- m=1 and ℓ=0. Here f({β}) is compared with g(∅)∩β, and the cut at κ in (4.c) is needed and is there.
- ℓ>0. The minimum of s∪{β} is the minimum of s, so homogeneity for g gives homogeneity for f below min(s∪t).
- A nonstandard m is allowed. Maxima and minima of internally finite sets are all that is used.
- κ may be singular in V. Nothing in §4 or in 6.2 uses regularity of κ in V. Regularity is proved in the constructible universe only.
- Section contains κ, and is never copied. Update is copied with t free and without 𝔠, 𝔡.
- Absoluteness in 4.1, item 1: the cell c' with x◁c'<t exists by U 10.2 and, for 𝔡, by (A5). Restricting a bad row or a bisimilarity to labels below c' keeps its property, because members of a label lie in lower cells or are numbers.

**Section 5.** The order of choices has no circle: refutations first, then e₀, then r and H. In step (2) the commands α(i) and Kα(j) pass along the chain and survive the actions of 1.2, since they are covariant tests of rank at most H. In step (3) all three commands hold at one column of the frame, which is available. The case n=0 is excluded by α(0) and Kα(0) at once.

**Section 6.** The sum in 6.1. Lemma 6.2: only the finite tuple, not the stationary set, goes to the constructible sets; the formula θ(t;α) has no constant, and α has a label below 𝔠. Regularity: the list on the range of h is a list because ξ<μ<h(ξ). In 6.5 both cases of the list (singular β, and regular β that is not Mahlo) give the contradiction. The values are nonempty, so the tags separate the cases.

The definition of m-subtle in §6 agrees with [the definition page](../../definitions/n-ineffable-and-n-subtle.md).

**Computations.** I wrote a small scratch script. It is not in the repository.

1. Facts (4.b) and (4.c) on finite stand-ins: κ=3, 4, 5 and λ=κ+1, all arities from 1 to κ, 18,000 random pairs of lists. Every homogeneous subset of the new reservoir was homogeneous for the old list. The hit was kept in all cases. When the agreement of g' with g was dropped, the hit was lost in 15,114 of 18,000 cases, so the test can fail. Stationarity was not modelled.
2. Lemma 3.1 in the smallest case R=0, for the family of all strictly increasing maps that send no level down, in place of 𝓜. The tests were thresholds "T_0 ≥ a_i", with the a_i chosen as large as C allows. In 15,309 cases α(0) and C held. In no case did Kα(n) hold as well when a chain of n edges fits. In 1,512 cases it did hold when no such chain fits. So the hypothesis "n is present" does real work.
3. The ranks above for e<500, and n(ρ+1)+4ρ+10+2n ≤ (n+4)(ρ+3) for n<1500.
4. I ran the check script of U, [check-two-copies-uniform.py](../../results/f/full-domain-triples/check-two-copies-uniform.py), again. It reports no failure. The note itself has no script.

## Not checked

- U was read again but not refereed again. Its own reports cover it.
- The refutations behind e₀ and c₀ are not written out in the note, and I did not write them out. I checked that each fact in 4.3 is a theorem proved from finitely many axioms and agreement sentences.
- The translation of ZFC proofs to ZF proofs by way of the constructible sets is taken on trust. So are: finite sets of ordinals are constructible, and the constructible sets of a model of ZF satisfy ZFC. I looked up nothing on the web.
- No frame was computed. I know of no table small enough to test 1.2 or 2.1.
- §6 mentions section 7 of the two-copies draft. I did not read that section.

## Findings

All four are remarks on wording.

1. Place: §5, step (1), and fact (4.d).
   Problem: α(0) and Bad(𝔠,x,0) use "0" as if 𝓛 had a name for it. It has none. To apply 2.2 one needs a number name i in the condition, with the test Zero(i).
   Repair: say that i is a new name with the value 0 and the requirement Zero(i). The number 0 is present and fully qualified at every time, so this costs nothing. U 9.4, step (1), does the same.
2. Place: §5, step (2), the sentence "Then U 5.2 gives α(j) at cost c+1, which Kα(j) excludes."
   Problem: a second use of U 5.2, which turns this closure into C, is only announced at the start of the paragraph.
   Repair: add "so C holds at cost c+2".
3. Place: 6.2, "For β<κ the set C∖β is a club, so A∩C has elements above β."
   Problem: C∖β may contain β itself.
   Repair: write C∖(β+1), or "elements not below β". Unboundedness follows either way.
4. Place: 4.1, item 1.
   Problem: the cell c' for the restricted rows must not be bottom. The text says so for 𝔠 and only by "the same holds" for 𝔡.
   Repair: none needed. A cell that is above another cell is not bottom, by (A1).

## What the result depends on

- [U, the two-copies lower bound for F as one proof in PA](../../results/f/full-domain-triples/two-copies-uniform-proof.md), §§1 to 11: checked by a second reader. All its readers are the same model as its writer, the writer of this note and this reader.
- For 6.3 to 6.5 only: the standard translation of ZFC proofs into ZF proofs, which is cited and not proved in the repository's checked texts.
- Not used: the draft on all finite subtleties, whose ideas are proved again here, and section 7 of the two-copies draft.
