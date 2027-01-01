# Report: the finite subtleties as one cheap sentence

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/f/full-domain-triples/f-finite-subtleties-lemma.md` at commit f3f83c37e7f5. Not peer reviewed. This is an adversarial reading in limited time: the reader looked for a way to break the claim.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a third reader who did not write the note or the two earlier reports
other vendor: no. Writer and all readers are the same model
claim: There are fixed e₀ and c₀ such that PA proves: in every table for F, at every height H ≥ 2e₀+12, the rejection of Θ closes at cost c₀ (Theorem 5.1). Here Θ says that for every positive number m every m-list on the smaller height κ has a homogeneous set that is stationary in κ. So Θ can be added to the base theory 𝒜 with an explicit bound (Theorem 6.1). The larger theory proves that the constructible sets of the smaller segment satisfy "above every ordinal there is a δ that is m-subtle for every positive m" (Lemma 6.2). By the standard translation of ZFC proofs into ZF proofs, PA proves that F implies uniform Σ⁰₁ reflection for ZFC with that sentence, for ZFC, and for ZFC with a proper class of Mahlo cardinals (6.3 to 6.5)
verdict: holds as written

I read the whole argument of [the note](../../results/f/full-domain-triples/f-finite-subtleties-lemma.md), sections 0 to 8. I also read the whole of the note it rests on, [the two-copies note](../../results/f/full-domain-triples/two-copies-uniform-proof.md), called U here. I checked U line by line only where the new proof uses it.

**I could not break it.** I tried the copying of a late label (Lemma 1.2), the agreement of copies (Lemma 2.1), the descent with a nonstandard arity (Lemma 3.1), the set calculation at arity 0 and 1, the order in which the constants are chosen, and the passage to L. I formed this view before I opened reports a and b. I had read their summary first, because it holds the exact claim, so I knew their verdict.

## Checked

By hand, in the order in which I thought a fault most likely:

1. **Lemma 1.2, the late label.**
   * The anchor of Pair has height r, and the chain has height H. Only the witness at position 7 is used, and r = 2e+8 ≥ 8 for every e, also for e = 0.
   * The composed witness for (O,E) exists position by position. It fixes everything below O₀, so it is permitted, because an anchor has O₀ > B_H.
   * The smallest case m = 0 works: the chain is cut at T⁰, and Q(T⁰_H) < Q(E₀) is visible.
   * The label z̄ sits at time E₀ = Q(O₀) and in the cell Q𝔠 = 𝔠. Its full qualification needs positions 0 to 6 only.
   * The constants of the frame move to Q𝔠 and Q𝔡. The new anchor action Q▷P sends the first to the second, so the anchor and the frame agree on 𝔡 after the move.
   * G for z' passes from Q(P(O)) to Q(T⁰) by clause 2 of the definition.
2. **Lemma 1.1.** Covariance with the anchor behind "there is": the slot identity JP = (J▷P)J is what makes the image of a copy the copy of the image. Raising touches clause 2 at a = r only. For q = 0 the copies of the frame are an anchor.
3. **Lemma 2.1.**
   * The identity IQ = QP, the direction Ix ⪯ Qx', and the qualification of y⃗ at Q(T) through Q▷Q are right.
   * The command 𝒞 has rank at most r−1, and Q(T_{r−1}) < s. So Q is one of its permitted actions. Signs have rank at most r−2, so they pass to Q(T) on visible positions.
   * The constants 𝔠 and 𝔡 must not occur in φ. In section 4 agreement is used for Mem, Valid, Full, Update and Avoid only. Section does mention 𝔠 and is never copied. Hit is never copied either.
4. **Lemma 3.1.**
   * The index count is exact: α has rank r+1, C has rank r+3, and H−1 ≥ r+3. The raised last entry Z_{R+2} still exists in a column of height H−1.
   * The case n = 0 closes at once.
   * The arity may be nonstandard. It is a number present in one finite table, and the induction on k is about that table. No formula or cost depends on it.
   * Z⁰ is a shortened column, and no filter on labels is used there.
5. **Section 5.**
   * Order of choices: the formal refutations come first, then e₀, then r and H. They mention neither r nor H, so there is no circle.
   * Both new names are introduced with cell 𝔠, as Lemma 1.2 asks. In step (2) the contradiction with α(i) uses Pair(z;z'), which follows from Pair(x,z;x',z') by 1.1(c).
   * In compression with α the test Pair refers to the moved constants. The compressing action fixes everything below T⁰₀, so they are the same on both sides.
6. **Section 4.**
   * 4.1, items 1 to 4, including the transfer to 𝔡 and the code of a subset of N_𝔠 in the cell 𝔠 itself.
   * (4.b) and (4.c) for ℓ = 0 and for ℓ > 0. The case ℓ = 0 differs because the bound of the empty set is κ or λ.
   * (4.d): κ lies in the copied club because the club is unbounded below κ and κ < λ.
   * No step needs choice, or the regularity of κ, in the interpreted universe.
7. **Theorem 6.1.** The two depth bounds n and e₀ do not disturb each other, since signs and labels do not mention the bound. The inequality n(ρ+1)+4ρ+10+2n ≤ (n+4)(ρ+3) holds, with 2 to spare.
8. **Lemma 6.2.**
   * A finite subset of κ lies in N_𝔡, and ZF there puts it into L. So a list in M is a list in V, which Θ needs. Only m+1 points of the homogeneous set go back to M.
   * Regularity is proved and not assumed. The [definition of m-subtle](../../definitions/n-ineffable-and-n-subtle.md) asks for it.
   * The formula that is reflected from 𝔡 to 𝔠 has only t and α free.
9. **Corollaries 6.3 to 6.5,** given the translation of ZFC proofs. In 6.5 I checked that the codes lie below β, that the two cases cannot mix, and that D_γ∩β = D_β puts β into D_γ.

Cited facts from U: I compared the hypotheses of 2.1, 3.1, 4.1, 5.1, 5.2, 6.1, 7.1, 7.2, 9.1 to 9.7 and 10.1 to 10.4 with what the note supplies. They are met. In particular U 5.2 and the rules of U §9 allow further tests, such as Pair, in the condition.

By a small program of my own (standard library):

* 6,000 random finite lists with a point κ in the copied reservoir, arities 1 to 3, heights 3 to 5 and cutoffs one or two larger. In all of them κ was in the reservoir Z' and Z'∩κ = Z, as (4.c) says.
* In the same lists, all 48,698 subsets of Z that are homogeneous for g were homogeneous for f, as (4.b) says.
* U 1.2 (transport) for single rows of the Laver table with 16 elements: no failure.

The program says nothing about stationary sets, labels or frames.

## Not checked

- The formal refutations behind e₀ and c₀. Nobody has written them out. I checked that each is a fixed first-order consequence of 𝒜 and finitely many agreement sentences.
- The translation of ZFC proofs into ZF proofs. I took it as standard.
- U 10.4 as a program, and sections 6, 8 and 9 of U line by line. I read them for their statements and followed the proofs, but did not try to break the construction of records. If U 8.4 to 8.6 fail, this note fails too.
- Any actual frame. I know of no table small enough to compute that has one.
- The Lean package, and the two drafts that the note names as the source of its ideas.

## Findings

No error and no gap. There is no step that I suspect and could not settle. The repairs of wording listed in section 8 of the note are in the present text and are right.

## What the result depends on

- [The two-copies note](../../results/f/full-domain-triples/two-copies-uniform-proof.md), sections 1 to 11: checked by a second reader, the same model as the writer.
- For 6.3 to 6.5 also the standard translation of ZFC proofs into ZF proofs, which is cited and not proved here.
- Not used for any step: [the draft on all finite subtleties](../../results/f/full-domain-triples/drafts/F-all-finite-subtleties.md) and [the two-copies draft](../../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), both drafts.
