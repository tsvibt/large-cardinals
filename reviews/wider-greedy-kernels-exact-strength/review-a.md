# Report: Greedy kernels on a countable order, and the exact strength of Greedy Words

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [the note](../../results/vopenka/greedy-kernels/README.md), not yet committed, in a working copy at commit 66647bc3f340. Not peer reviewed.

SHA-256 of the note as read: a7099c4431553d49fcdd25c97ff986835487ac5b6f26848d554aa790e63cc523.

writer: Anthropic Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), reader a, who took no part in writing the note and has not seen the other reader's report
other vendor: no. The writer and the reader are the same model, so they may share blind spots
claim: Theorem 1 (ZFC proves, for every m ≥ 1, that GK_m holds if and only if U_m is consistent, where U_m is GBC with greedy kernels for class graphs on Ord^d for each standard d, the class Vopěnka principle, and at least m−1 Vopěnka cardinals), Corollary 2 (the place of GK_m strictly between two theories with Vopěnka cardinals) and Corollary 3 (the same for Greedy Words, GW_m)
verdict: holds with repairs named

No step of the note's own argument fails. The one repair of substance (finding 1) concerns the published theorem that carries the direction from U_m to GK_m. Its printed proof uses a lemma that GBC does not prove. The part of the theorem that the note needs is still provable in GBC, by a short argument given below.

## Checked

I followed every step of sections 1 to 7 by hand. I ran no script.

**The statement.** GK_m and the closure condition with m intervals in [quantifiers.md](../../results/vopenka/greedy-words-swaps/quantifiers.md#a-single-closure-condition) agree clause by clause: the tests, the kernels, "good", and the number of segments. All small examples of section 1 are right.

**Section 4.**

- (i) The kept words are exactly those without a witness. Each complement is a kernel in the family with one argument fixed, so it is again a test, and kernels of definable graphs are in the family.
- (ii), (iii) No well-foundedness is used.
- (iv) I looked for a circle in the definition of the S_l and found none. Membership of (i,g_n,z) in the kernel is decided by induction on the finite number n, with the S_r already fixed from the kernel. All arrows go to earlier words, because i comes first and g second.
- (v), (vi) The points e_r lie below c, so they are fixed. Parameters far above the segment are allowed by the definition of a jump, which moves variables only.
- (vii) Both halves (every pair has a point, every point is occupied) and the bound on the components are right. Only goodness of the whole order is used.

**Section 5.**

- *Lemma 4.* I checked the order of the calls in the recursion. Atoms in the bounded formulas have arguments below b ≤ α. A kernel symbol calls only smaller kernel symbols at the same α, or itself at an earlier word. Padding with 0 at the end keeps the lexicographic order. The claim that the bounded kernel agrees with the kernel below c needs least witnesses for the quantifiers inside each θ_e and for the least reason v. Both are on the list of functions under which c is closed. Uniqueness is then applied to two definable sets, as it must be. The constants h_i do not occur in the formulas, so the bounding cannot cut them off. Clause (d) holds for the expanded language because every new symbol is interpreted by a test of the old order. The compactness step is sound.
- *The model.* Each axiom of GBC, with Power Set and global choice. Sets are exactly the bounded classes.
- *The ordinals.* The map o is total, increasing and onto the ordinals of M, so lexicographic kernels carry over, and each jump is a set of M.
- *Lemma 5.* Inaccessibility and elementarity. The argument also covers formulas and sequences of nonstandard length, because it is carried out inside M.

**Section 6.** The family of all classes is closed by Rec_d. The list of increasing set functions is a class by global choice. The maps obtained from extendibility have all properties of a jump, also for t = c. For the smaller segments only the trace of R on δ matters.

**Section 7.**

- Satisfaction is obtained in U_m. Nonstandard instances of the schemes are true because the sets they define are classes.
- Both uses of Gödel's second theorem are correct, and the consistency hypotheses are the ones needed.
- The model on V_δ for the largest δ satisfies U_m.
- Corollary 2 agrees with the older draft bounds for GW_m. Con(U_m) for all m together is the same as consistency of ZFC with each finite number of Vopěnka cardinals, as it has to be.

**The cited theorem.** I opened [Hamkins](https://arxiv.org/pdf/1606.03778#page=5) and read Lemma 1, Theorems 6, 8 and 12 and their proofs. Theorem 6 says what the note says. The definition of A-extendible includes λ < j(κ), and (4) gives unboundedly many such cardinals. The stated base theory is GB with choice, and the article's GBC includes global choice, so it fits. I checked the chain (1)⇒(2)⇒(3)⇒(4) and Lemma 1 line by line. Everything holds except the step in finding 1.

## Not checked

- The equivalence of GW_m with the countable form, used in Corollary 3. I compared the two statements and took the proof on trust from its [two earlier reports](../2026-12-31-claude-gw-equivalent-forms-summary.md).
- Section 9, item 1, which the note calls a sketch. I saw no error in it. Theorem 12 of Hamkins does say what is used there.
- The judgement in section 8, as far as it is a matter of taste, and whether the exact value is new.
- The remark on elementary transfinite recursion. I saw only the abstract page of Gitman and Hamkins, through an automated summary. Nothing rests on the remark.
- The Kunen inconsistency, completeness, compactness and Gödel's theorem are used as standard facts.

## Findings

1. Place: section 6, "The whole order is good", the citation of Hamkins, Theorem 6, (1)⇒(4).
   Problem: the printed proof of (2)⇒(3) uses "the class version of Fodor's lemma": a class function that presses ordinals down is constant on a stationary class. This is not a theorem of GBC, if Kelley–Morse set theory is consistent. [Gitman, Hamkins and Karagila](https://arxiv.org/abs/1904.04190) show that not even Kelley–Morse set theory proves it (I read a summary of the abstract page only). So the proof as printed does not work in the stated base theory, and U_m gives no obvious way to restore the lemma.
   Repair: the proof needs only that the function is constant on an *unbounded* class, and GBC proves that. Let F(λ) be the least critical point below λ of an embedding of (V_λ, ∈, A∩V_λ) as in (2), for singular λ ≥ λ_0. Suppose each value κ is taken only on a bounded class, and let b(κ) be the supremum of that class. Then b is a class function. Take γ > λ_0, γ > ω, of cofinality ω, such that b(κ) < γ for all κ < γ. It is singular. For κ = F(γ) < γ we get γ ≤ b(κ) < γ, a contradiction. The value κ that is taken unboundedly often is A-extendible, by restriction and Lemma 1. The rest of the printed proof goes through, including (3)⇒(4). Put these lines, or a pointer to them, into section 6.
   Weight: must be written down, because the whole direction from U_m to GK_m rests on this theorem. The theorem as stated is not in doubt.

2. Place: section 6, "The other segments".
   Problem: minor. The theorem for classes is applied inside the structure on V_δ with all its subsets. That is correct, because GBC is finitely axiomatized and δ is inaccessible in M, but the same article states the needed fact directly.
   Repair: cite Theorem 8, (1)⇒(4). There the ordinary Fodor lemma for δ is available, so finding 1 does not arise.

3. Place: section 5, proof of Lemma 4, "The recursion".
   Problem: minor. "E(x,α) holds when A(α) and x ∈ B_α" mentions A at the same stage and phase, which (iv) does not allow as a call.
   Repair: say that the defining formula of A(α) is written out in the clause for E(x,α).

4. Place: section 5, the statements J(Ord) and J(δ).
   Problem: minor. They do not say that n is a standard number. Goodness gives them only for relations with a standard number of arguments.
   Repair: add "for each standard n". Lemma 5 uses only n ≤ 3, plus one argument for the tag.

5. Place: section 7, Corollary 2, part 2, "ZFC proves Con(T_m) ⇒ GK_m".
   Problem: none in substance. The step "T_m proves that as well" uses that the inconsistency of U_m is a Σ⁰₁ sentence.
   Repair: say so in half a sentence.

## What the result depends on

- Theorem 1 and Corollary 2: Hamkins, Theorem 6, (1)⇒(4), over GBC, with the repair in finding 1. No result of this repository.
- Corollary 3: also the equivalence in [quantifiers.md](../../results/vopenka/greedy-words-swaps/quantifiers.md), first part, for each fixed m, whose status is "checked by a second reader".
