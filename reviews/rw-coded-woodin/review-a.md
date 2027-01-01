# Report: One sentence of second-order arithmetic behind the RW lower bound (reader a)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [coded-koellner-woodin.md](../../results/rw/replay-windows/coded-koellner-woodin.md). The note was not yet committed when it was read. The branch stood at commit 32234a0a8ff2, and the SHA-256 of the note began with 18e2c3199d17. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate run that took no part in the note and did not see the report of reader b
other vendor: no. Writer and reader are the same model, so they can share blind spots.
claim: (Theorem 1) T, which is full second-order arithmetic with determinacy for every formula-defined bit game and no choice axiom, proves (KW): some countable structure N with a full satisfaction relation satisfies every number that codes an axiom of ZFC + "there is a Woodin cardinal". N can be taken well-founded, with the number sort as its ω. (Corollaries 2 and 3) For some standard d₀, PA + RW_{d₀} proves the consistency of that theory, and also that its Π⁰₂ theorems are true. PA + RW proves the same.
verdict: holds as written

The verdict assumes what the note itself assumes: Theorem 6.10 of Koellner and Woodin, Shoenfield absoluteness and the L_α[x] hierarchy in second-order arithmetic, and, for the corollaries, the transfer in replay-windows.md. The findings below are about wording. None of them blocks a step.

## What was read

- The note, every line. It has no script.
- [replay-windows.md](../../results/rw/replay-windows/replay-windows.md), sections 1 to 4, and the [summary of the earlier reports](../2026-12-31-claude-rw-lower-one-woodin-summary.md) on the lower bound.
- The [definition of a Woodin cardinal](../../definitions/woodin.md), the [Lean guide](../../lean/replay-windows/ONE-WOODIN.md), and `WCode`, `WWoodin`, `WSemantic`, `WLower`. Also the first parts of `WInternal`, `WCollection`, `Determinacy` and `Reflection`, and the definition of `Elementary` in `WEmbed`.
- Peter Koellner and W. Hugh Woodin, *Large Cardinals from Determinacy* (chapter for the Handbook of Set Theory, web file), printed pages 7 to 9, 25 to 28, 145 to 162 and 178 to 188.
- Sy-David Friedman, Victoria Gitman and Vladimir Kanovei, *A model of second-order arithmetic satisfying AC but not DC*, arXiv:1808.04732v2 (2018), pages 1 to 4.

## Checked

**Citations.** Theorem 6.10 is stated on p. 160 with the hypotheses ZF + DC + lightface Δ¹₂-determinacy, as the note says. Theorem 7.10, its proof of four sentences, Definition 1.1, Theorem 2.12 and the choice of strategies on p. 149 are also as the note reports them. The article of Friedman, Gitman and Kanovei says on p. 2 that the L-construction and Shoenfield absoluteness work in ATR₀, and it refers to Simpson's book.

**2.1 and 2.2.** The inductions have a set quantifier at most, and T has them. They run over all numbers, so nonstandard codes and nonstandard derivations are covered.

**2.3.** I rebuilt the game. A strategy for II that never announces loses. One that announces n loses to a correct X written after the announcement. So I has a winning strategy, and one comprehension collects its answers. No choice is used. This matters, because every later choice goes through this step.

**2.4.** The decoding works for both players. Ignored bits belong to the phase of the other player, also in the round in which a phase ends.

**2.5.** The bounding argument gives a bound e′ that is *recursive in p*, and this is what Lemma 4(iii) needs. It uses comparability of well-orderings, which T proves. The closure point argument chooses a finite list for each k, so countable choice is enough and dependent choice is not used. That is right: countable choice does not give dependent choice in second-order arithmetic in general.

**2.7.** Only standard formulas are reflected. The note never uses a satisfaction relation for the class L_{ω₁}[x].

**Lemma 4.** I checked both players separately.

- B(η) ⊆ WO: the index sets j < i for I and j ≤ i for II are the right ones, and the tie rule (I loses a tie) is used correctly.
- B(η) is Σ¹₁ in the strategy and a code of η. Its definition does not ask for codes inside a smaller model, so the bound is a true one.
- (i) The opposing set made from the initial segments of γ has the right supremum because γ is a limit. The strategy's parts stay below γ.
- (iii) A code e of η lies in L_{ω₁}[s]. So the recursive bound e′ lies there too, and |e′| < γ. This was the step I most expected to fail, and it is correct.

**Lemma 5.** Two different infinite members of the class C already give the contradiction. The bijections are taken in the canonical well-ordering, so the classes S_{m,n} come from one formula.

**Lemma 6.** L_{ω₁}[x] is contained in L_{ω₁}[z], and z collapses to the chosen transitive set there. So the subsets of u in L_{ω₁}[x] are indexed by the countable set L_μ[z]. Their levels have a countable supremum by 2.3.

**Lemma 7.** The second kind of real is needed and does its work. If the smaller model wrongly took two sets for complements, the real z_{m,n} in it would refute this. For II the argument uses the complementary Σ¹₂ set.

**Proposition 8.** The order of the steps is not circular. The side that wins G(S) is found from a closure point γ₂, by reflecting one standard sentence. Then γ₁ is in the same class C_σ. The schemes do not use S at all. They use regularity of γ₁ inside Q = L_{ω₁}[s]. The full satisfaction relation of M is an element of Q and is the true one, by uniqueness. So (E) is one theorem of ZFC without Power Set, applied in Q once, and it covers every formula code. Successor levels of the hierarchy contain the sets defined by every code, nonstandard ones included.

**Use of Theorem 6.10.** Ω is one sentence, since HOD and L[x] are definable classes. So one standard derivation is enough, and the soundness of M applies. The hypothesis is met: M satisfies ZFC and δ, and ZF proves that δ is lightface Δ¹₂-determinacy.

**Proposition 9.** P lies in Q and each V_θ^P is countable in Q, so (E′) follows as (E) did. In the Claim, the formula that defines b in P defines the same b in V_θ^P. Relativization to HOD agrees with truth in N at every code, because P computes satisfaction in its own ranks correctly. I checked Separation, Collection, Power Set and Choice for an arbitrary code.

**Corollaries.** The sentence of Corollary 2 is Π⁰₁ and that of Corollary 3 is Π⁰₂. The transfer keeps the possibly nonstandard proof code p and input a, since k is chosen above them. Monotonicity in d comes from unused moves at the end, as in section 1 of replay-windows.md. The determinacy axiom of the note is the form which section 3.4 there produces.

**Section 7.** ZFC proves w → w^seg by the argument given. I checked the displayed chain of equations, that A is in V_θ, and that one κ serves all α and θ. The shapes of `KW` and `KWmodels` are as described. `Theory` has the three schemes for all formulas, and its first player sees strictly earlier bits. The changes 1 and 2 are right: the codes of the parts are smaller than the code of the whole, so total decoding can be defined by recursion.

**Attempts to break it.** I looked for a place where T would need truth for all formulas over L_{ω₁}[s], for a hidden use of dependent choice, for a use of sharps, for a mix of "countable" and "countable in L_{ω₁}[s]", and for a step that gives the axioms only one standard code at a time. I found none.

## Not checked

- The proof of Theorem 6.10. I read pages 153 to 161 for the statement and the hypotheses, and did not referee them or the Generation Theorem. They are taken on trust.
- Simpson's book was not opened. Shoenfield absoluteness in second-order arithmetic is taken from the article named above.
- The transfer in replay-windows.md, sections 3 and 4, was read and looked sound to me. This is not a new full report on it.
- The Lean files were read in part, as listed. No Lean was run.

## Findings

All are minor.

1. Place: section 9, bullet "No economy", "That would recover Theorem 7.10 in its printed generality".
   Problem: this is too much. Theorem 7.10 puts any given real into N, and Theorem 1 does not, as section 7 itself says. Economy in determinacy alone would not give the printed theorem.
   Repair: add "together with a version relative to a given real".
2. Place: proof of Proposition 8, "The remaining axioms".
   Problem: the sentence says that Extensionality, Pairing, Union and so on hold "at which ZF without Power Set holds". Read literally this is circular, because these axioms belong to ZF without Power Set.
   Repair: say that Extensionality, Foundation, Pairing, Union and Infinity hold in L_γ[x₀] for every limit γ > ω, and that V = L[x₀] holds in M because the two schemes, already proved, let M carry out the recursion for the hierarchy.
3. Place: proof of the Claim in Proposition 9, "Put these definitions into the one for b".
   Problem: a nonstandard formula code may have a nonstandard number of parameters from N. Then a whole sequence of definitions has to be put in at once.
   Repair: say that a sequence of definitions, one for each parameter, exists by induction on the length. The combined formula is then again a number.
4. Place: proof of Proposition 9, Choice, "comparing the least triples".
   Problem: the plain dictionary order on finite sequences of ordinals of different lengths is not a well-ordering.
   Repair: name the order, for example by length first and then by the dictionary order.
5. Place: section 1, definition of W, with the two scheme checks.
   Problem: the note checks Collection. A reader who writes ZFC with Replacement needs one more line.
   Repair: each instance of Replacement follows from the Collection instance and one Separation instance, uniformly in the code.
6. Place: proof of Corollary 3, "so it is true".
   Problem: D may have a nonstandard code. That truth of D(a,b) in N gives a record of the computation is an induction on the parts of D.
   Repair: say so. T has this induction.
7. Place: the line "Depends on".
   Problem: it gives no status for the transfer it uses.
   Repair: say that equation (3) of replay-windows.md is listed there as checked by a second reader, and that the lower bound section of that file is a draft.

## What the result depends on

- Theorem 6.10 of Koellner and Woodin: published, taken on trust.
- Shoenfield absoluteness and the L_α[x] hierarchy in second-order arithmetic: standard, taken on trust. Theorem 1 needs only these and Theorem 6.10.
- [replay-windows.md](../../results/rw/replay-windows/replay-windows.md), sections 1, 3 and 4, for Corollaries 2 and 3. Equation (3) there is listed as checked by a second reader ([summary](../2026-12-31-claude-rw-fixed-depths-projective-determinacy-summary.md)).

The note, its status line, the ledger and the index were not changed by this reader.
