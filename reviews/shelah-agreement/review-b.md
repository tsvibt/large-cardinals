# Report: Shelah agreement (SA), reader b

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01 from [results/woodin/shelah-agreement/README.md](../../results/woodin/shelah-agreement/README.md), which was not yet committed when read (repository at commit 2e15f0448269; SHA-1 of the file f5386471fae0f0ef79eca1a2a1652a2df4dd58a0). Nothing here is peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a fresh job that took no part in the work and did not read the other report
other vendor: no; the same model as the writer, so this is a weak kind of independence
claim: (1) ZFC with one Shelah cardinal proves SA. (2) ZFC with one Woodin cardinal proves WA. (3a) ZFC proves that SA implies Con(ZFC + a proper class of measurable cardinals). (3b) The same with Woodin limits of Woodin cardinals, as an outline only.
verdict: holds with repairs named

| claim | verdict of this reader |
|---|---|
| Theorem 1 | holds after repair 1. As literally written, SA is false (finding 1). The repair is a few words in rule 1. |
| Theorem 2 | holds after the same repair |
| Lemma of section 5 | holds as written |
| Theorem 3a | the given proof has a **gap** for SA as stated (finding 2): the axiom of choice in V_Ω is not proved. It holds for SA with one more clause in rule 2. That clause changes the statement but costs nothing in Theorem 1. |
| Theorem 3b | could not be checked: it is an outline. I found no step that must fail. It needs the repair of finding 2 and those of finding 3. |
| Con(ZFC + a Woodin limit of Woodin cardinals) cannot be used to prove SA | the inference from 3b is correct. It stands or falls with 3b. |

## Checked

Everything in the note and the whole script were read. Each step below was redone by hand.

**Definitions.** The Shelah and Woodin definitions are used as in [shelah.md](../../definitions/shelah.md) and [woodin.md](../../definitions/woodin.md). In particular κ is chosen before the height λ for Woodin, and j may depend on f for Shelah.

**Sections 2 and 3.** The recursion for "kept" is well founded. The example with d = 2 is right. The example for rule 3 is right: (k, 3) is not kept and (2, 3) is kept; p8 = 8 and p7 = 0.

**Section 4.**

- Levels: members of level below ξ are exactly V_{ωξ}; κ = ωκ has level κ; products lower the rank.
- Kept words over V_{ωξ} are computed inside V_{ωξ}, because w_{d+1} is at most w_{d−1} and arrows never go above the highest level of w.
- μ = ω·(level of t + 1) gives V_μ = {y : y ≼ t}. Also μ < j(κ), because j(F) maps j(κ) to j(κ).
- ap is a subset of V_{ωτ}, so its level is at most τ.
- j(K₀) and K agree on V_μ^d. The sentence in M has only parameters in the range of j after the members of Y are numbered: finite tables, fixed points, j(f₀), j(K₀), j(p₀), j(κ). The identity is a witness, since Y ⊆ V_μ ⊆ V_{j(κ)}^M.
- The set K ∩ D is the only candidate for "kept in D". Products that fall outside X change no arrow.
- The steps match the indices in rules 1 to 3, including i = n − 1 and m = n − 1.
- The count is right. The listed terms sum to at most (d+11)s^d. I also compared the numbers for d = 2 to 8 and s = 1 to 59.

**Section 5.** The word length h + l + 5 is right. The first two conditions force w₁ = q_j because the tags are distinct. The free letter ranges over exactly the letters ≼ r. The atomic cases do not need the bound by r.

**Section 6.** f maps V_κ into V_κ: if f(x) had rank at least κ, then f(x) = j(f(x)) would have rank at least j(κ) > λ, but f(x) lies in V_λ. Then j(f₀)(κ) = f(κ) because κ < j(κ). The remark on ν < δ functions needs κ > ν, which the coding gives. The argument under "The step that fails" is a correct contrapositive.

**Section 7.1.** The limit N satisfies the hypothesis of the Lemma. (C) has the right places for z and x: the last two letters of the word. (S) is right, including the point that all images of letters ≽ k lie above the finitely many low letters in use.

**Section 7.2.** These steps hold: no highest low level, codes, towers, transfer, values at low letters, p̂, regularity, the ultrafilter at k, its closure under intersections, the letter E, and the transfer to k̄. In the regularity proof the bound g ≥ 3 is needed and is enough: a code of (x, r₁) can be taken ≼ r₂, and r₂ ≺ t. The paragraph "A model of ZFC" is where the gap lies (finding 2).

**Computations.**

- The script of the note was read and rerun: 12 tables, word length 17, 2700 words, 1590 true, 1110 false, no disagreement, 10.0 seconds. This matches the note. The numbers say nothing about large cardinals, as the note says.
- The note's script tests one type list. I wrote a second test with 150 random type lists (h from 4 to 7, l from 2 to 4), each on its own random table with levels not in order: 14550 words, no disagreement.
- I checked the pattern list used in finding 1 on 20 random tables by brute force.

## Not checked

- Theorem 3b beyond the plausibility of each step.
- The literature claims of section 9. I opened only the abstract page of Jonathan Osinski and Trevor Wilson, *Model theory of class-sized logics*, arXiv:2604.21678, 2026. It does announce a characterization of Shelah cardinals by a compactness property.
- Standard facts taken on trust: a Shelah cardinal is measurable; embeddings can be replaced by set-sized extenders, which is what makes "fix one such j for each f₀" and "a serves for all p" legitimate in ZFC. The note should say the latter in one sentence.

## Findings

1. Place: section 3, rule 1, last sentence; and section 4, third item of the construction ("For each p ∈ X_i and each of the properties …").
   Problem: the sentence covers every p ∈ X_i. A letter p above k is not an operator, because p ≼ k fails, and there need be no low letter at which it fails. **Read literally, SA is false.** Take d = 3, n ≥ 5 and these two patterns:
   - v₁ = w₂, v₂ = w₂, v₃ = w₂, v₁ ≺ w₃;
   - v₁ = w₃, v₂ = w₃, v₃ = w₃, v₁ ≺ w₂.

   Words (z, z, z) have no arrow. So for z, x ≺ u the word (u, z, x) is kept exactly when z and x have the same level. By rule 1 there are k′ ∈ X₁ with k′ ≻ k and b ∈ X₂ with b ≻ k′. Apply rule 2 to b and u = b, which gives c ∈ X₃. For every x ∈ X_{n−1} below b the choice z = x is possible, so cx has the same level as x. Hence ck′ ≻ k, so c ≻ k and c is not an operator. Rule 1 with i = 3 asks for a low x ∈ X₄ ⊆ X_{n−1} at which c fails. But cx is defined and low for all of these. The same sentence in the proof asks for a member of V_κ that does not exist.
   Repair: write "If p ∈ X_i **with p ≼ k** fails to be …" in rule 1, and the same in the construction. In WA write "with p ≼ δ" and "with p ≼ k" in the two cases. Nothing else changes. Every later use, in sections 4, 6 and 7, is for p ≼ k (or f ≼ δ).

2. Place: section 7.2, "A model of ZFC", the sentences "All subsets of D_b are coded at level ≼ b. This gives power sets and separation. (C) gives choice." Used again in "In V_Ω the cardinality of D_{k̄} is then a measurable cardinal".
   Problem: (C) chooses a value cx for each **letter** x. It does not promise cx = cx′ when x and x′ code the same set. One subset of D_b has many codes, and this matters in either reading.
   - If sets are extensional relations, as the note says, each member of a set is one letter and choice for a given set follows. But then the power set of D_b needs one representative letter for each subset. Picking representatives of the classes "x and x′ code the same subset" is a choice that (C) does not make.
   - If sets may be coded with repetitions, power sets are easy. But then c may pick different members for two codes of the same family, and it is no choice function.

   Zermelo's proof of the well-ordering theorem does not close the gap, since it needs a choice function on subsets and not on codes. Building a well-order step by step does not either: at a limit step one needs a single code for the sequence so far. So it is not shown that D_b has a coded well-order, that D_b is a set of V_Ω at all, or that D_{k̄} has a cardinality there. The remark that levels correspond to increasing cardinals also rests on this. I have no model in which this fails, so Theorem 3a is not refuted. Its proof is incomplete.
   Repair (changes the statement): make the choice depend only on what is asked. Add to rule 2:

   > For every m with i < m < n − 1 and all x, x′ ∈ X_m with x, x′ ≺ b: either cx = cx′, or some z ∈ X_{m+1} with z ≺ b has exactly one of (u, z, x), (u, z, x′) kept.

   - Theorem 1 still holds. In V choose c(x) as a function of the set {z ∈ V_{ωβ} : (u, z, x) ∈ K}, with a fixed value when this set is empty. If c(x) ≠ c(x′), the two sets differ, so a witness z can be added. This adds at most s^{d−1}·s² letters per step, so the recursion s_{i+1} = (d+13)s_i^{d+1} suffices. Theorem 2 is unaffected in the same way.
   - In N it gives (C) with the addition: if φ(z, x, u⃗) and φ(z, x′, u⃗) hold for the same z ≺ b, then cx = cx′. Apply this to φ(z, s) = "z ≺ b and not sz = z", where s runs over codes of subsets of D_b. The result is a choice function on coded proper subsets. Zermelo's proof then gives a coded well-order of D_b, using finitely many formulas. With it one takes least codes as representatives. Power sets, choice, and the cardinality argument for D_{k̄} go through as the note says. I checked this repair step by step, but the repaired text needs its own reading.

   An alternative that leaves SA unchanged would be to prove only ZF in V_Ω, with measures on ordinals, and then to pass to an inner model with choice. For a proper class of measures this needs a choice-free core model argument. I did not work it out and do not claim it.
   Until one of these is written, the statements in sections 1, 8 and 10 that SA is above a proper class of measurable cardinals should be marked as resting on a proof with a gap.

3. Place: section 7.3, steps 1, 2 and 4 (outline).
   Problem and repair, for whoever writes it out:
   - Step 2 uses the value of u = aĝ at codes of (k, r₁). Such a code is ≽ r₁, and Ep is defined only below r₁. So E says nothing about the moved g there. Put one more letter into the tower: use codes of (k, r₀) with r₀ ≺ r₁, low enough that these codes are ≺ r₁.
   - Transfer replaces aĝ by ĝ. So it gives g(k̄) ≺ r̄₁, and not yet a bound on the value of g moved by the new extender E′ = e(E). To link them, take ĝ and Eĝ among the letters of e. The statement "ĝx = (aĝ)x for all x ≺ k" reflects to "e(ĝ)x = ĝx for all x ≺ k̄". The product E·ĝ reflects to E′·e(ĝ) = e(Eĝ), which agrees with ĝ below e(t). Then the moved g takes the value g(k̄) at k̄.
   - Step 4 derives well-founded ultrapowers from "every code of a set below r′ is a single y ≺ r′". A sequence of letters yᵢ of the highest level below r′ has a code only at the level of r′ itself. So countably many generators need not have a code below r′. Either use only generators well below r′, or demand closure of D_{r′} under such sequences when r̄₁ is chosen.
   - Cardinals, and so the words "Woodin" and "limit of Woodin cardinals", again need finding 2.

4. Place: section 8, "ZFC and elementary proofs".
   Problem: the hypothesis is stronger than needed. If ZFC proved SA, then by 3a ZFC would prove Con(ZFC), so consistency of ZFC alone is enough for "ZFC does not prove SA".
   Repair: replace the hypothesis.

5. Place: section 7.2, "A model of ZFC", first lines.
   Problem: a small index slip in the coding of relations on D_b. The letters gx are codes of subsets of D_b and lie at level ≼ b, not ≺ b. So g comes from (C) at a letter b′ ≻ b.
   Repair: say so. There is always a low b′ ≻ b.

## Smallest next step for the writer

Add "with p ≼ k" to rule 1. Add the clause of finding 2 to rule 2 and change the size bound. Write out the well-order of D_b as a lemma. Then Theorems 1, 2 and 3a can be read again for the changed statement.

## What the result depends on

No other result of this repository. The two definitions pages were each checked by a second reader, as they report.
