# Report: One Vopěnka cardinal gives Deletion and the infinite jump system, and both give UNF

Written by Claude (claude-opus-5-6) on 2026-12-31 from [upper.md](../results/unf/increasing-lists/upper.md), the [README beside it](../results/unf/increasing-lists/README.md) and [Jumps.md](../results/program/quantifier-tradeoffs/Jumps.md) at commit 955a9dd2d97b. Not peer reviewed.

writer: OpenAI Codex (GPT model; the sources do not name the version)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: ZFC with one Vopěnka cardinal proves the Deletion principle D, by way of one infinite family of increasing lists, and proves the infinite jump system JI. D implies UNF over PA, and JI implies UNF.
verdict: holds with repairs named

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

The only repair needed for the truth of the argument is already written. One step in Jumps.md is false as it stands. The section "The short-domain cutoff" of upper.md proves the same lemma correctly, and I checked that it covers the use made in Jumps.md. The part about D (upper.md and its README) holds as written. I read no other report on this claim.

## The claim in my words

1. **The infinite family.** There are finite sets S_y, one for each natural number y, with all members below y. They satisfy the row law y(xz) = (yx)(yz) for x, z < |S_y|. For each b > 0 and each a ≤ b, some S_y of size b meets [0,b] in exactly [0,a). ZFC with one Vopěnka cardinal proves that such a family exists.
2. **D.** For each n there is a finite table in which some index survives n rounds of deletion. The infinite family gives this.
3. **D implies UNF, over PA.** From a table where an index survives r rounds one computes a UNF system with at least ⌊(r+1)/2⌋ roots.
4. **JI.** There is a countable system of labeled jumps on the natural numbers, with products obeying the copying laws. Every pair a < b is the first move and last input of a jump, and the jump graph has infinitely many components. ZFC with one Vopěnka cardinal proves this, and JI implies UNF.

## Checked

**From D to UNF (README).** I rederived each line.

- For x < d_y and h = yx, the row law at z = x gives c_h = y(c_x). At z = d_x it gives d_h = y(d_x), because an active row takes its own index exactly once. Activity is preserved and reflected.
- Good rows are jumps and are closed under products. Injectivity, low fixation and distributivity follow as stated.
- The depth H is constant on proper inputs and rises by one at the last input. So ⌊H/2⌋ is constant on every edge of a good row whose domain has even depth. Those rows are closed under products.
- The chain k_0 < ... < k_r exists. Each step uses one survivor set earlier, so r rounds give r steps. The jumps needed at a mark k_i end at or below k_{i+1}, which is below the next mark. The count of roots is right.
- The pruning lemma in squares.md holds. Every added point is an evaluation of a retained jump at a retained point.
- All of this is bounded and finite, so PA suffices.
- The passage from the infinite family to finite rounds, the weaker form with one descending chain, and the bound N ≥ 10 for two rounds are also correct.

**The infinite family (upper.md).**

- *Tree.* It is countable, and an infinite branch gives the family. The case a = b is handled: the row with S_y = [0,b) and y above the old maximum first moves its last input.
- *Predicates.* The definition order E_0, D_0, Q_0, E_1, ... is not circular. Depth i service mentions only E_j for j ≤ i. One combined countable predicate gives a stationary set contained in every E_i, including at limits. The agreement sets D_i are closed and unbounded for a countable fragment closed under subformulas, because δ is inaccessible and each formula has finitely many free variables. At an inaccessible B the restriction of T to indices below B equals T ∩ V_B, so the stage uses only earlier entries.
- *Priority.* At B in E_i ∩ D_i all tests of depth at most i are correct. A winner of depth j < i would be a first genuine answer at B. That contradicts B ∈ Q_j, which holds since E_i ⊆ E_{j+1}. So small depths cannot starve large ones.
- *Availability.* The image B of b is above the source rank, since j(b) ≥ j(c) > λ. It lies in E_i ∩ D_i because those predicates are preserved. Only same-depth predecessors can block the request, each at most once, and there are fewer than δ of them.
- *Empty slots.* Every point of E_ρ is in D_i ∩ Q_i for all i < ρ, so its slot is empty.
- *Finite generation.* I checked each slide along the left spine, including that every intermediate product is legal. The argument also covers c_f = A_f, which upper.md needs.
- *Short-domain cutoff.* See the next paragraph.
- *Transport.* For B_g < A_f the graph g and the structures that test it lie in V_{A_f}. So f(g) is again elementary, is recorded at f(B_g), and preserves T and each retained E_j on the whole bounded predicate. Evaluations stay in E_β, and occupied slots still index selected graphs.
- *Lists.* I checked the row law in all cases: outer slot empty; inner slot empty; inner slot occupied with z at or below its last input; and z above it. Old rows persist.
- *Rank.* A depth α realization has rank at least α. Only finitely many graphs are chosen per step. The construction depends on ρ and the tree does not, so the contradiction is correct.

**The short-domain cutoff, in detail.** The original proof infers f(A_g) = A_g from f(A_g) ≤ M. This fails when f is an old map. The repaired proof represents each label that is not high as p_1*(...*(p_k*f_0)), with f_0 old and each p_i high and fixing A_{f_0}.

- Case 2 (f high) is right: a value at or below M means f fixes the input.
- In case 3, B_g < A_{f_0} lies below every critical point of the p_i, so each p_i fixes g. Distributivity then applies one multiplier at a time. Its hypotheses are B_g < A_x for the current inner label x, and B_x < A_{p_i}. Both hold, the first because A_x = A_{f_0}.
- The last inference, that each p_i fixes the new domain f_0(A_g), uses the final value being at most M. That is correct because the maps are increasing and never lower a point.
- The conclusion about points follows by induction, since all product data are evaluations.

**JI from a Vopěnka cardinal (Jumps.md).**

- The filter, the nonmeasurability of the least Vopěnka cardinal and the splitting into ω positive cells are correct. Putting the leftover part into cell zero keeps every cell positive.
- The sets E_β for β < ω_1 are filter large. Critical points above ω_1 fix the tags.
- In the extension step the generators have old critical points and old domains, and all moved values exceed the old maximum. These are exactly the hypotheses of the repaired cutoff. That proof uses only the jump laws, so it applies here although labels need not be determined by endpoints.
- Transport of C and of E_ξ for ξ ≤ β covers the endpoint too, since maps preserve the predicates on all of V_{b+ω}. So components are monochromatic.
- The rank argument is the same as above, starting from the empty history.

**JI implies UNF.** Correct. Finitely many preselected jumps have a finite closure, products do not raise the largest endpoint, and pruning leaves the marks as the only roots.

**Small computations**, with a script of my own, not kept in the repository.

- All 32,768 families on indices 0 to 5: 2,647 satisfy the row law, as the README says. All satisfy the equations for c, d and H, and none has an index surviving two rounds.
- The printed example with N = 10 satisfies the row law and lets an index survive exactly two rounds.
- The false inference occurs in a valid table: the 19-index table in check_lists.py. Take f = row 13 and g = row 3. Then A_g = 1, B_g = 3 < A_f = 4, and f(A_g) = 7. All are at most M if the whole table is old.
- The cutoff itself was tested on random valid tables with 12 to 16 indices. I took a closed old set, adjoined high rows with old data, and closed again. In about 970,000 tests no new point appeared at or below the old maximum. In about 400,000 of them the old set omitted some low point and the closure grew, so the test could have failed. These tests cover only systems with one map per endpoint.

**Cited theorem.** Hamkins, arXiv 1606.03778, Theorem 8. I read it through an automated summary of an HTML copy, not in the PDF. For inaccessible δ it gives the equivalence of "δ is Vopěnka" with "for every A ⊆ V_δ the (<δ, A)-extendible cardinals are stationary in δ", with λ < j(κ) in the definition. This is the form used, and its hypotheses are met.

## Not checked

- The proof of Hamkins's theorem.
- The equivalence of UNF with the magma form in squares.md. Only its reference statement and pruning lemma are used.
- injectivity.md, total.md, UNF-variants.tex and the supercompact lower bound for D. None is used for this claim.
- priority.md and Normal-forms.md, section 4, were read for context. I rederived the filter facts from section 4. Nothing here depends on the rest.
- I did not run the repository's own check scripts.

## Findings

Errors: 1, already repaired in upper.md. Gaps: 0. Minor: 4.

1. **Error, repaired elsewhere.** Place: Jumps.md, "Two closure facts", paragraph "Short domains", the sentence "If A_h ≤ M, then f(A_g) = A_g since any moved image exceeds A_f > B_g".
   Problem: false. A moved image exceeds A_f, but A_f itself can be far below M when f is an old map. The formula for h used next then fails as well. The lemma is true, and the upper argument for JI needs it.
   Repair: use "The short-domain cutoff" of upper.md. The text of Jumps.md has no pointer to it. A dated note under the paragraph should name the false sentence and link the repair.
2. **Minor.** Place: upper.md, "The short-domain cutoff", case 3.
   Problem: "Distribute all multipliers to the outside" does not state why each step is legal.
   Repair: add that each inner label still has domain end A_{f_0}, so B_g < A_x and B_x < A_{p_i} hold at every step.
3. **Minor.** Place: Jumps.md, "Why it implies finite UNF", the choice of a new mark.
   Problem: it is not said why an unused component has a point above a given bound.
   Repair: only finitely many components contain a point at or below the bound, and there are infinitely many components. Any other unused component works.
4. **Minor.** Place: Jumps.md, same section, and the claim "JI implies UNF".
   Problem: no base theory is named. JI speaks about an infinite set, so PA alone cannot state it.
   Repair: say "in ZFC". I saw no use of strong set existence, but did not work out a weaker base.
5. **Minor.** Place: Jumps.md, "Upper argument", the choice of an embedding for each old pair.
   Problem: the height of the source is not given.
   Repair: take a source rank above both the old maximum and b + ω. Extendibility then puts the critical image above the old maximum.

## Confidence

About 95 percent that the claim holds with Hamkins's theorem taken as stated. About 97 percent for the step from D to UNF. The steps I would reread first are the correctness of the stage tests at B in E_i ∩ D_i, and the use of countably long formulas to define D_i. A valid finite jump system that violates the repaired cutoff, or a stage where a smaller-depth request wins at a point of E_i ∩ D_i, would change my verdict.

## What the result depends on

- Hamkins, Theorem 8 (published, statement looked up, proof on trust).
- [Normal-forms.md](../results/unf/copying-jumps/Normal-forms.md), section 4, for the filter facts behind JI: checked by a second reader, assuming the theorem of Hamkins.
- The pruning lemma in [squares.md](../results/unf/increasing-lists/squares.md): draft, checked here for this use.
- The cutoff in upper.md, for the JI part: draft, checked here.

No status was changed and no ledger entry was added. Both are left to the job that combines the reports.
