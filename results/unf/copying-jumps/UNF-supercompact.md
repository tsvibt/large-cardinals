> **Provenance.** Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/UNF-supercompact.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# From a covering family to supercompactness with Choice

29 December 2026 · Research argument for review

The result here is conditional. [The small embeddings from UNF](UNF-embeddings.md) provide the three W cardinals used below. I have not proved the covering hypothesis from UNF. [The square argument](UNF-squares.md) gives an unconditional route to the proposed lower bound of infinitely many Woodins, subject to the UNF interpretation.

## 1. The reduction

Work in ZF. Use W as in [the higher-embedding note](UNF-higher.md#1-statements). For all η < κ < γ each prescribed parameter in Vγ must be in the range of some elementary

    i : V(γ₀+1) → V(γ+1),     γ₀ < κ,     η < crit(i),     i(crit(i)) = κ.

For an ordinal τ write Pκ(τ) for the subsets of τ of order type < κ. Suppose W(ρ) and W(κ) with ρ < κ ≤ τ. The following are equivalent.

1. There is a well-orderable family D ⊆ Pκ(τ) such that every member of Pρ(τ) is contained in some member of D.
2. There is a normal fine κ-complete ultrafilter on Pκ(τ) concentrating on a well-orderable family.

The forward implication upgrades covers for sets of size < ρ all the way to a normal measure at κ. In particular it supplies a single well-orderable family covering all sets of size < κ, by fineness and completeness. The reverse implication is immediate by the same argument. Completeness here uses well-ordered families, and normality is the regressive-function formulation on a measure-one set.

**Consequence.** With a third W cardinal δ > κ, take τ = δ. If (1) holds, there is a transitive set model of ZFC with a supercompact cardinal. Even a cover by sets of size ≤ σ for one fixed σ with ρ ≤ σ < κ suffices. We never require the family to be closed under subsets or to carry a specified measure.

This takes up the interpolation method in [the extender note, §§3–5](UNF-extenders.md#4-how-small-a-failure-must-be). The extra step is to interpolate the range of a small embedding as a set of ordinals. This lets normality pass to the Choice model directly.

## 2. Two consequences of W(ρ)

First, for any ordinal χ ≥ ρ the set of ρ-complete ultrafilters on χ is well-orderable. Here are details from [the measure note](UNF-measures.md#2-a-well-order-of-all-the-relevant-ultrafilters). Choose a W(ρ) map k with χ in range at a target high enough for all measure, completeness and ordering tests. Write β = crit(k) and k(χ₀) = χ.

No set of rank < ρ maps cofinally into ρ. Put such a map in range of a small embedding with critical point above the rank of its domain. Its values must be below the critical point by fixed inputs, a contradiction. Thus any ρ-complete ultrafilter on χ is closed under intersections indexed by a set I of rank < ρ. Partition χ by membership patterns across the family. The realized patterns are well-ordered by first occurrence and form a subset of the power set of I. Their order type is < ρ by the no-cofinal-map fact. Completeness selects a large cell and its pattern must include every index.

For each β-complete ultrafilter U on χ₀ take the least element of the intersection of the k(X) for X ∈ U. This intersection belongs to k(U) by the preceding paragraph since U has rank < ρ. The least element determines U by testing it against k(X) for all X ⊆ χ₀. The induced ordering of ultrafilters on the small side has low rank and belongs to the source. Transfer existence of a well-order by elementarity. By transport along a bijection the same applies to any well-orderable carrier, with small carriers handled by an injection into a larger ordinal.

Second, there is a fine ρ-complete measure on Pρ(τ). Choose k with k(τ₀) = τ at a high target as above. Derive the measure on Pβ(τ₀) by testing images against the seed k “ τ₀. This works because τ₀ < ρ, the seed has order type τ₀ and indices below β are fixed. The measure belongs to the source rank, so its existence transfers to the target. The same seed verifies normality as in §4 below.

Throughout, one can use target heights above the ranks of the named data and their finite power sets by at least ω stages, putting the rank bounds in range too. The sources then have the corresponding room. The measure tests in question involve only actual sets in these full ranks.

## 3. A well-orderable enlargement of D

Assume (1). Let B consist of those z ∈ Pκ(τ) such that

    for every x ∈ Pρ(τ) there is d ∈ D with   x ∩ z ⊆ d ⊆ z.

Then B is well-orderable. Fix an order witnessing well-orderability of D and a fine ρ-complete measure on Pρ(τ). For each z ∈ B push that measure to D by choosing the first such d for each x. Call the result U_z. It determines z, since

    ξ ∈ z    iff    {d ∈ D | ξ ∈ d} ∈ U_z.

Use fineness for the forward implication and d ⊆ z for the reverse. Now apply §2 on the well-orderable carrier D. This uses just one order and one measure chosen at the outset. In particular there is no simultaneous selection of a separate approximation scheme for every z.

## 4. The seed belongs to B

Use W(κ) with τ, D, B and an order of B in range, taking the critical point α > ρ. Write

    i(α) = κ,     i(τ₀) = τ,     i(D₀) = D,     i(B₀) = B.

Use one tuple and ample target height. By elementarity D₀ covers every subset of τ₀ of order type < ρ by a subset of order type < α. The parameter ρ is fixed.

Set z = i “ τ₀. For any x ∈ Pρ(τ), pull x ∩ z back through i. This gives a subset of τ₀ of order type < ρ. It belongs to the full source rank, even though i itself need not belong there. Cover the pullback by d₀ ∈ D₀. As d₀ has order type < α,

    x ∩ z ⊆ i(d₀) = i “ d₀ ⊆ z,      i(d₀) ∈ D.

The middle equality follows by applying i to the increasing enumeration. Thus z ∈ B, since τ₀ < κ. The direction of the last inclusion is important. We need no approximating sets which guess individual negative bits outside z.

Form

    U₀ = { X ⊆ Pα(τ₀) | z ∈ i(X) }.

This is fine and α-complete and contains B₀. For normality let g have g(x) ∈ x on a U₀-large set. Then i(g)(z) ∈ z, so i(g)(z) = i(ξ) for some ξ < τ₀. The fiber at ξ is U₀-large. The whole U₀ has rank low enough to belong to the source. Transfer the assertion that such a normal fine measure containing B₀ exists. This gives (2) with the particular family B.

## 5. Restoration of Choice on the required rank

Now let τ = δ with W(δ) and let U witness (2). Fix an enumeration e of B by an ordinal. Use HOD with e and U as two fixed parameters, denoted H. This model satisfies ZFC. The enumeration e belongs to H, since its entries are sets of ordinals individually definable using their indices. Thus B belongs to H, and every member of B has order type < κ there as well. The whole ambient measure need not belong to H.

In H take the measure on its own Pκ(δ) given by

    X is large    iff    X ∩ B ∈ U.

Here X ranges over H-subsets of its carrier. This trace belongs to H by definability with the fixed parameters and heredity. It is an ultrafilter because B is large and all its members are available. Fineness, completeness and normality follow by restriction of the ambient tests to H-sequences and H-functions on B. This argument needs no computation of the rank preimage of H.

The no-cofinal-map argument in §2 at δ shows that δ is regular and strong limit in H. Indeed an H-injection of δ into a smaller power set would give an ambient surjection in the reverse direction using a default value. Project the H-measure by intersection to each ordinal λ with κ ≤ λ < δ. The resulting normal fine κ-complete measures belong to Vδ of H by their ranks, and the rank has all the sets involved in their verification. Hence

    (Vδ of H) satisfies ZFC + “κ is supercompact”.

If there are several W cardinals in [κ,δ), the same D works for each. Use finitely many measures and enumerations as fixed parameters to get the corresponding finite list of supercompacts in the same rank.

## 6. What is still needed

The sufficient family is stated purely in terms of sets of ordinals. For example, an inner model with Choice covering every ambient member of Pρ(δ) by a member of its own Pκ(δ) suffices. So does the coloring condition of [the extender note, §5](UNF-extenders.md#5-a-sufficient-coloring-hypothesis) by its well-orderable support argument at ρ. The coloring method is related to [Duncan, Goldberg and Karagila, Lemma 3.10](https://arxiv.org/abs/2611.05140). Neither hypothesis has been deduced here.

This also gives a test for any proposed obstruction. If there is no transitive set model of ZFC with a supercompact cardinal, then for every such triple and every well-orderable D ⊆ Pκ(δ) there must be a single subset of δ of order type < ρ lying in no member of D as a subset. For an arithmetic failure of soundness the same obstruction must persist in every small forcing extension preserving the three W cardinals, since forcing adds no natural numbers. In particular one may first use lower W cardinals for any fixed finite series of the dependent choice collapses in [the square argument](UNF-squares.md).

The two-collapse method for squares does not give the needed family. The collapse that enumerates all the small sets can also collapse κ. The thread argument descends a unique subset through a quotient. Normal fine ultrafilters need not be unique. The covering-family problem isolates a way to avoid that descent.
