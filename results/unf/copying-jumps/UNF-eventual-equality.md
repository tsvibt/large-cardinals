> **Provenance.** Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/UNF-eventual-equality.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Eventual equality on cofinal sequences

29 December 2026 · Research proof for review · No proof assistant verification

The [sequence argument](UNF-sequence-atoms.md) gave a small set of labels for short sequences. Here I get a coding test for the supercompact bound. One can even allow a different bounded-rank parameter at each singular cardinal. The key fact is that a function invariant under finite changes can be tested on arbitrarily late tails. Section 4 handles families of codes without choosing enumerations.

## 1. Statement

Assume ZF + DC with W(κ) and W(λ), κ < λ. As in the previous note, W(δ) requires an uncountable cardinal δ and, for every η < δ < b and a ∈ Vb, an elementary embedding

    i : V(b₀+1) → V(b+1),   b₀ < δ,   η < crit(i),   i(crit(i)) = δ,

with a in the range.

Let X be the strictly increasing ω-sequences of ordinals below λ. Write σ(x) = sup ran(x), and write x E y if x(n) = y(n) for all sufficiently large n. The equivalence class [x] determines σ(x). For fixed σ of countable cofinality let Xσ be the x with σ(x) = σ.

Use the stationary set S of σ < λ of countable cofinality that are limits of uncountable cardinals θ such that no set of rank < θ maps cofinally into θ. In particular no set of rank < σ maps **onto** σ. We do allow maps from ω cofinal in σ.

**Coding test.** It suffices for a transitive set model of ZFC with a supercompact cardinal that the following hold for some fixed set p. For every σ in S on a club of λ, there is a function

    Fσ : Xσ / E → P(Vσ)

definable in V from ordinals, p and some z ∈ Vσ, such that disjoint sequences get different answers. Here and below disjoint means disjoint ranges. The parameter z, the ordinals and the definition may all vary with σ. A single given family of functions on these σ works as p, with no definability requirement on that family.

There is a more permissive test. Instead of a subset of Vσ allow a nonempty family

    Kσ([x]) ⊆ P(Vσ)

admitting an injection into Vζ for some ζ < σ. Neither ζ nor an injection need be part of the assignment. Require only that disjoint sequences get **different families**. They can overlap. This includes families individually well-orderable in size < σ. In particular it suffices to choose any nonempty subfamily of [x] of size < σ, coding the sequences by their graphs. No simultaneous enumerations are required.

**Multiplicity.** Suppose there is no transitive set model of ZFC with a supercompact cardinal. Fix p, an ordinal ν < λ and an ω-club C in λ. For stationarily many σ ∈ S, **every** assignment of the indicated kind definable from p, ordinals and some z ∈ Vσ has a constant family of pairwise disjoint sequences in Xσ with entries in C, indexed by a cardinal greater than ν. The sequences may depend on the assignment. In fact a single such family of sequences works simultaneously for all entries of any one Vσ-indexed list of assignments definable with these parameters.

**Individual consequence.** With p, C and ν as above, for stationarily many σ we can find more than ν disjoint x at that σ such that, for each such x, the following both hold even allowing p, the whole class [x], ordinals and an arbitrary z ∈ Vσ as parameters.

* No short cofinal subset of σ is definable, where short means order type < σ.
* No nonempty subfamily of [x] admitting an injection into some Vζ for ζ < σ is definable.

Thus it would already suffice for the supercompact model if, at every σ in S on a club, **each** class individually admitted such a definable subfamily. No uniform rule for the choices, parameters or definitions is required. See §7.

The parameter restriction matters. This does not exclude unrelated injections at each σ with no control on how they are defined. As a graph, a sequence in Xσ is a subset of Vσ. Its class is a set of such subsets. The identity assignment into P(P(Vσ)) works without a smallness restriction. At these σ the class itself has size σ. Fixing one sequence in it, finite initial segments together with a cutoff for agreement code all its finite modifications. Conversely every ordinal below σ can be the first entry if the unchanged tail starts sufficiently late. The natural family of all representatives therefore just misses the size test.

## 2. Preparing the labels

For the rest of the proof assume there is no such supercompact model. An ω-club in λ is unbounded and closed under suprema below λ of strictly increasing ω-sequences. Write X(D) for the sequences in X with entries in D.

Recall three facts from [the sequence argument, §§1–6](UNF-sequence-atoms.md).

1. No set of rank < λ maps cofinally into λ. Unboundedly many uncountable cardinals θ below λ have the corresponding property. Take critical points of high W(λ) maps. At such a critical point a proposed cofinal function on a lower-rank domain would map to a cofinal function into λ whose values were all fixed below the critical point. Limit points of the class of these kinds of cardinals form a club in λ. The countable-cofinality part of this club is stationary by taking increasing ω-sequences in intersections of clubs.
2. There are t : X → T with rank(T) < λ and a partition into positive atoms t⁻¹{d} for the filter generated by X(D) for ω-clubs D. Restrict the sequence result to the positive set X. Discard all null intersections of fibers with X simultaneously and assign a default positive label on their union. Equivalently apply the small quotient proof to X by extending Boolean tests by zero. Positivity means that every X(D) meets the fiber. Atomicity means that every subset of the fiber or its complement in that fiber misses some X(D).
3. The filter just used is closed under intersections indexed by a set of rank < λ, even without a given list of witnessing clubs. In brief put the family into the range of one high W(λ) map fixing the indices. The range contains a witness to each entry. Intersect all relevant witnessing ω-clubs in the range, which are indexed by a subset of a source rank below λ. To find a common point iterate the supremum of the next points ω times, using fact 1.

Let D_d consist of all B ⊆ X containing t⁻¹{d} ∩ X(D) for some ω-club D. It is an ultrafilter by atomicity. It has the closure of fact 3 by adjoining the complement of the fiber. For any g : X → Vβ, β < λ, and each d, there is a unique value selected by D_d, since otherwise the intersection of the complements of the fibers of g would be empty. Consequently on some X(D) the value of g is the selected value at its label. One ω-club works for any family of such tests indexed by a set of rank < λ, by fact 3 and uniqueness of the selected values.

## 3. Testing an invariant function on tails

Write Sⁿx for x with its first n entries dropped. Given y ∈ X let Pₙy prepend the ordinals 0 through n−1 to y when y(0) ≥ n, and return y otherwise. For all x ∈ X,

    Pₙ(Sⁿx) E x,       σ(Pₙ(Sⁿx)) = σ(x).

If f : X → λ is invariant under E, for d ∈ T and n < ω consider the unique ordinal a < λ, if any, satisfying

    {y | f(Pₙy) = a} ∈ D_d.

There may be no such ordinal. Define b(f) < λ to be the supremum of a+1 for all selected ordinals, with zero for the empty supremum. Fact 1 bounds it since the indices have rank < λ. For each β < λ use the bounded test

    y ↦ min(f(Pₙy), β).

Whenever this test takes its selected value at d = t(y) and the actual value is < β, that value is one of the ordinals counted in b(f). Therefore

    f(x) < β   implies   f(x) < b(f)                              (1)

whenever the test is correct at Sⁿx. The bound does not depend on β. This is why a bound on the label set alone can control outputs above the rank of that label set.

A second observation concerns an invariant function F with F(x) ⊆ Vσ(x). Use the test

    y ↦ F(Pₙy) ∩ Vβ.

If this test takes its selected value at Sⁿx and Sⁿx′ and the tail labels agree, then F(x) and F(x′) agree through Vβ. Hence when these agreements occur at cofinally many β below the common supremum, F(x) = F(x′). We will arrange the tests by choosing successive rows of ordinals. No tail-invariance of the label t is assumed.

## 4. Preparing arbitrary small families of codes

First we allow a given list of assignments. Section 6 handles ordinal definitions, including the order of the quantifiers.

Let K_u, u ∈ Vλ, be one given family of functions invariant under E with the small-family condition at x whenever σ(x) ∈ S and u ∈ Vσ(x). At all other inputs put K_u(x) = {∅}. Single codes are represented by singleton families.

For each u and x form the set L_u(x) of least separating levels for pairs of distinct a,b in K_u(x). The level is the least ξ < σ(x) with

    a ∩ Vξ ≠ b ∩ Vξ.

Such a level exists since σ(x) is a limit ordinal. Its set of possible values has order type < σ(x). Indeed, in the nondefault case the pairs inject into a set of rank < σ(x), hence cannot map onto σ(x) by §2. The same applies to their image if it has order type at least σ(x), by taking the first σ(x) entries. This argument uses only existence of an injection for this one family.

Let l_u(x) be the order type of L_u(x). Let e_{u,i}(x) be its i-th entry, or 0 if absent. These are invariant ordinal functions strictly below σ(x). Set

    r_u = b(l_u),
    h_u = sup { b(e_{u,i}) + 1 | i < r_u }.

Both are below λ. If (1) holds at x for l_u and for all e_{u,i} with i < r_u, each with some truncation above its actual value, then

    l_u(x) < r_u,       L_u(x) ⊆ h_u.

Consequently a ↦ a ∩ V(h_u) separates all members of K_u(x). We will ensure h_u < σ(x) for u ∈ Vσ(x).

For each u take the invariant code consisting of the following triples.

    (0, a ∩ V(h_u), ∅)     for a ∈ K_u(x)
    (1, a ∩ V(h_u), w)     for a ∈ K_u(x) and w ∈ a

Call the resulting set F_u(x). Use the empty code when h_u ≥ σ(x). This is a subset of Vσ(x) by closure under finite tuple coding. When the traces distinguish all members, the code recovers the whole family, including an empty member, by reading the entries for each tag-0 trace. No order on K_u(x) has been used.

## 5. The rows and the common answer

Fix ν < λ, an ω-club C in λ and an arbitrary ordinary club H in λ. Choose an uncountable cardinal χ between ν and λ with no cofinal map into χ from any set of smaller rank, sufficiently large that the functions from ω to T form a set of rank < χ. Such χ exist by §2.

We build increasing bounds βₙ and rows Yₙ of order type χ with

    χ < β₀,     βₙ < min Yₙ ≤ sup Yₙ < βₙ₊₁,     βₙ ∈ H.

Take the βₙ also in the club of limits described in §2. Require βₙ₊₁ to exceed all h_u with u ∈ V(βₙ), possible by fact 1 there. At stage n, with βₙ known, find one ω-club Dₙ on which all the following tests of y ∈ X(Dₙ) take their selected values at t(y).

* Take the truncated ordinal tests of §3 with β = βₙ and this n, for l_u and all e_{u,i} with u ∈ V(βₙ) and i < r_u.
* For every such u also test F_u(Pₙy) ∩ V(βₙ).

This is a family indexed by a set of rank < λ since the r_u in question are bounded below λ by §2. The tests have values in bounded ranks, so the last paragraph of §2 applies. Choose Yₙ in the intersection of C and D₀ through Dₙ above βₙ. This intersection is unbounded and λ is regular, so its first χ entries suffice. Only one successive choice of a club at each finite stage is required. All histories lie in a set, so DC gives the construction.

Set σ = supₙ βₙ. Then σ ∈ S ∩ H. For each j < χ let xⱼ(n) be entry j in Yₙ. These sequences have pairwise disjoint ranges, supremum σ and entries in C. Their nth tails lie in X(Dₙ). Thin the indices to a set J of order type χ on which the profiles

    ⟨ t(Sⁿxⱼ) | n < ω ⟩

are identical. In fact if every fiber were bounded in χ the suprema of its indices plus one would give a cofinal map from a set of rank < χ. An unbounded fiber has order type χ by regularity.

Fix u ∈ Vσ. Eventually u ∈ V(βₙ), and h_u < σ by construction. For any j ∈ J, take n sufficiently late that βₙ also exceeds l_u(xⱼ). Applying (1) shows that l_u(xⱼ) < r_u. For each i < r_u take n sufficiently late to exceed the corresponding e_{u,i}(xⱼ), obtaining e_{u,i}(xⱼ) < b(e_{u,i}). There is no need for one n to work for all i. Thus the codes of §4 recover the families for all j ∈ J.

At every sufficiently late n, F_u(xⱼ) ∩ V(βₙ) is the same for all j ∈ J by the common profile and the tests of the second kind. Taking the union gives equality of F_u(xⱼ) for all j ∈ J. Decoding gives equality of K_u(xⱼ). The same J works for every u ∈ Vσ. Since H was arbitrary this proves stationarity for a given Vλ-indexed family, tested at each σ on indices in Vσ.

In the single-code case one can skip §4 entirely and use just the second kind of test directly on the given codes. In particular, the construction for single codes requires only the common low-rank classification of bounded tests, without explicitly using the individual ultrafilters.

## 6. Local parameters and the order of the quantifiers

Fix p, C and ν. For each σ ∈ S and z ∈ Vσ consider all Vσ-indexed lists of allowed assignments definable from p,z and ordinals **that have no common constant disjoint family** of the size and kind in §1. A single assignment can be repeated to give a list. The test of failure refers to C and ν, which are fixed when selecting the list.

If there is such a list, use the first ordinal definition of one, otherwise take a default list. This selection is a set-theoretic construction. Use codes for unique definitions over some Vα with the indicated fixed parameters and finitely many ordinal parameters, with a set-like well-order of these codes. Set satisfaction is uniform. Reflection of each particular definition gives such a code for every ordinal-definable list in question, and conversely a unique definition over a rank is a definition in V with an extra ordinal parameter. The failure test on a candidate list is evaluated in V. Replacement supplies the chosen lists simultaneously.

Apply §§4–5 with u coding a pair (z,v). On x of supremum σ ∈ S, K_u(x) uses entry v of the chosen list at σ,z whenever both parameters belong to Vσ. Use defaults elsewhere. The pair belongs to Vσ whenever z and v do. On the resulting stationarily many σ, the family indexed by J works for every chosen list, which rules out a bad list for **any** z there. This gives exactly the multiplicity assertion of §1. It also proves the coding test by contraposition.

For clarity, simultaneous agreement across all ordinal definitions with one fixed J is not asserted. A bad list, if present, would itself be a single selectable object for that σ and z. This avoids any bound on the ordinal parameters needed to define it.

## 7. Even the whole equivalence class as a parameter

For each z ∈ Vλ and x with σ = σ(x) ∈ S and z ∈ Vσ, ask for a nonempty subfamily of [x] admitting an injection into some Vζ for ζ < σ, definable from p, [x], z and ordinals. Use the first such definition by §6, or {∅} if absent. These functions of x are invariant under E, since the entire class is unchanged. Use defaults at the other inputs. These are one given Vλ-indexed list as in §4.

Apply the rows of §5 to this list. If even one sequence x in the common family admitted such a subfamily for any z ∈ Vσ, the selected answer for this z would be the same for every other sequence in the family. It cannot be the default, since an infinite sequence as a graph is nonempty. It cannot be a nonempty subset of two distinct equivalence classes. This proves the second individual conclusion, with the definitions and parameters now allowed to depend on x itself.

For the first conclusion, at each z similarly take the first definable short cofinal subset B_z(x) of σ, or ∅ on failure. Use the truncation tests of §§3–5 on its order type and entries in place of l_u and e_{u,i}. These tests can be included in the very same construction by adding a second tag to the indices. In detail take r_z to be the b-bound for the order type and h_z to bound the b-bounds for entries indexed below r_z, using 0 for a missing entry. Require βₙ₊₁ above all these additional h_z for z ∈ V(βₙ). Then for each resulting sequence x and z ∈ Vσ, the order type is below r_z and every entry is below h_z < σ. This rules out cofinality. This part needs no thinning to a common profile.

There is also a shortcut from the first conclusion to the second. The union of the ranges of the sequences in such a subfamily would be a definable cofinal set. It has order type < σ since it is the image of the product of that subfamily with ω, which injects into a set of rank < σ. Thus for the individual conclusions alone one can dispense with the coding of arbitrary families in §4 and even with the thinning. The coding result also treats families whose members have no reason to be cofinal sequences.

In particular σ, which has countable cofinality in the ambient universe, is regular in HOD allowing p, [x] and individual parameters from Vσ. A cofinal function there with smaller domain would give a definable short cofinal subset by retaining record highs. The notation allows the class [x] as a single fixed parameter, without allowing its individual elements as parameters. The latter would trivially give a cofinal sequence.

## 8. What this gives for UNF

Use three W cardinals ρ < κ < λ in the [proposed interpretation](UNF-embeddings.md). Force with P(ω,ρ) as in [the collapse proof, §6](UNF-higher.md). This gives DC and preserves W(κ) and W(λ). A false arithmetic theorem of ZFC with a supercompact cardinal would remain false and rule out the transitive set model because the natural numbers are unchanged. Subject to the earlier interpretation this would force the multiplicity result here.

Compared with [the short cofinal set test](UNF-stationary.md), a rule may now use the whole class of a sequence modulo finitely many changes. It need not choose a cofinal set at the supremum or even choose one representative from the class. It can assign an unordered small family of codes and need distinguish only disjoint inputs. Compared with [the earlier coloring test](UNF-sequence-atoms.md), there is no single bound below λ on the ranks of these codes. They can use the full Vσ separately at each σ.

I have not constructed the required coding rules from UNF. In particular, coding a chosen sequence by its graph depends on the representative, and taking all graphs in the class misses the smallness bound. The argument does not show that small families of codes are available, or that UNF proves the proposed supercompact reflection bound.
