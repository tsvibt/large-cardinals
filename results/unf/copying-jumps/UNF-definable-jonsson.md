> **Provenance.** Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/UNF-definable-jonsson.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Consecutive definably Jónsson cardinals in a model with Choice

29 December 2026 · Research proof for review · No proof assistant verification

This continues the [small quotient argument](UNF-sequence-atoms.md). A proposed arithmetic counterexample to the supercompact lower bound would give transitive **ZFC** models with the following partition properties on any prescribed finite block starting at ℵ₂. This gives a disjunctive reflection bound. I do not eliminate the second alternative.

Section 9 uses simultaneous omission to produce elementary embeddings into ranks of HOD with the indicated parameters. The definition of definably ω-Jónsson is due to Goldberg. See [Strongly compact cardinals and ordinal definability, §3](https://math.berkeley.edu/~goldberg/Papers/StronglyCompactCardinalsAndOrdinalDefinability.pdf) and [Aguilera, Bagaria and Lücke, §3.5](https://arxiv.org/pdf/2411.11568#page=19) for the version at other lengths. Those papers provide context for the target. The arguments below do not use converses of their large-cardinal implications.

## 1. The ZFC alternative

For each fixed integer n ≥ 2 let J(n) be the following assertion in ZFC. GCH holds at ℵ₀ through ℵₙ₋₁. Also □(ℵⱼ) fails for 2 ≤ j ≤ n, in the sense that each coherent sequence of single clubs has a thread. For each pair

    1 ≤ i < j ≤ n,       μ = ℵᵢ,       λ = ℵⱼ,       X = λ^(<μ),

where X consists of all functions from ordinals < μ into λ, there is a function

    t : X → μ

with both properties below. Allow colorings ordinal definable in the model from t and any additional parameter in H(λ), the sets of hereditary cardinality < λ. For D ⊆ λ write X(D) for the inputs with range in D. An ω-club is unbounded and closed at suprema below λ of strictly increasing ω-sequences.

1. For every β < λ and every allowed f : X → P(β), some ω-club D in λ satisfies

       x,y ∈ X(D) and t(x) = t(y)   imply   f(x) = f(y).

2. For every β < λ and every allowed f : X × β → λ some ω-club D in λ satisfies

       λ ∖ f[X(D) × β] is unbounded in λ.

In (2) the omitted colors are omitted simultaneously at every value of the extra argument. This gives preservation under small forcing that can add sequences, as proved in §8. The same labels work for all the indicated bounded tests. One can also take a single ω-club for any given list of fewer than λ allowed tests of the first kind, even with different defining parameters, by Choice and regularity inside this model.

In particular ℵⱼ is definably ρ-Jónsson for every infinite cardinal ρ < ℵⱼ₋₁. In fact for each allowed f on the ρ-element subsets, some ω-club of size ℵⱼ omits ℵⱼ colors on all its ρ-element subsets. Extend f to sequences by taking their ranges of size ρ and giving a default on other inputs. Every such subset is the range of one of those sequences. The statement for ρ = ω holds for **all** countably infinite subsets. The bound μ on the number of labels cannot be reduced for X, as witnessed by the lengths of the sequences.

There is an important asymmetry. The model satisfies Choice, so arbitrary colorings have no such restriction. It is the definability requirement, including how large a parameter is allowed, that makes this a candidate alternative.

**Proposed bound.** With the earlier UNF proof translations, PA + UNF proves uniform Π⁰₂ reflection for

    ZFC + (“there is a supercompact cardinal” or J(n))

for each fixed n. One can take the union over n by the monotonicity of the assertions. Section 10 explains the proof interpretation. This is not the assertion that the second alternative follows in the supercompact case.

## 2. Finite forcing setup

Use W(δ) as in [the higher-embedding note](UNF-higher.md). For any η < δ < b and any parameter in Vb there is an elementary embedding

    i : V(b₀+1) → V(b+1),     b₀ < δ,     η < crit(i),     i(crit(i)) = δ

with that parameter in the range. Here δ is an uncountable cardinal. Start in ZF with the following finite supply of W cardinals.

* Use λ₁ < ··· < λₙ₊₁ and Ω > λₙ₊₁.
* For each 1 ≤ i < n also use κᵢ strictly between λᵢ and λᵢ₊₁.

Put λ₀ = ω. Write M₀ for the ground universe and Mₖ for the universe after k stages. At stage k from 1 through n+1, use in Mₖ₋₁

    Pₖ = P(λₖ₋₁, λₖ),

the reverse-inclusion order of partial functions on λₖ₋₁ × λₖ with domain of size < λₖ₋₁ whose values in column ξ belong to V(ξ+1). Let Gₖ be the generic, identified with its union. A generic filter is recovered from the union by taking all ground conditions it extends, using the dense set of extensions of or conditions incompatible with each given condition.

We use [the one-stage proofs, §6](UNF-higher.md#6-a-separate-argument-with-choice). In Mₖ the first k uncountable cardinals are λ₁ through λₖ, they are regular, and DC holds at every length < λₖ. Stage k adds no sequences of length < λₖ₋₁ of earlier elements. Its generic enumerates each nonempty rank below λₖ from the preceding universe using a column with domain λₖ₋₁. Each higher W survives by the small-forcing argument. In particular W(Ω) holds in the last extension.

Assume for now that in each Mᵢ for 1 ≤ i < n there is no transitive set model of ZFC with a supercompact cardinal. This is the only use of the negative hypothesis. It is automatic in the arithmetic counterexample argument of §10.

## 3. The Choice model and the labels

In the final extension write G for the finite tuple of generic functions. Take

    H = HOD with G allowed as one fixed parameter,
    N = VΩ of H.

H satisfies ZFC. We allow G in definitions without assuming G is hereditarily definable. Any set of ordinal tuples definable from G and ordinals does belong to H. In particular every set of ordinal tuples of bounded finite arity belonging to Mₖ₋₁ of rank < λₖ belongs to H. It occurs at an ordinal index in a column of Gₖ. This observation applies also to a function such as t once written as a graph on ordinal sequences with ordinal values. Each individual sequence in such a graph is definable from G and ordinals by the same column observation, or from its own occurrence in a column. Thus heredity holds.

The no-cofinal-map property at Ω gives inaccessibility in H. An H-injection of Ω into a lower power set would yield a surjection in the other direction in the final extension. Regularity is immediate from outer regularity. Thus N is a transitive set model of ZFC. The simultaneous ordinal enumerations from the columns belong to N, so its first n+1 uncountable cardinals agree with the final extension. For k ≤ n−1 the subsets of λₖ in Mₖ₊₁ are all the final subsets since later stages add no such sequences. They are all enumerated by Gₖ₊₂ on a column of length λₖ₊₁. Retain just the subset values, giving a default elsewhere. This enumeration and its values belong to N. Cantor's theorem now gives the stated GCH assertions, including k = 0.

For the threading clause apply [the two-stage argument, §§3–5](UNF-squares.md) to stages j and j+1, with lower cardinal λⱼ₋₁ uncountable regular and DC below it. This covers j = 2 as well, since λ₁ = ω₁ suffices for the countably closed quotient argument. All later stages leave subsets of λⱼ unchanged. Coherent sequences on λⱼ are coded by such subsets via ordinal pairing. If a sequence belongs to N, its outer thread is unique by regularity of λⱼ and therefore definable from G and ordinals. Being a subset of λⱼ it belongs to N. This additional clause is independent of the no-model assumption. The preservation claims in §8 concern only the partition properties.

Fix i < j as in §1 for the rest of the proof. In Mᵢ use [the small quotient argument, §§1–5](UNF-sequence-atoms.md) with W(κᵢ), W(λⱼ), and an intermediate τ strictly between κᵢ and λᵢ₊₁ having no cofinal map from a set of smaller rank. High W(λᵢ₊₁) embeddings in Mᵢ supply τ. Restrict the classification there to X = λⱼ^(<λᵢ). Denote it by

    t₀ : X → T,       rank(T) < τ.

For every coloring of X into a rank below λⱼ in Mᵢ, equal labels imply equal colors on X(D) for some ω-club D in Mᵢ. This restriction just extends a test by a default at the other lengths. No atomicity assertion for the restricted labels is needed.

By closure, X is unchanged from Mᵢ through the last extension. Each such sequence is present in N, by the column observation at stage j+1. In Mᵢ₊₁ relabel T injectively into λᵢ by first occurrence in one fixed Gᵢ₊₁ column, using the enumeration of an entire rank containing T. Write t for the resulting function. It belongs to N by the observation at j+1. So does every ω-club in λⱼ from Mᵢ. Such clubs retain their closure since there are no new countable sequences after Mᵢ.

## 4. Capturing a bounded parameter

We will use that if B ⊆ η, η < λⱼ, belongs to the final extension, then for some α < λⱼ it belongs to

    Mⱼ₋₁[Gⱼ restricted to columns below α].                       (1)

Later stages after j cannot add B by closure. In Mⱼ₋₁ use a name for B and a condition p in the generic forcing that it is a subset of η. By W(λⱼ) take a small embedding with the name, forcing, p, η and the relevant name and forcing tables in range, with critical point α above η, λⱼ₋₁ and rank(p). Take the target high enough for all these parameters. The preimage forcing is exactly P(λⱼ₋₁,α). Its conditions are fixed, since α is regular in the full source rank and these conditions have rank < α. It is an initial product factor. The projection of Gⱼ is generic for it and contains p.

The lift on the bounded name structures, as in the one-stage proof, sends the valuation of the preimage name to B. On both sides these are subsets of the fixed ordinal η, all of whose elements are fixed. Membership therefore agrees at every ordinal below η, proving (1). We may increase the cutoff, in particular to include the column used for t if j = i+1. If j > i+1 then t is already in Mⱼ₋₁.

In N an arbitrary parameter in H(λⱼ) can be coded by a subset of an ordinal below λⱼ. Take a pointed well-founded extensional relation enumerating its transitive closure with the distinguished object included, and code ordinal pairs in a bounded ordinal. For example a relation on γ < λⱼ can use the ordinal product γ·γ and a tag. Its collapse recovers the parameter. We can thus use a parameter B as above in the definition of any of the colorings. We need no uniform choice of a code across all the parameters.

## 5. Why the coloring descends

Let L denote the intermediate universe (1) for the chosen B and t. Every allowed coloring of §1 belongs to L. It is essential to show this for definitions **in N**, since the whole generic tuple occurs in the outer definition of N.

At any stage k from j onwards, with earlier generics fixed, permute the row indices λₖ₋₁ in all the relevant columns of the forcing. At stage j use just the columns from α onwards. Given two conditions of this factor, a single permutation makes the first compatible with the second. Move its set of used indices into fresh indices avoiding both domains' row projections, by disjoint swaps. Both projections have size < λₖ₋₁ and are sets of ordinals. The same construction works for finite conditions at the first collapse.

Such a permutation π belongs to the universe immediately before the stage, and its graph on ordinals has rank below λₖ. Thus it is individually definable from G and ordinals by a column of Gₖ. It is also individually definable from the modified tuple G′ and ordinals by a column of the modified generic. The ordinal indices in the two definitions need not agree. Each tuple is then definable from the other and ordinals, by applying the permutation or its inverse in the specified columns. The extension after this stage is unchanged. Keep later generics literally unchanged since the later posets are specified from the intermediate universes and the fixed cardinals. We conclude in the final extension that

    HOD(G) = HOD(G′),       hence N(G) = N(G′).

Here HOD(G) uses the single-parameter convention of §3. The argument would require more justification for arbitrary permutations chosen in a partial extension. At the initial split stage j we always choose the permutation in Mⱼ₋₁. Both conditions in the remaining factor are members of the original factor in Mⱼ₋₁, and the disjoint swaps can be made there. This preserves the parameter B in the fixed initial factor. It also preserves t, which is either earlier or uses just that factor.

Use a fixed ordinal definition of f in N with B, t and ordinal parameters. Test the formula defining the value at an input (including the extra ordinal argument when present), with a default if the definition does not give a unique function of the required kind. For ordinal outputs test equality to a specified ordinal, and for subset outputs test each ordinal bit. All inputs x and test ordinals belong to L.

These tests are decided over L by the trivial condition of the remaining iteration. To see the iteration detail, start with the last stage. Opposite deciding conditions could be made compatible by the permutation just described, whereas the truth in the common extension is unchanged under permuting the generic. Thus the top decides. At the preceding stage apply the argument to the assertion that the remaining top forces the test. The later forcings are the same in the two versions of the intermediate extension, and for each common continuation the final N, parameters and tested truth are identical. Hence the two remaining forcing assertions agree by the forcing theorem. Continue backwards to the tail of stage j. This is a finite induction with the initial segment of that stage already fixed. It does not require ordinal-definable permutations.

The forcing relation over L for these tests reconstructs the ordinal graph or the bit graph by Separation. This proves the descent. In particular the possibly very high ranks of the ordinal definitions have not been used as a bound on the forcing below L.

## 6. Returning to the small classification

From Mᵢ to L there is a forcing Q of rank below λ = λⱼ. This uses all intervening stages up to j−1 and only the part of j on columns below α. In the case j = i+1 there is just that initial part. Here are details on size in ZF. Each intermediate collapse to λₖ for k < j has conditions of rank below λₖ in the preceding extension, and the last initial factor has bounded rank below λ by its domain and value bounds. Given a forcing of rank < λ, names covering a fixed extension rank < λ can be taken in a set of rank < λ by successively taking power sets of products with the forcing and taking unions at limits. Regularity of λ in Mᵢ bounds the ranks in that recursion. The successor step names a subset by all pairs of a lower name and a condition forcing membership. In the two-step forcing use this bounded set of possible names for the next condition, keeping pairs that force membership in the next poset. They suffice densely since one can strengthen to identify any one named condition with a name in this set. Repeat finitely. This supplies the asserted presentation without choosing simultaneous names.

For an L-coloring f : X → P(β) take one Q-name in Mᵢ and use the ground test at x given by

    {(q,ξ) ∈ Q × β | q forces ξ ∈ f(x)}.

Here ground inputs and ordinals use check names. The test has rank bounded below λ. By §3 the test depends only on t₀ on X(D) for a ground ω-club D. By the truth lemma, the actual answer in L then depends only on t there. The club D and all inputs are in N. This proves §1(1).

## 7. Omitting unboundedly many colors

Let f : X × β → λ be an allowed coloring, β < λ. Fix a Q-name for it as in §6 and a condition q₀ in the actual generic forcing that it is such a function. Use Q₀ for the part of Q below q₀. A fixed initial target may already have been collapsed to size μ by the time we reach L. For this reason we choose further truncations **after** bounding Q.

For each a < λ we show in N that there are an ω-club D and an ordinal ε > a below λ such that

    ε is omitted by f on X((a+1) ∪ D) × β.                            (2)

To prove this, work first in Mᵢ. Describe any mixed sequence as a template s filled with a sequence y of entries from the club. A template has length θ < μ and entries either ordinals ≤ a or a distinguished hole. Fill its holes in increasing order with the entries of y. The set R of these templates has rank < λ. If the length of y is wrong use a fixed default sequence. Write s[y] for the result.

Choose a cardinal τ′ strictly between a and λ so high that R × β × T × Q has rank < τ′ and no set of rank < τ′ maps cofinally into τ′. W(λ) in Mᵢ supplies it. Apply the classification to the one ground test of y

    {(s,b,q,ξ) ∈ R × β × Q₀ × τ′ | q forces f(s[y],b) = ξ}.

This has rank bounded below λ. On X(D) for a ground ω-club D the whole test is determined by the t₀ label. The possible values below τ′ forced by these tests are bounded in τ′. Indeed each (s,b,d,q) gives at most one such value by agreement at label d, using only y in X(D). Give undefined triples a default. The resulting map from R × β × T × Q₀ cannot be cofinal in τ′.

Choose ε in τ′ above that bound and a. Any sequence from (a+1) ∪ D is s[y] of the required form, by recording the entries ≤ a and leaving the other positions as holes. The sequence, its template and the remaining y are ground objects because no sequences of ordinals of length < μ were added. If the color were ε for any b < β, a condition of the Q-generic below the fixed condition would force it, a contradiction. The ground D belongs to N by §3. This proves (2).

Inside N use Choice to select Dₐ and εₐ for each a. The diagonal intersection

    D* = {ξ < λ | for all a < ξ, ξ ∈ Dₐ}

is an ω-club. For unboundedness, start above a given bound and recursively choose the next point in all Dₐ indexed at or below the current point. Such intersections are unbounded by regularity and ω-closure. At the countable limit each needed requirement holds on a tail. The same argument gives ω-closure of D*. For every a,

    D* ⊆ (a+1) ∪ Dₐ.

Thus f omits every εₐ on X(D*) × β, giving §1(2). The use of mixed templates is needed here. A diagonal intersection alone does not put the whole sequence into Dₐ.

## 8. What survives new short sequences

This section takes place entirely in ZFC, starting with the partition properties of §1 for one pair μ, λ and μ^(<μ) = μ. That equality follows here from the indicated GCH and regularity. Write V for this ZFC ground. Suppose P is a forcing of size ≤ μ with no antichain of size μ, and K is generic. Then in V[K] both conclusions of §1 still hold at μ, λ, **with a new common classifier t′ allowed in all definitions**. One may also keep the old t as an additional parameter. This asserts preservation of the partition properties, without requiring preservation of the GCH assumptions. The cardinals μ and λ stay regular.

For example at ℵ₂ this covers every ccc forcing of size at most ℵ₁, including one adding ℵ₁ Cohen reals. It would not suffice to restrict attention to old countable subsets.

### 8.1. Names for the inputs

Present P on an ordinal ≤ μ. For now allow definitions in the extension from ordinals, the ground t and a parameter of hereditary size < λ there. Fix one definition and actual parameter. As in §4 code the parameter by a subset of some β₀ < λ. Take a nice name for that subset, of hereditary size < λ in V, and a condition r in K forcing that the code and definition work. The name for the resulting function need not have small hereditary size. Its forcing tests are definable in V from t, ordinals and data of hereditary size < λ, by the definability of forcing for the fixed definition. In particular we can use §1 on the tests.

Use patterns u consisting of a base condition p ≤ r, an input length θ < μ and, for each pair (h,m) in θ × ω, an enumerated maximal antichain below p of size < μ. Order the slots (h,m,index in that antichain) lexicographically. Their order type is < μ. There are ≤ μ patterns, and a single enumeration of them and all their data has hereditary size < λ. Given a ground sequence y of the slot length, let x(u,y) be the name below p for the following sequence. For each (h,m) take the y-entry selected by the generic member of the antichain, then at each h take the supremum over m. Use a fixed default input for a length mismatch.

For a ground ω-club D in λ put in the extension

    D⁺ = {sup z | z is an ω-sequence of members of D}.

This is an ω-club containing D, by flattening countably many countable lists and regularity of λ. Every new input with entries in D⁺ is the value of some x(u,y) with p in K and y in the ground X(D). Indeed take names for a witnessing array of D-entries, strengthen in K below r to force the array and length requirements, and choose maximal antichains deciding each entry below that condition. All possible decided values are in D. This is why we took suprema in the names.

### 8.2. Simultaneous omission

For an allowed f with values in λ and an extra argument b < β < λ use in V the coloring

    (y,u,q,b) ↦ ξ   if q ≤ p and q forces f(x(u,y),b) = ξ,
                   0   if no such ξ is decided.

The three extra arguments together can be enumerated by an ordinal < λ using a parameter of hereditary size < λ. Apply §1(2) to get D and an unbounded ground set of omitted ordinals. They are still omitted on the new X(D⁺) × β. For any contrary value take the representation from §8.1 and a condition in K deciding that value below its base. This gives the forbidden ground color.

### 8.3. A single classification in the extension

For an allowed Boolean test A use the ground coloring of y by the set of pairs (u,q) with q below the base of u forcing x(u,y) ∈ A. This set is coded by a subset of μ. By §1(1) there is a ground ω-club D_A such that the ground test there depends only on t(y). Consequently for representations with y in the ground X(D_A) and base in K, the answer in the extension depends only on the pair

    (u,t(y)).

The test can vary while the universe of possible pairs stays fixed. Take all patterns with arbitrary base in P. For a particular test we may have started below a condition r. To apply this assertion to *all* patterns whose base is in K, use the pairs (u,q) with q below **both** that base and r in the ground coloring, using patterns over all P. The truth lemma gives the same conclusion since K contains r.

One ground ω-club can be used for any given list in V[K] of < λ such Boolean tests. For the choices here the ground set of clubs and the ground inputs may simply be used as sets in the extension. For each test choose a ground witness D_A in the extension. These ground sets are covered by a ground family of < λ ground ω-clubs. Indeed use a name for the list of witnesses of a fixed length < λ, strengthen to force membership in the ground set of ω-clubs, and collect the possible values of each entry. The forcing has size < λ and λ is regular. Intersect the ground family in V. For the resulting D, every new x in X(D⁺) has a representation good for the whole list, and all answers are determined by its pair.

Here is how to replace the possibly nonunique representations by actual labels that are themselves safe to use in definitions. In the extension start with the empty list of Boolean tests. If possible append an allowed test A such that on **every** ω-club there are two inputs agreeing on all earlier tests but differing on A. At a limit keep the whole list so far.

The process stops before μ⁺. Otherwise at each step choose one ground witnessing club for the new test. For all tests through this step take a common ground club as above, then take two witnessing inputs on its D⁺ and representations good for all these tests. Their two pairs have opposite answers on the new test and equal answers on all earlier tests. The same two pairs cannot be used at a later step, because each test has a fixed answer on each pair realized over its own chosen club. There are only μ possible ordered pairs of pairs.

To control definability, at each step choose one parameter in H(λ) enabling an addition. For that parameter take the first successful test in the canonical enumeration by ordinal definition codes with that parameter and t. Use unique definitions over ranks ordered by codes with set-sized initial segments. Choice suffices for this recursion, for example by temporarily well-ordering H(λ) for the parameter choices. The final list can be reconstructed just from t and the recorded sequence of chosen parameters, which itself belongs to H(λ). No well-order of H(λ) needs to be recorded.

On some X(D⁺) the vector of all answers on the final list assumes ≤ μ values. In the entire new domain retain each vector whose fiber meets X(C) for every ω-club C. There are ≤ μ such vectors. To check that the other vectors disappear together, discard the ≤ μ nonpositive vectors occurring on X(D⁺) by intersecting their witnessing ω-clubs with D⁺. There is at least one retained vector. Record an injection of the retained vectors into μ as one more H(λ) parameter, since each vector has length < μ⁺. Define t′ by that injection, with a default for all other vectors.

Every allowed Boolean test is determined by the final vector on some ω-club by the stopping rule. Restrict further to the club where only retained vectors occur. Intersecting < λ clubs handles all bits of a subset of β < λ at once. This proves §1(1) with t′. Both properties now allow t′ itself as a parameter, since its definition used only t and H(λ) data. In this proof one need not assume that V is definable in the extension from a small parameter. The ground representations were used to bound the recursion, not in its defining rule.

### 8.4. Separation by arbitrarily many Cohen reals

There is a sharp difference between the two conclusions of §1. After adding any number of Cohen reals, §1(2) continues to hold for definitions from the old t, ordinals and arbitrary H(λ) parameters in the extension. If the continuum exceeds μ then §1(1) fails for every possible new classifier into μ, even for a single parameter-free coloring.

Use finite binary conditions on I × ω. We can suppose |I| ≥ μ. Fix an actual parameter, code and condition r as in §8.1. By the countable chain condition a nice name for its bounded ordinal code uses a set S of < λ Cohen coordinates. Include the support of r in S. Choose a ground block B ⊆ I containing S with at least μ further coordinates and size < λ. For convenience take I to be an ordinal. The large poset and its forcing relation are definable from this ordinal. All the particular data in S and B can be given by their order types and the relative positions of S in B, with the remaining coordinates of I treated symmetrically. More explicitly, by reindexing the forcing at the outset take S to be an initial segment and B the segment of length ot(S) + μ. Thus the code name, r and the forcing on B have hereditary size < λ.

Repeat §8.2 using patterns, antichains and deciding conditions on B but testing the definition of f by the **full** forcing relation. The number of patterns is < λ. Indeed for any infinite ν with μ ≤ ν < λ the finite GCH segment gives ν^(<μ) = ν, since ν is a regular successor in that segment and 2^(ν⁻) = ν. This uses the GCH hypothesis of §1 when |B| > μ. All tests and enumerations still use only the permitted parameters. Get D and an unbounded set E of omitted colors in the ground.

Suppose an input over D⁺ gives a color in E in the full extension. Use §8.1 in the full forcing to represent that input, and strengthen the base in the generic to decide the offending value. Altogether the pattern and deciding condition use < μ coordinates outside S. Permute those into B ∖ S, fixing S. The full forcing preserves the tested assertion under this change of names, because the definition and parameter name are fixed. The moved antichains are maximal below the moved base even in the block forcing, and the moved deciding condition is on B. Hence the moved pattern, the same ground y from D, and that condition give a forbidden ground color. No permutation of an actual generic is needed to belong to that generic.

For failure of §1(1), on inputs of length ω give x the real

    {m < ω | x(2m) < x(2m+1)}.

Use the empty set at other lengths. Every real occurs over every D containing two distinct ordinals. Thus no classifier with fewer labels than reals can work.

In particular, starting with J(n) one can have the continuum above ℵₙ and retain the simultaneous definable omission conclusions for all the pairs of §1, including at ℵ₂ on all countably infinite subsets. The original models of §1 and these Cohen extensions serve different purposes.

## 9. Elementary embeddings in the ZFC alternative

Work in a model of J(n) and fix one pair μ, λ and p ∈ H(λ). Write

    K = HOD with p as a single fixed parameter.

This includes ordinary HOD by taking p empty. All the results in this section hold also for K defined with both t and p. Compare the elementary-embedding formulation in [Goldberg, Corollary 3.6](https://math.berkeley.edu/~goldberg/Papers/StronglyCompactCardinalsAndOrdinalDefinability.pdf#page=11). We do not assume a strongly compact cardinal here.

* λ is measurable in K. In fact there is a partition in K into at most μ pieces (counted externally), each stationary on the ordinals of external cofinality ω, on which every K-subset of λ is constant modulo the ambient nonstationary ideal restricted to that cofinality.
* For every ordinal θ > λ and a < λ there is an elementary embedding

      j : M → Vθ of K,     M transitive,
      a < crit(j) < λ,     j(λ) = λ.

  The range on λ contains an ω-club and misses an unbounded subset of λ. The map is continuous at every limit ordinal in M of **external** cofinality < μ. In particular cf(crit(j)) ≥ μ externally, with equality when λ = μ⁺. We may arrange that all ordinals ≤ a are fixed. The range is closed under sequences of length < μ of its elements whenever those sequences belong to the target.

### Getting the measures without putting t in the parameters

Write S for the ordinals in λ of cofinality ω. On S the labels d < μ of the one-term sequences give sets

    S_d = {ξ ∈ S | t(⟨ξ⟩) = d}.

Every K-subset of λ is an allowed Boolean test. On each S_d it is constant modulo the nonstationary ideal, since an ω-club contains all points of countable cofinality in its ordinary closure. Discard nonstationary S_d. There are ≤ μ remaining sets and their union covers S modulo a nonstationary set. They need not belong to K.

Starting with an empty list, append the first K-subset of λ in the canonical K-order which splits some current membership profile into two stationary parts on S. A profile is the set of indices so far whose test contains a point. At each step of length < μ⁺ there is a club where each remaining S_d has one fixed profile, by intersecting < λ clubs. Consequently a split separates two previously indistinguishable labels permanently. The process terminates at a length < μ⁺ because there are only μ ordered pairs of labels.

This recursion uses only p and ordinals in the ambient universe. Its list belongs to K by heredity. The set of profiles with stationary fiber on S belongs to K too. In fact the set of stationary profiles is definable from p and ordinals, and each profile of any point is recoverable from the list and that ordinal. There are ≤ μ stationary profiles and their fibers cover S modulo a nonstationary set, by the same common club calculation. Take the profile fibers on **all** λ and merge the leftover points with the first stationary profile. This is the claimed K-partition. On the part B of any one stationary profile, the stopping rule implies that

    U_B = {A ∈ K ∩ P(λ) | (B ∩ S) ∖ A is nonstationary in the ambient model}

is an ultrafilter on the K-subsets. It belongs to K by its definition from p and ordinals and the heredity of its elements. Completeness and normality for K-families follow from the club filter and diagonal intersections in the ambient model. It is nonprincipal. This gives the measurability assertion in a single ordinary HOD for every λ in the stated block.

The proof still works after adding arbitrarily many Cohen reals. Only the one-term classification is needed. For a new K-subset of λ with a bounded parameter, take a block and condition as in §8.4. For each ξ < λ the set of block conditions below r forcing membership of ξ by the full forcing is coded by a subset of an ordinal < λ. This is a ground test to which §1(1) applies on one-term inputs. Membership is recovered using just the block generic. Indeed two conditions deciding oppositely cannot have compatible block restrictions, since a permutation outside the block could then make them compatible without changing the definition. Thus each restriction of a deciding condition already decides. The ground ω-club used in the test contains the points of cofinality ω of an ordinary ground club even in the extension, since ccc forcing preserves cofinalities. The recursion above therefore applies in that extension. This deals with definitions in the new HOD, not just the old measures.

### Building the range

Let A be the target Vθ of K. Use its well-order definable in the ambient model from p and ordinals to select Skolem functions for the membership structure. Include constants for λ and all ordinals ≤ a. Include also the following operations, one of each kind at every arity ρ < μ.

* Given a sequence of ordinals in A return its supremum if in A.
* Given a sequence of elements of A return that sequence as an object if in A.

Give each partial operation an arbitrary fixed default in A. This family, including the Skolem functions, is uniformly definable from the permitted data. The operations are evaluated externally.

There is a list of length β < λ of all well-founded expression trees in these operations with variable leaves accepting ordinals below λ, up to coding of the trees. Each node has < μ children, each finite level has size < μ, and the tree has size < μ by uncountable regularity of μ. Code such trees on ordinals < μ with operation indices and an order of the variable leaves. There are at most ν^(<μ) = ν codes for ν = max(μ,|a|), using the finite GCH segment. One enumeration of the codes is in H(λ). No table of the Skolem functions is required as a parameter.

Apply §1(2) to the allowed coloring of an input sequence and a tree index by the ordinal below λ obtained by evaluation, using zero for other outputs or a wrong number of leaves. Obtain D. The hull Y generated by the ordinals of D under all the operations consists exactly of evaluations of these trees. In particular it is closed under the infinitary operations. Joining < μ well-founded trees under one new root still gives a well-founded tree of size < μ. Now

    Y ≺ A,       D ⊆ Y ∩ λ,       λ ∖ (Y ∩ λ) is unbounded in λ.

Take j to be the inverse of the Mostowski collapse of Y. The order type of Y ∩ λ is λ and λ ∈ Y, giving j(λ) = λ. Its critical point is the first ordinal missing from Y, which is above a. If a limit ordinal in M has an external cofinal sequence of length < μ, the supremum of the pointwise images belongs to Y by the supremum operation. It must be the image of the limit, since it is the least upper bound even in the range. This proves the continuity and cofinality claims. The second operation gives the asserted relative closure.

### Scope

The embedding construction only needs the omission half of §1 and the bound on expression codes. For adjacent cardinals it even works in the large Cohen extensions in §8.4. Here is how to remove the counting hypothesis in that case. The operation indices can be coded by ordinals < μ via one H(λ) parameter, since |a| ≤ μ. Every individual tree code can therefore be encoded by a binary relation on some ordinal < μ, with a designated bound, using regularity of μ to bound the indices. Use a fixed ordinal pairing. A sequence of two distinct values from D can encode arbitrary bits by repeating the first or the second. More precisely use one extra index < μ for the ordinal length of the bit string, read two distinct markers, then that many bits, then the variable entries. Use zero for invalid codes. The whole input still has length < μ. Every tree and valuation from D is tested by the resulting allowed coloring, regardless of the number of trees in the extension. Thus the embeddings and the measures survive there for adjacent pairs, even though the full classification fails for sufficiently large continuum.

The rank in the target is an actual K-rank. The source is a transitive collapse. We have not shown that it is a full rank of K, or that the pointwise images needed for a supercompact measure are sets of K.

## 10. Arithmetic consequence and remaining question

For fixed n the construction uses 2n+1 W cardinals, including Ω. These are available in the [proposed UNF interpretation](UNF-embeddings.md). If an arithmetic Π⁰₂ theorem of ZFC plus the disjunction in §1 were false, then none of the finitely many intermediate forcing interpretations could have a transitive set model of ZFC with a supercompact. Such a model would satisfy the disjunction and have the same natural numbers. The preceding argument would therefore give N satisfying ZFC + J(n), with the same natural numbers, again a contradiction.

For the proof-code formulation, one can reason over ZF that either one of the intermediate stages has a condition forcing existence of a transitive set model of the first alternative, or the entire iteration forces existence of N satisfying the second. Set satisfaction verifies the relevant arithmetic proof in either model. In particular the no-model assumption is never transferred upwards through forcing by mere absoluteness. Work with the same arithmetic counterexample throughout. J(n) is a first-order assertion using ordinal definitions via unique definitions over set ranks. For the union take n to dominate the finitely many indices actually used in a proof. The construction uses finitely many iterations of the usual forcing and interpretation templates, with n read off the proof code. As elsewhere in this project the claimed uniformity over PA is a paper proof relying on the earlier translations, with no formal verification.

**Consequence for the search.** It suffices to show in ZFC that J(n) for some fixed n yields the desired arithmetic soundness, or that some instance of J(n) is impossible. One direct target is an ordinal-definable coloring using the proposed common t itself and one H(λ) parameter. Another is to exploit the simultaneous HOD measures and elementary hulls in §9. A general ZFC ω-Jónsson function using a well-order of the entire set of countable sequences is insufficient unless one proves the required definability. Neither the exclusion of J(n) nor a supercompact lower bound from it is proved here.
