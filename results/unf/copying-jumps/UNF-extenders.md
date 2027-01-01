> **Provenance.** Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/UNF-extenders.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: one word restated in §6 ("desired graph conclusion"). Not peer reviewed.

# Collecting the extender and a normal-measure Laver function

29 December 2026 · Paper proof for review

This continues [the measure argument](UNF-measures.md). The starting point in ZF is just W(ρ) and W(δ) for ρ < δ, where W is the small-embedding assertion of that note. There are two different conclusions.

* **Unconditional.** In the same Choice model as before, stationarily many κ below δ have a Laver function for normal measures guessing every set of hereditary size at most 2^κ. In particular o(κ) = (2^κ)⁺. We can also collect all components of the actual extender on any H-set of at most κ seeds. The word “all” here includes every finite tuple from the specified set, with one coherent choice across tuples. Moreover, a counterexample to Weak Vopěnka in the rank model would have to pass the growth test in §2.
* **Conditional.** A covering condition on small sets of ordinals gives the entire extender in H, makes δ Woodin there and proves Weak Vopěnka in Vδ of H. A single suitable coloring at a regular λ ≥ δ suffices to arrange the covering argument. I have not derived the covering or coloring from UNF.

No GCH is assumed. All results about UNF depend on the earlier proposed interpretation in [UNF-embeddings.md](UNF-embeddings.md). Sections 1–6 below are ordinary set theory and can be investigated independently.

## 1. The fixed model and the embeddings

Recall that W(τ) says τ is an uncountable cardinal and for all η < τ < γ and a ∈ Vγ there are γ̄ < τ, ā ∈ Vγ̄ and an elementary map

    i from V(γ̄+1) to V(γ+1),    η < crit(i),    i(crit(i)) = τ,    i(ā) = a.

By [§§2–3 of the measure argument](UNF-measures.md), fix a well-order T of the ambient ρ-complete ultrafilters on δ. Write

    H = HOD with fixed parameters T and, optionally, one further set p,
    Aξ = Vξ of H,    N = Aδ.

Allowing a fixed p in the definitions changes none of the proofs of trace closure. In particular H satisfies ZFC, δ is inaccessible in H and regular in V, and for every H-set D of H-cardinality ≤ δ, the restriction to H of any ambient ρ-complete ultrafilter on D belongs to H. To see this last assertion, use an H-injection of D into δ and the T-index of the pushforward. Pull the trace back in H. We will also use the well-order T to make individual ambient measures definable, even if they have members outside H.

Given any club C of δ in H and any finite list of subsets of Vδ in V, ask W(δ) to put δ, Aδ, C and the list in range at height δ + ω·2, with critical point κ above ρ and any prescribed bound below δ. As before, this gives

    j from V(κ+ω+1) to V(δ+ω+1),    crit(j) = κ,    j(κ) = δ,
    j(Aκ) = Aδ,    κ ∈ C.

Here we restrict the original embedding. Its source height before the last successor is κ + ω·2. Any subset of Vδ put in range has preimage its intersection with Vκ, by pointwise fixation of Vκ. We may include coded graphs of functions and predicates. Both κ and δ are inaccessible in H. Put A = Aκ.

For n finite and a ∈ (Aδ)ⁿ set

    Eₐ = { X ∈ H | X ⊆ Aⁿ and a ∈ j(X) }.

Every individual Eₐ is in H by trace closure. These measures obey the usual coordinate projections, including permutations and repetition. Throughout the note E refers to this particular assignment, with n included in the coding. In particular there is no freedom to substitute an unrelated measure for a given component. Neither invariance of T nor agreement of j with the definition of H is required.

## 2. An unconditional increase to maximal Mitchell order

In H construct a function ℓ on δ by recursion. At an inaccessible α < δ, if possible, choose a subset B of P(α) missed by ℓ restricted to α, meaning

    i_U(ℓ restricted to α)(α) ≠ B

for every normal measure U on α in H. Set ℓ(α) equal to such a B, using a fixed H-well-order of Aδ. At all other stages, including a stage with no missed target, use the empty set. All power sets in this recursion are internal to H. The values have rank at most α+1. Ultrapower evaluations here are set calculations on bounded ranks.

For an arbitrary club C use §1 with the graph of ℓ in range. Its preimage is ℓ restricted to κ, so

    j(ℓ restricted to κ)(κ) = ℓ(κ).

Let U be the trace on H of the normal measure derived from j at κ. It belongs to H by §1 and is normal there by the regressive-function test. In H let i_U be the transitive ultrapower. On the ultrapower of A(κ+20) there is the external elementary comparison

    k([f]) = j(f)(κ)    into j(A(κ+20)).

This follows from Łoś and elementarity on satisfaction for the two set structures, as in [§4 of the measure argument](UNF-measures.md). The comparison fixes κ since the normal seed is κ, and fixes all smaller ordinals. The ultrapower contains every H-subset X of κ by X = i_U(X) ∩ κ. The comparison fixes every such X, since it can test every ordinal below κ. Its target has exactly the H-subsets of κ at this level, because j(Aκ) = Aδ. Consequently if k(y) is an H-family of subsets of κ then y = k(y). Indeed y is a family of subsets of κ and membership in y can be checked on every H-subset of κ.

Apply this to y = i_U(ℓ restricted to κ)(κ). Its image is ℓ(κ), a family of subsets of κ. Hence y = ℓ(κ). This contradicts the choice at κ if any target was missed. Thus stationarily many κ in H have one function guessing all subsets of P(κ) by normal measures. The same proof works with any additional predicate and club put in range in §1.

### Decoding and Mitchell order

In ZFC a subset of P(κ) can code a pointed well-founded extensional relation on a subset of P(κ), using a uniform coding of tags and pairs of subsets by single subsets. Use a definable bijection between κ and two copies of κ and finitely many markers, absolute between the normal ultrapower and H, for instance by ordinal arithmetic on finite remainders. Every set of hereditary size ≤ 2^κ has such a code. The ultrapower contains all subsets of κ, computes the same coding, and decodes an actual well-founded code correctly by transitive collapse. Compose ℓ pointwise with the decoder at its argument, using a default on invalid codes. This gives the claimed Laver function into Vκ for all targets in H((2^κ)⁺), where H(ν) here denotes the usual hereditary size class inside the Choice model.

In particular the normal ultrapowers collectively capture every subset of 2^κ. Equivalently, one can code such a subset together with a well-order of P(κ) of order type 2^κ. By [Habič and Honzík, Proposition 10 and Definition 13](https://arxiv.org/pdf/1902.10638#page=4), the local capturing conclusion gives

    o(κ) = (2^κ)⁺.

For the lower bound, construct a Mitchell-increasing sequence of this length. Each preceding sequence has hereditary size at most 2^κ, so a normal ultrapower capturing it contains every preceding measure. Use Choice inside H for the recursion. The standard upper bound follows since any one normal ultrapower has at most 2^κ possible predecessor measures, represented by functions whose values at α are families of subsets of α on a measure-one set. There are at most 2^κ such functions after normalizing off that set, by inaccessibility. Well-founded induction bounds each rank strictly below (2^κ)⁺.

All these assertions at κ are absolute to N by the rank bounds, including the complete recursion of length (2^κ)⁺. Every class club definable over N with parameters is an H-set club in δ. Hence N has a stationary class, in the definable-club sense, of these cardinals. They can simultaneously have the earlier finite Radin and type properties by including the same parameters in §1. The normal measures which guess different targets need not be the same.

### A growth restriction on a counterexample to Weak Vopěnka

Suppose that in N a definable sequence of graphs Gα with parameters has unique backward homomorphisms and no forward homomorphisms between distinct indices. Work in H with this sequence of length δ, obtained by satisfaction for N. Then for stationarily many inaccessible κ below δ,

    for every β with κ < β < δ,    |vertices of Gβ| > 2^κ.

For each infinite α < δ, if possible, pick a β(α) > α violating the inequality at α. Recode the chosen graph as a graph Dα whose vertices are subsets of α. Save the isomorphism. At finite α or if no choice is possible use a fixed default graph on subsets of α. Make these choices in H. All chosen graphs and individual maps have rank below δ. Let I be the set of indices at which a violation was chosen. Put I and the graph of the D sequence in range in §1. Intersect any prescribed club with the club of closure points of the chosen index function, extended by zero outside I. We can also include the ℓ sequence.

Use the same normal ultrapower and comparison k as above. We have

    k(i_U(D restricted to κ)(κ)) = Dκ.

This time the comparison fixes the two parts of the graph. It fixes each H-subset of κ and each ordered pair of these subsets. All these candidates belong to the ultrapower. Hence it identifies exactly the vertex set and edge relation by membership, as in the argument for ℓ(κ). Thus Dκ is literally the graph computed at κ in the normal ultrapower.

Suppose κ ∈ I. Then I ∩ κ belongs to U since κ belongs to its j-image. For each α ∈ I ∩ κ, the chosen index β(α) is less than κ by closure. Thus there are homomorphisms Gκ → Dα on a U-large set, using the backward maps and the recodings. In H take their pointwise ultraproduct on constant inputs from Gκ. Explicitly evaluate the maps at each vertex and take its class modulo U, using a default value off the large set. Łoś gives a homomorphism

    Gκ → i_U(D restricted to κ)(κ) = Dκ.

Composing with the saved isomorphism gives a forbidden forward map to Gβ(κ). This map lies in N by its rank. Thus there is no violation at the selected κ. The same argument works if one assumes merely that backward maps exist and makes the necessary choices in H.

**Measure-one refinement.** For the Laver conclusion, the growth conclusion, or their conjunction, take the set S of good inaccessible κ in H as a further range parameter from the start. It is defined without the choice of j. The proof still gives κ ∈ S. The ambient normal measure derived at κ contains S ∩ κ. The measure belongs to the source rank, so its j-image is an ambient normal measure on δ containing S. Its trace on H is in H by §1. This proves the measure-one assertion for some normal measure on δ, which can depend on the graph sequence. In particular it gives stationarity, without asserting that S contains a club.

## 3. One ultrafilter for a whole system of components

Work with a fixed j from §1. Suppose S ⊆ Aδ is in H and there is an ambient ρ-complete ultrafilter U on an H-set I of H-size ≤ δ with an H-family

    (sᵢ | i ∈ I),    sᵢ ⊆ S,    |sᵢ| in H < κ,

such that {i | a ∈ sᵢ} belongs to U for every a ∈ S. These sets may overlap arbitrarily. U need not be normal or belong to H.

**Claim.** The full assignment a ↦ Eₐ on finite tuples from S belongs to H.

In H take one-to-one enumerations tᵢ of sᵢ of lengths τᵢ < κ. Each tᵢ lies in Aδ by regularity there. In H choose a family b with, for τ < κ,

    bτ from κ onto the H-functions from τ to A.

Such surjections exist by inaccessibility of κ in H. The family and its graph have rank below κ+ω, since each individual function in a range of bτ belongs to A. The property being transported is that bτ maps onto the functions in A with domain τ and values in A. This formulation holds in V since A = Vκ of H and κ is regular in H. Therefore j(bτ) hits tᵢ when τ = τᵢ. Take the least ξᵢ < δ mapped to tᵢ. This last choice is made in V and requires no well-order of the collection of embeddings.

In V define

    Qᵢ = { Y ⊆ κ | ξᵢ ∈ j(Y) },
    Q = { Z ⊆ I × κ | {i | Zᵢ ∈ Qᵢ} ∈ U },

where Zᵢ is the vertical section. Each Qᵢ is κ-complete and Q is ρ-complete, by intersecting the good index sets first. Thus Q restricted to H is a single member of H by §1. We do not use membership in H of the sequence of Qᵢ.

For a finite tuple a from S and X ⊆ Aⁿ in H, form in H the following subset Z(a,X) of I × κ. Include (i,ξ) when a has all its entries in sᵢ and the tuple obtained by reading bτᵢ(ξ) at their positions in tᵢ belongs to X. Allow the positions to repeat. For each such i the positions and τᵢ are fixed by j. Evaluating the image of this section at ξᵢ reads exactly a. Hence

    Z(a,X) ∈ Q restricted to H    iff    a ∈ j(X).

Here fineness and finite intersection give a U-large set of indices containing the entire tuple. All testing data on the left belong to H. Separation and Replacement in H recover the required function. This proves the claim.

**Unconditional instance.** For |S| in H ≤ κ take an H-injection from S into κ and use as sᵢ the preimage of i, for i < κ. Use the ambient derived normal measure on κ for U. Thus for any fixed enumeration of Aδ in H indexed by δ, the actual extender restricted to each initial segment of length less than (κ⁺) of H is in H. This conclusion makes no demand on the cofinality in V of that successor.

## 4. How small a failure must be

W(ρ) gives a ρ-complete fine ultrafilter on Pρ(δ), the subsets of δ of order type < ρ in V. Here and below small subsets of an ordinal are well-orderable by their inherited order. To verify the assertion choose i as in W(ρ) with δ in range and target height δ + ω·2. Write α = crit(i) and i(δ̄) = δ. In V the seed i “ δ̄ has order type δ̄ < ρ. Derive the ultrafilter on Pα(δ̄) at that seed,

    W = { X ⊆ Pα(δ̄) | i “ δ̄ ∈ i(X) }.

It is fine by the individual coordinates, and α-complete by fixed sequences of length < α. W belongs to the source rank, which has room for the powers and sequences in these tests. Transfer existence by elementarity. One can equally use δ replaced by any ordinal ≥ ρ.

There is a useful consequence of trace closure which does not use j.

**Interpolation.** For any B ⊆ δ in V the following are equivalent.

1. B belongs to H.
2. For every z ∈ Pρ(δ) in V there exists Y ∈ H, Y ⊆ δ, with Y ∩ z = B ∩ z.

Indeed z is bounded by regularity of δ in V, so in (2) we can require Y bounded. In H the set D of all its bounded subsets of δ has size δ by inaccessibility. Fix an H-well-order of D. For each z choose the first matching Y in this order, in V. Push the fine measure forward to D by this function. Its trace R belongs to H. Now in H recover

    B = { ξ < δ | { Y ∈ D | ξ ∈ Y } ∈ R }.

Fineness proves the equality. No simultaneous selection outside the fixed well-order was used. In particular we did not assume Pρ(δ) was well-orderable.

Code the extender by bits (a,X) as in §1. The set of possible tests has H-size δ. Consequently a missing extender must already fail interpolation on a single external list of fewer than ρ tests. This is an exact criterion. Interpolation only asks for a total H-set giving the prescribed answers on the list. It does not require this interpolating set to be an extender.

There are two useful refinements.

* If every external subset of δ of size < ρ is covered by a member of H of H-size ≤ κ, the whole E is in H. Indeed use an H-enumeration of Aδ and apply §3 to an H-cover of the seeds of the tests. Equivalently push the fine measure to chosen covers, and reduce the sizes of those covers to < κ by using initial segments and the normal measure on κ.
* Fix an H-bijection from δ onto Aδ. If E is missing, the least length θ of a missing initial segment in this enumeration satisfies

      (κ⁺) of H ≤ θ < δ,    cf in V of θ < ρ.

  For the strict upper bound, any small list of tests has bounded seed indices in δ. For the cofinality bound, if cf in V of θ were at least ρ, each small list using indices below θ would be bounded there as well. Use the earlier restriction to interpolate it, with default answer zero outside the restriction. Apply interpolation to the bit code for the θ-restriction. This proves the assertion, also allowing successor θ. To obtain a cardinal version, minimize the H-cardinality of any H-set of seeds whose restriction is missing and enumerate that set in H in its cardinal order. The identical argument gives an H-cardinal with the same bounds and small external cofinality.

The bound on the cofinality does not say θ is regular in H. Even at (κ⁺) of H, regularity there gives no automatic lower bound on its external cofinality.

## 5. A sufficient coloring hypothesis

Suppose some regular λ ≥ δ admits a map f from countably infinite subsets of λ into δ such that

    f “ [D]^ω = δ   for every unbounded D ⊆ λ.

This is implied by a failure of ω-Jónssonness at λ, by composing with a surjection onto δ. It also follows from a partition of the ordinals of cofinality ω below λ into δ stationary sets, by coloring according to supremum when possible. Indeed the limit points of any unbounded D contain a club, and a point of cofinality ω in that club is the supremum of a countable subset of D. The proof below adapts [Duncan, Goldberg and Karagila, Lemma 3.10, attributed to Solovay](https://arxiv.org/pdf/2611.05140#page=7), allowing a smaller color set and using the small-embedding version of W.

**Claim.** There is an ambient ρ-complete fine ultrafilter on Pρ(δ) concentrating on a well-orderable family.

Take i from W(ρ) with λ, δ and f in range, at height λ + ω·2. Denote their preimages by λ̄, δ̄ and g. Write α = crit(i). Let

    L = i “ λ̄,    η = sup L,    z = i “ δ̄.

Regularity gives η < λ. Call a subset of η an ω-club if it is unbounded and closed under suprema below η of increasing ω-sequences. The set L is an ω-club in η, by regularity of λ̄ and continuity of i at countable limits. In particular cf(η) = λ̄ > ω. We have

    f “ [L]^ω = z.

For each countable subset of L pull back through i. The resulting countable subset of λ̄ is in the full source rank and its i-image is its pointwise image. Use g and its surjectivity for the equality.

For any ω-club D in η, D ∩ L is unbounded by alternating least larger elements and taking an ω-supremum. Its preimage is unbounded in λ̄. Thus z ⊆ f “ [D]^ω by applying the defining condition for g to that preimage. It follows that

    z = ⋂ { f “ [D]^ω | D an ω-club in η }.

Now take the family of these intersections at all ordinals below λ of uncountable cofinality, retaining only results of order type < ρ. The family is well-orderable by least index and contains z. Crucially it is defined from parameters in range. Derive the measure on Pα(δ̄) at z as in §4. It contains the smaller family given by the same definition with g, λ̄ and α. This family is well-orderable in the source. Transfer the existence of the measure and its well-orderable support to the target. All subsets, countable enumerations, support families, measures and completeness tests are in the specified full ranks. This proves the claim.

Take an enumeration of the support as the extra fixed parameter p in §1, before selecting any j. The enumeration consists of sets of ordinals and is itself in H. Each entry has order type < ρ also in H. In §3 use as I the support itself. In H it has size ≤ δ since it consists of bounded subsets of δ. Restrict the ambient fine measure to this support, and transport each entry by an H-bijection from δ onto Aδ. Thus §3 applies with S = Aδ for every j selected in §1 in this one H.

This construction permits changing the original choice of H with T alone. Section 4, in contrast, applies to any of the fixed models in §1, including the original one. Neither argument requires the ambient set of all countable sequences to be well-orderable.

## 6. What the full extender gives

Assume that for each required parameter list we can collect E in H as above. Given B ⊆ Aδ in H put B in range as well. Then

    j(B ∩ Aκ) = B.

First, there is a particularly short route to the desired graph conclusion. For a finite tuple a, let Eₐ be as in §1. In H the operation

    X ↦ { a ∈ Aδ | {⟨x⟩ | x ∈ X} ∈ E_⟨a⟩ } = j(X),    X ⊆ Aκ in H,

is a set function recovered by Separation and Replacement. This is enough for a product argument. More explicitly, for a putative sequence of graphs definable over N, include the graph sequence in range. It is an H-set by satisfaction over N. Restrict to a club on which each graph below the cut belongs to the rank below the cut, using regularity of δ in H.

For each H-vertex v of the product over indices below κ its graph is a subset of Aκ. The operation above gives the actual j(v) in H. It is a vertex of the product over indices below δ and the assignment preserves edges, by elementarity in the full ambient ranks. Vertexhood and the edge conditions for these particular functions are absolute to H. This proves the homomorphism assertion in H without any identification of the preimage of its large product.

Compose the coordinate maps from Gκ into the small product, this homomorphism, and the projection onto G(κ+1). The backward coordinate maps exist uniquely by the hypothesized embedding of the opposite of Ord into graphs. Replacement in H collects them. The composite belongs to N by its rank since both endpoint graphs do. This contradicts the required absence of a forward map. This is the graph formulation of Weak Vopěnka for definable classes, as in [Wilson, Definition 1.1](https://arxiv.org/pdf/1907.00284#page=1).

### The actual strength witness

One gets more. In H take the finite-support extender ultrapower i_E using functions with domain Aⁿ and the measures Eₐ. Use concatenation to compare representatives with different supports. Coherence and the ordinary Łoś proof with Choice in H give elementarity.

To check well-foundedness, a descending sequence in H would give a sequence of supports aₙ and functions fₙ in H. For each adjacent pair form the large set Xₙ of paired arguments on which the next value belongs to the preceding value. The fₙ may have arbitrarily high ranks, but the sequence of Xₙ is in the domain of j, having rank bounded by κ plus a fixed finite amount with ordinary finite function coding. In the ambient target the sequence of supports realizes all j(Xₙ) at once, since j fixes the natural numbers. Reflect existence of a realizing sequence to the full source. Evaluating the original fₙ at this sequence gives a descending membership chain in V. This is impossible. The ultrapower is set-like, since predecessors of any representative may be represented using values from the union of its range together with a default, and a set of finite supports. Take its transitive collapse.

On the portion i_E(Aκ) the comparison is

    [a,f] ↦ j(f)(a),    f from Aⁿ to A in H.

Its range lies in Aδ and includes every element of Aδ via the identity function and singleton supports. It preserves and reflects equality and membership by definition. This is an isomorphism between transitive sets, so after collapse it is the identity. The same calculation on ordinals below i_E(κ) identifies these with precisely the ordinals below δ. Constants below κ are fixed, and i_E(κ) = δ. Thus in H

    crit(i_E) = κ,    i_E(Aκ) = Aδ,    i_E(B ∩ Aκ) = B.

The last equality is tested point by point using singleton supports. In particular Vδ of H is included in the target. This suffices for Woodinness of δ. For example, given f from δ to δ, include its graph as B and take κ closed under f. We have i_E(f)(κ) = f(κ) < δ, since the restriction of f to κ already maps to f. The target contains the required rank. Equivalently use the usual strength-for-predicates characterization.

## 7. Status for UNF

Subject to the earlier uniform arithmetic interpretation the unconditional result gives the proposed bound

    PA + UNF ⊢ RFN_Π⁰₂(ZFC + “there is a proper class of κ with o(κ) = (2^κ)⁺”).

One can keep the stronger Laver function assertion, the growth restriction, ES and the properties from the measure note. All the arguments for these statements work in the same transitive set model N with the same natural numbers. The proof uses only two W cardinals and uniform set satisfaction as in the previous arithmetic extraction.

The proof of Weak Vopěnka with Choice is conditional. A way to close the gap would be to prove the interpolation test of §4 for these specific extenders. It would suffice to interpolate their membership bits on each external list of fewer than ρ tests. That would avoid demanding a cover for arbitrary small sets, or any particular global behavior of the ω-club filter. The results here give no proof that the extra coloring hypothesis holds in the ZF interpretation of UNF.
