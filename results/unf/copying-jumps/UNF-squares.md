> **Provenance.** Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/UNF-squares.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader (Claude, claude-opus-5-6), for the two bounds displayed in section 1, assuming the published theorem of Jensen, Schimmerling, Schindler and Steel (Stacking mice, Theorem 0.1). The argument rests on UNF-embeddings.md, which is checked by a second reader, and uses the first two parts of section 6 of UNF-higher.md, a draft read by the same readers as part of it. Also checked by a second reader (Claude, claude-opus-5-6): the comparison with Replay Windows in section 7 (PA proves UNF → RW, and not the converse if PA + RW is consistent), assuming the same theorem and the published Martin–Steel theorem. The other statements in this file are draft. Changes at import: 1 link remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-unf-lower-strong-woodin-summary.md](../../../reviews/2026-12-31-claude-unf-lower-strong-woodin-summary.md), and for the comparison with Replay Windows [reviews/2026-12-31-claude-unf-weak-vopenka-and-rw-summary.md](../../../reviews/2026-12-31-claude-unf-weak-vopenka-and-rw-summary.md).

# Two successive collapses from UNF

29 December 2026 · Research proof for review · No proof assistant verification

## 1. Proposed result

Write W(ρ) for the following assertion in ZF. The ordinal ρ is an uncountable cardinal. For all η < ρ < γ and a ∈ Vγ there are γ₀ < ρ, a₀ ∈ Vγ₀ and an elementary embedding

    i : V(γ₀+1) → V(γ+1),     η < crit(i),     i(crit(i)) = ρ,     i(a₀) = a.

The [small embedding draft](UNF-embeddings.md) proposes that PA + UNF proves uniform Π⁰₂ reflection for ZF with four such cardinals. This is the only type of UNF input here. An optional set-sized presentation in §7 takes five such cardinals. The argument below is independent of the earlier [one-Woodin core model argument](UNF-core.md), its iterability questions and the fixed-source rank embedding scheme.

Let U be ZFC with a proper class of strong cardinals and a proper class of Woodin cardinals. I get the following proposed lower bounds.

    PA + UNF ⊢ RFN_Π⁰₂(U).
    PA + UNF ⊢ RFN_Π⁰₂(ZFC + infinitely many Woodin cardinals).

In particular the second theory in the display uses a single infinity assertion. We will interpret ZFC with failure of square at two consecutive regular cardinals and then use [Jensen, Schimmerling, Schindler and Steel, Stacking mice, Theorem 0.1](https://www.math.cmu.edu/~eschimme/papers/54.pdf#page=2). An alternative statement of the consequence is [Schimmerling, A Core Model Toolbox and Guide, Theorem 5.17](https://www.math.cmu.edu/~eschimme/papers/Toolbox.pdf#page=67). We use the stronger hypotheses as printed in Stacking mice. No variant of a premouse construction is needed here.

For a regular uncountable ordinal ν, write T(ν) for the following threading property. Every sequence of clubs Cξ in ξ for nonzero limit ξ < ν, coherent in the sense

    Cζ ∩ ξ = Cξ whenever ξ is a nonzero limit point of Cζ,

has a club D in ν with D ∩ ξ = Cξ at each nonzero limit point ξ of D. In the usual notation T(ν) says that □(ν) fails. With Choice, T(κ⁺) implies failure of Jensen's □κ. A thread through a sequence of order types ≤ κ would have initial segments of order type strictly greater than κ at limit points.

The new forcing argument is §§3–5. The lower square sequence can be added by the second collapse, so proving T(κ) at the first stage alone would leave a gap.

## 2. Collapse facts in ZF

Use DC below μ to mean dependent choice at every ordinal length < μ, allowing a move to depend on the whole previous sequence. The collapse P(μ,ρ) consists of partial functions on μ × ρ with domain of cardinality < μ and p(i,ξ) ∈ V(ξ+1), ordered by extension with stronger conditions smaller. Always compute the indicated ranks in the universe at the start of the collapse. At the first stage μ may be ω.

Here are the facts from [§6 of the higher-embedding note](UNF-higher.md#6-a-separate-argument-with-choice) that we need. Assume μ is infinite regular and DC below μ holds.

1. Closure by union gives no new sequences of ground objects of length < μ and preserves DC below μ. To decide a sequence, use the corresponding dependent choice in the ground to build a decreasing sequence of conditions deciding successive values. To choose a history in an extension, construct conditions and names together, using a bounded name set for the moves. At limits and at the end take unions. This applies also to arbitrary factors given by a subset of columns. The unused factor in the intermediate universe is still closed under these sequences, by the no-new-sequences assertion.
2. If W(ρ) and μ < ρ, the collapse makes ρ the regular successor of μ and gives DC below ρ. Each column enumerates its ground rank by density. For regularity put a name for a proposed short cofinal map, the forcing data and a condition forcing the claim in the range of a W(ρ) map. Its critical point α exceeds μ, the domain ordinal and the rank of the condition. The smaller collapse is P(μ,α), an initial factor whose conditions are all fixed. The lifted image of the smaller map is bounded by α, a contradiction. For DC of length μ put the name of a choice problem in range in the same way. The smaller set of available moves is well-orderable in the full extension, since its ground set of names has rank < ρ. Recursively choose legal moves using this order. Each proper history is in the smaller extension by closure of the tail. Its image is the history of the images because its length is < α. This gives a legal μ-play upstairs. A least length of failure of dependent choice would be a regular cardinal, by concatenating shorter histories along a cofinal sequence. This gives DC below ρ.
3. Any larger W cardinal survives forcing whose poset is of rank below that cardinal. Put the required names and forcing computations in range at a higher target and take the critical point above the rank of the poset. Lift using the identical generic filter and restrict to the requested extension rank. The usual fixed-surjection argument also verifies cardinality.

For clarity about these uses of rank embeddings, given i with critical point α and target critical image ρ, no ground set of rank below α maps cofinally into α. Otherwise elementarity would give a cofinal map into ρ with all values fixed below α. Here the source rank extends at least ω stages beyond α. In particular α is regular, so all conditions of P(μ,α) have rank below α. Likewise ρ is regular by applying W(ρ) with the proposed cofinal map in range. Small parameters can be required to be fixed.

In a lifting argument take a target rank above all relevant posets, names, rank bounds and forcing tables. One can use bounded name sets starting with the empty set, at successors taking the power set of the product of the preceding name set and the poset, and at limits taking unions. Valuations exhaust the corresponding ranks, by using all lower names and conditions forcing membership. Include the tables for both stages where needed, and the name sets for subsets of the ordinals under consideration. Bounded name recursions and forcing tables for fixed formulas are absolute in the preimage with the corresponding room. If i sends every condition of a smaller generic filter into the larger filter, sending a valuation to the valuation of its image name preserves the required formulas by the forcing theorem, applied also to their negations. There is no choice of names for an unbounded family of existential statements. Conditions deciding an individual witness can always be taken by strengthening. These conventions apply throughout.

## 3. Thread descent and a projection

**Thread descent.** In a ZF universe with countable dependent choice, suppose C is coherent on a limit ordinal α of uncountable cofinality. A forcing whose square preserves uncountable cofinality of α and countable dependent choice cannot add a thread to C. Indeed two threads agree, since their common limit points are unbounded by alternation of least next points along ω. If a condition forces a thread, the two copies of its name in the product below that condition therefore agree. No two extensions of the condition can decide membership of the same ordinal differently. The thread is defined already in the ground by the forcing relation. Clubhood and the thread equations on that set are absolute. We use this for countably closed forcing when DC below an uncountable μ is available.

**Projection lemma.** Work in ZF with DC below a regular uncountable μ. Let P be a collapse as above with lower cardinal α ≥ μ, with α regular. A prescribed cone P below a condition p is allowed. Suppose a nonempty set X maps onto that cone. Then the tree X to the power < μ, ordered by end extension, projects onto the cone, and over its generic the quotient is < μ closed. The same holds with an extra independent product factor closed under sequences of length < μ, provided this closure persists after the cone forcing.

To see this, fix the surjection. Start at p. On appending x, go to the condition named by x if it extends the current condition, and otherwise stay still. At limits take unions. This is a projection since every stronger condition is attainable by one more letter. The cone adds no sequences of length < μ and preserves DC below μ. For a generic filter H on it, the quotient consists of strings whose projections lie in H. For an increasing chain of strings of length < μ in this quotient, the chain is ground-model data. Its union is a ground string, and its projection is the union of the projected conditions. This union is in H. In fact for a ground chain, conditions extending the union or incompatible with some chain member form a dense set, by compatibility and union for partial functions. The generic meets this dense set and contains all members of the chain. This proves the closure of the quotient. The elementary projection factorization works in ZF by density, or by the dense map sending each string to its projection paired with the check name for the string. For density first decide the string and then extend it so that its projection strengthens the given cone condition.

Here is the use of that lemma. Let α < κ and let G₀ be generic for the initial part P(μ,α) of P(μ,κ). In V[G₀] let P be the collapse P(α,δ₀), where α is now a regular cardinal and α < δ₀ < κ. Assume there is a ground set of rank < κ containing names for all its conditions. Then the remaining columns can supply a generic H₀ for any prescribed cone of P, leaving a < μ closed quotient.

Indeed choose a column ξ with α ≤ ξ < κ whose ground rank V(ξ+1) contains all the names. Valuation with a default p on unsuitable inputs gives the surjection in the lemma. Initial-segment functions are dense in the column by regularity of μ and filling holes with the empty set. This is the full tree in V[G₀], since no short sequences of ground objects were added. The other columns are still closed after forcing with the cone because neither forcing has added short sequences. Thus one may factor the entire tail in this way, without altering which generic extension it gives. No well-order of X in V[G₀] is required.

## 4. The upper cardinal

Let μ be uncountable regular, assume DC below μ, and let μ < κ < δ with W(κ) and W(δ). Force in two steps

    G for P(μ,κ) over V,
    H for P(κ,δ) over V[G].

Write V* for V[G][H]. By §2, κ = μ⁺ and δ = κ⁺ are regular in V*, with DC below δ. The second forcing is computed anew in V[G]. I claim

    V* satisfies T(κ) and T(δ).

First prove the single-collapse version of T(δ) in V[G]. Suppose a condition forces a coherent sequence on δ with no thread. Put that condition, the sequence name and all necessary forcing data in range of a W(δ) map with critical point β higher than κ and the rank of the condition. The preimage collapse at β is an initial factor and conditions there are fixed. Take H containing the condition, and restrict to this factor, giving H₀. The smaller sequence has no thread in V[G][H₀] by elementarity of the assertion about forcing. The name sets include all possible subsets of β. In particular β has uncountable cofinality in that intermediate universe by the reflected regularity assertion.

The lifted map takes the smaller sequence to the larger and fixes all ordinals below β. Thus the smaller sequence is exactly the restriction of the larger one to β. To check this at ξ < β use that the value is a subset of ξ, so all its membership bits agree. Now Cβ threads the smaller sequence. The tail is < κ closed in V[G][H₀] and so is its square. By thread descent this is impossible. This proves T(δ).

## 5. The lower cardinal after the second collapse

Suppose a condition (p,q̇) forces a coherent sequence C on κ with no thread. In V use W(κ) to put this condition, κ, δ, the two-stage definition, the sequence name and all the required name sets and forcing tables in range of a single i. Take

    α = crit(i) > μ, rank(p),     i(α) = κ,      i(δ₀) = δ.

In particular α < δ₀ < κ. The preimage iteration first uses P(μ,α) with the same p, then P(α,δ₀) as computed in the first extension. Its condition forces that α is regular uncountable and that the smaller sequence has no thread. Include the first-stage assertion that α is regular already there, obtained by pulling back the corresponding forced assertion about κ. The condition and the name of the entire second poset are in the range by the original tuple choice. In particular the set of possible condition names on the smaller side has ground rank below κ. It can be taken to be the reflected bounded name set covering a rank containing the second poset.

Take G₀ for P(μ,α) containing p. By §3 factor the unused part of the first collapse to obtain H₀ generic over V[G₀] for P(α,δ₀) below the preimage second condition, followed by a < μ closed quotient. Let G be the resulting full P(μ,κ) generic. Thus

    V[G₀] ⊆ V[G₀][H₀] ⊆ V[G].

This construction takes place before taking H. The lifted map i₀ using G₀ and G exists on the required named structures in V[G], since all smaller first-stage conditions are fixed.

**Master condition.** In V[G] the filter H₀ has cardinality at most μ. Indeed all its possible conditions are valuations of a ground name set of rank < κ, which a column of G enumerates. A subset of the resulting well-orderable set is well-orderable. The family

    { i₀(h) | h ∈ H₀ }

is directed in P(κ,δ) in V[G]. Its union is a condition. For this cardinality calculation each domain is a small subset of the well-ordered κ × δ. Use its increasing enumeration in a fixed well-order, the regularity of κ and μ < κ. No choices of enumerations of non-well-orderable sets are needed. The union extends q̇ evaluated by G since the preimage condition belongs to H₀.

Take H containing this union. The two lifts now give, in V*, a map sending the smaller sequence in V[G₀][H₀] to C and fixing the ordinals below α. Again Cα threads the smaller sequence.

**Descending twice.** The thread Cα is a subset of α < κ, so it belongs to V[G] by < κ closure and DC below κ there. Between V[G₀][H₀] and V[G] we have exactly the quotient from §3. Its square is < μ closed. DC below μ holds in V[G₀][H₀] by the closure arguments and α is regular uncountable there. Hence §3 gives a thread already in V[G₀][H₀], contradicting the reflected forcing assertion.

We have proved T(κ) in the final extension. Using only the initial lift would have missed names for sequences added by H. Projecting to the entire reflected second forcing and taking a master condition is what addresses these names.

## 6. A model with Choice

Start with four increasing W cardinals. Use the first two in §2 starting with ω and then ω₁. This yields μ = ω₂ regular with DC below μ. Use the remaining two as κ and δ in §§4–5. In V* the four cardinals in order are ω₁, ω₂, ω₃, ω₄.

We can arrange an inner model of Choice with the same cardinals through δ and with the countable closure hypothesis in Stacking mice, as follows.

* For each of the four collapses retain the simultaneous enumerations of all smaller nonzero ordinals by its lower cardinal. These are obtained from the corresponding generic columns by giving an ordinal default value to other entries. Together these maps give one set of ordinal tuples.
* Just before the third collapse take the set of all sequences from ω to μ. It has rank below κ, so the third collapse supplies a surjection from μ onto it. Neither of the last two collapses adds any such sequences. Retain also this map, coded by ordinal tuples.
* Let A be a single set of ordinals coding these data, using an absolute ordinal pairing and finite tags. Take the class of hereditarily ordinal-definable sets with A allowed as an additional fixed parameter in V*. This HOD model satisfies ZFC. The maps are present by decoding. Thus its first four uncountable cardinals are exactly the four displayed ordinals, which remain regular there. For every infinite ordinal η < κ there is an injection into μ there, and the retained enumeration of μ-sequences of length ω gives η to the power ℵ₀ less than κ there.
* Each of T(κ) and T(δ) descends to this model. Given a coherent sequence in it, the outer thread is unique. A thread through one of its sequences is ordinal definable with A in V* by uniqueness and has only ordinals as members. Hence it belongs to this HOD model. Club and coherence assertions about the specified ordinals are absolute.

Consequently the final HOD model satisfies ZFC with κ = ℵ₃ regular, η to the power ℵ₀ below κ for all ordinals η < κ, and both ¬□(κ) and ¬□κ. The same construction with finitely many more W cardinals gives threading at any prescribed finite run of successive cardinals beginning at ℵ₃. Apply §§4–5 to adjacent stages. Subsequent collapses whose lower cardinal is above the cardinal in question add no subsets or coherent sequences on it, using ordinal pairing. The same HOD argument works with all the maps as one parameter.

## 7. Transfer and scope

Use Theorem 0.1 of Stacking mice with the parameters from §6. Its conclusion gives a sharp for a proper class model of U. Use the proper class model supplied by the sharp as described on p. 2 of that paper, relativizing each axiom as in the earlier UNF notes. This uses the published theorem as a black box. For the weaker goal of infinitely many Woodins one can cut the resulting model at a Woodin above the first ω Woodins. This gives a transitive set model of ZFC with the required sequence and with unchanged arithmetic.

For the uniform proof-code issue for U one can simply use the axiom-by-axiom interpretation of the definable inner model. A convenient additional precaution is to start with a fifth W cardinal Θ. It survives the four collapses and is inaccessible in the HOD model. For regularity use §2. For the strong limit property an injection from Θ into a smaller power set would yield a surjection onto Θ from a set of bounded rank by taking a partial inverse, impossible by W(Θ). All objects used to test the two square assertions, regularity and countable closure are below Θ. Apply the theorem in this ZFC rank, so the definable class model there is literally a set in the larger HOD model. For this use of set satisfaction, take the single fixed definition from the sharp and its parameter. In the ambient HOD model, truth in that subclass of the set rank is the satisfaction relation of a set. Each separation or replacement instance there follows uniformly on formula codes by using the satisfaction translation in the larger ZFC rank, with the corresponding scheme instance for the translated code. Equivalently one may work axiom by axiom over the four-cardinal interpretation. The four-cardinal argument already suffices for the two square failures.

The four set forcings, interpretation in HOD with one set parameter and application of the fixed set-theoretic theorem preserve the natural numbers. Pull back an arithmetic conclusion by forcing, using that a fixed arithmetic sentence has the same truth value in a set forcing extension, by induction on its formulas. The argument is syntactic and uses no generic over the finite system. For a uniform bound, the [earlier proof transformation](UNF-embeddings.md#8-a-consequence-with-choice-and-the-arithmetic-bound) is applied to the resulting ZF proof with four W cardinals (five for the optional presentation). The forcing and relativization translations, with the subformula lists for the separation and collection instances, are primitive recursive in the input proof. In particular one can first prove the single assertion of uniform Π⁰₂ soundness for ZFC with infinitely many Woodins using the set model, then transfer this Π⁰₂ assertion via the earlier bound.

With the paper derivation of [Replay Windows](../../rw/replay-windows/README.md) from ZFC with infinitely many Woodins, the second displayed bound in §1 implies PA proves UNF → RW. It also gives consistency of PA + RW. Thus if PA + RW is consistent, PA does not prove RW → UNF. This uses the internal derivability version of the RW upper bound. A theorem just about the standard natural numbers would not suffice.

The main points to check independently are the original small-embedding interpretation, preservation of W under the smaller forcings, the bounded forcing tables in §5 and the < μ closure of the quotient over the smaller second generic. The calculation here does not lift a small embedding between two full ranks of the same final universe. In particular V[G₀][H₀] thinks α regular, but V[G] has collapsed α to size μ. The thread descends because of uniqueness. The argument gives no such descent for arbitrary ultrafilters.
