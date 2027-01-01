> **Provenance.** Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/UNF-core.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# A core model argument for the Woodin lower bound

29 December 2026 · Research proof for review · Not machine checked

## 1. Claim and scope

I propose the following implication in ZF, with W as in [the embedding note](UNF-embeddings.md).

    If W(Θ), there is a transitive set model of ZFC + “there is a Woodin cardinal”.

This would give both of the following arithmetic bounds, subject to the preceding UNF interpretation.

    PA + UNF ⊢ RFN_Π⁰₂(ZFC + “there is a Woodin cardinal”)
    PA + UNF ⊢ RFN_Π⁰₂(ZFC + Weak Vopěnka)

The second line uses the definable-class scheme with set parameters. No coloring assumption is made. This proof takes a different route from [the direct collection argument](UNF-extenders.md). It does not show that the entire extender over the original HOD model belongs to that model. It aims to absorb bounded fragments over a single carefully chosen extender model, under the negation of the desired conclusion. Even the full sequence of those fragments need not be in that model.

The new elementary observation is in §5. Countably many high ultrapower representatives can be handled by one low-rank truth table. The inner model theory is concentrated in §§3 and 6. The most important point to check independently is the use of the countable reflection and copying arguments for a two-model phalanx in §6. The claim above is a proposed proof, not a previously published theorem being quoted.

## 2. The worlds used in the proof

Work in the original ZF universe V. Suppose toward a contradiction that there is no transitive set model of ZFC with a Woodin cardinal. Recall the hypothesis W(τ). For each η < τ < γ and a ∈ Vγ there is an elementary embedding

    j from V(γ̄+1) to V(γ+1),    γ̄ < τ,
    η < crit(j),    j(crit(j)) = τ,    a ∈ ran(j).

Here τ is an uncountable cardinal. It suffices to start with W(Θ). In fact at a smaller δ we need only the instance at the single height γ = δ + ω·2. Denote by L(δ) this local assertion with all η and all parameters a at that height.

To obtain L(δ), take a W(Θ) embedding at height Θ + ω·4 and let δ be its critical point. The target correctly sees L(Θ). The embedding graphs in that assertion, satisfaction for the indicated set structures and every parameter in question have rank below Θ + ω·4. The source height before the final successor is δ + ω·4 by elementarity, for example by counting successive limit ordinals above δ. Transfer gives L(δ) in this full source rank, hence in V. Alternatively, one may simply take δ and Θ to be the two W cardinals used in the earlier arguments.

Choose a W(Θ) map at γ = Θ + ω·2 with critical point Ω > δ. The measure U derived at Ω is a normal measure in V. Each of δ, Ω, Θ is regular in V and inaccessible in every transitive inner model with Choice and the same ordinals. For Ω, a cofinal function into Ω from a set of rank below Ω would map to a cofinal function into Θ with exactly the same values, by pointwise fixation. This also rules out an injection of Ω into any set of rank below Ω, by taking a partial inverse with a default value. At δ and Θ put the putative function in range of an appropriate small embedding whose critical point exceeds the rank of the domain. For the strong limit argument it suffices to handle arbitrary domains of bounded rank below the cardinal, so the one local height works. Apply the same fixed-input argument. These observations prove the assertions about regularity and inaccessibility, including the strong limit assertion in any Choice model.

Let H be HOD allowing U as a single fixed parameter. In H, U ∩ H is a normal measure on Ω. Put

    M = VΘ of H.

M is a transitive set model of ZFC with Ω measurable. We will also use a small forcing extension M[G] which is literally a transitive set inside V. In both M and M[G] we can use the anti-Woodin hypothesis of the core model theorems. For instance a proper class inner model with a Woodin cardinal in either world, taken over that world's set height, gives an actual transitive set model in V. The same applies to classes over their ranks at Ω. More explicitly, a first-order definition over one of the indicated set structures cuts out a set by satisfaction. In the measurable-height presentation, a proper class extender model below Ω is itself a set of height Ω. Thus we can also use the set-sized version of the background assumption below the measurable. There is no inference from the absence of a Woodin cardinal in one model to its absence in an arbitrary forcing extension outside V.

### Getting a particular code into M[G]

For every B ⊆ δ in V there is such an extension containing B, by the following instance of Vopěnka forcing. Use the nonempty OD with parameter U subsets of the ambient P(δ), ordered by inclusion. Code them in the canonical definable order by their ordinal indices, coding the order relation too. The order type is below Ω since otherwise Ω injects into P(P(δ)). Thus the coded forcing is in M and has size < Ω there. The decoding relation is used externally.

Take the filter of conditions whose decoded sets contain B. It is directed by finite intersection. Only the codes need to belong to M. Every dense set in M is OD with parameter U in V. The union of its decoded conditions covers P(δ), since a nonempty complement would itself give a condition refuting density. This proves genericity. The codes of tests for ξ ∈ B, as a sequence in ξ < δ, belong to M by definability and the bound on the coding ordinals. They recover B in M[G]. Valuating M-names gives an actual set in V. By smallness Ω stays measurable, as can also be seen by lifting the measure embedding with the unchanged generic. Cf. [Woodin on Vopěnka's theorem in ZF, §1.2](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=4).

## 3. Fix the model before choosing the small embedding

Use Mitchell–Steel indexing. Below the measurable Ω in M, let K be the core model and choose a fully iterable A₀-soundness witness P for K ‖ δ. That is, P is a thick proper class extender model at height Ω, agrees with K through the required initial segment, and the Σ₁-hull of every thick class in P contains the ordinals below δ. One can take the witness for a still higher inaccessible below Ω if desired, since Ω is measurable in M. The structure P, including its extender predicate, is a set in M. We keep this same structure throughout.

Here and below P ‖ α denotes the passive initial segment with the extender sequence restricted below α. At inaccessible α of P we identify its universe with Vα of P, by acceptability. At the height Ω the universe of P satisfies ZFC. In working with its predicate we use ordinary separation for each fixed formula in the language of the premouse. This can also be seen by reflecting the finitely many required formulas to a sufficiently high initial segment, using regularity of Ω and the size bounds on proper initial segments in M. The initial segment with its restricted predicate is coded in P.

We record the background facts used later, to specify the version of the absorption argument.

1. Existence of the witness is the standard theory below a measurable in the absence of an inner model with a Woodin cardinal. See [Schimmerling, A Core Model Toolbox and Guide, §§2.1–2.2](https://www.math.cmu.edu/~eschimme/papers/Toolbox.pdf#page=16) and the setup of [Schimmerling–Steel, The maximality of the core model, proof of Theorem 2.3](https://arxiv.org/pdf/math/9702206#page=4).
2. We use the small-forcing absoluteness of K below Ω and preservation of this witness in the extensions of §2. For K itself use Steel, The Core Model Iterability Problem, Theorem 5.18(3), restated in [Toolbox, Theorem 3.4](https://www.math.cmu.edu/~eschimme/papers/Toolbox.pdf#page=38). Its smallness condition holds by §2. For normal iterability via uniqueness see [Caicedo–Zeman, Lemma 12 and the discussion before Corollary 14](https://arxiv.org/pdf/1204.1006#page=12), applied at height Ω with the ground rank as inner model. See also Steel, The Core Model Iterability Problem, Lemma 5.12, in the setting with the measurable. For the use of a ground soundness witness in a small forcing extension compare [Cox–Zeman, Ideal projections and forcing projections, §4](https://www.math.uci.edu/~mzeman/RESEARCH/StatCatch-130727-rev.pdf#page=12).
3. Here is the relevant preservation detail about hulls. Keep the ground stationary reference set of inaccessibles for thickness throughout the comparison, discarding a bounded part below the forcing size. This is the fixed-reference convention of Caicedo–Zeman, p. 15. We make no assumption that recomputing A₀ from the new background construction would give precisely the original set. The ground reference set remains stationary. On the ground club witnessing goodness for P, inaccessibility, successor correctness and the absence of a total extender on the P-sequence at these points persist. Any new thick set contains a ground thick set. To check this, fix a name and a condition forcing thickness with the witnessing club and local clubs named. Shrink the club at Ω to a ground club forced included, using smallness. At each relevant inaccessible ξ in it, a name for an unbounded set in ξ⁺ closed under increasing ξ-sequences contains a ground ξ-club under that same condition. Indeed bound the possible next points above each ordinal using the size of the forcing. Take limit closure points of this ground bound of cofinality ξ. They are forced to be limit points of cofinality ξ and therefore to belong to the named set. These points form a ξ-club. Assemble the ground sets in M, including ξ itself when required by the thickness convention. Monotonicity of the hull and absoluteness of the fixed structure P give the hull assertion for new thick classes. For the precise local club requirement see [Toolbox, Definition 2.9](https://www.math.cmu.edu/~eschimme/papers/Toolbox.pdf#page=16). If full iterability is needed after normal iterability, follow the proof of Caicedo–Zeman Corollary 14. Compare with a fully iterable thick witness in the extension. Its thickness gives a non-dropping branch on the P side, hence an elementary map into an iterate of the fully iterable model, and full iterability by copying.
4. The absorption result used is [Caicedo–Zeman, Lemma 15](https://arxiv.org/pdf/1204.1006#page=15). Let λ < δ be a K-cardinal, F a (κ,λ)-extender over K and P′ = Ult(P,F). If the phalanx (P,P′,λ) is normally iterable and the two extender sequences agree below (λ⁺) of P′, then F ∈ P. Here a phalanx is the pair of models with the indicated common cutoff used when iterating them together. The lemma does not require imposing the initial segment condition on F in advance. Its conclusion is membership, which suffices. In particular we do not apply a theorem about countably certified extenders without checking certification.

## 4. The fragment to be absorbed

Take any function f from δ to δ belonging to P. We want to witness its Woodin test in P. In V define a relation R on pairs (b,t) as follows.

* b is a sequence of length ω of ordinals below δ.
* t is the complete first-order type of a pair of sequences (x,b) in the structure P with its premouse predicate, for some sequence x of length ω of members of P.

The sequences in the second clause are external. A formula mentions only finitely many entries, and t is a real via a fixed syntactic coding. The notation (b,t) ∈ R includes the existential quantifier over x. All x-entries may be arbitrarily high in P. By regularity of δ in V, R ⊆ Vδ. There is no assertion that R belongs to P, H or M.

Use L(δ) into the rank at δ + ω·2, putting in range the code for P ‖ δ, the graph of f, the club of closure points of f and R. Code the initial segment by its universe, membership and extender predicate, with any relevant extra relations as tagged subsets of Vδ. Restrict as before to get

    j from V(κ+ω+1) to V(δ+ω+1),    crit(j) = κ,    j(κ) = δ,
    j(P ‖ κ) = P ‖ δ,    j(f restricted to κ) = f,
    j(R ∩ Vκ) = R,    f “ κ ⊆ κ.

Indeed the preimage of a subset of Vδ in range is its trace on Vκ. Both κ and δ are inaccessible in P by the fixed-input calculation, and restriction of the code for the premouse gives its actual initial segment. Putting the closure club in range makes κ a limit point of that club.

Pick a P-successor cardinal λ greater also than the P-cardinality of the P-rank at f(κ), with

    max(κ, f(κ)) < λ < δ,    λ = (τ⁺) of P.

In particular τ ≥ κ. A successor is useful here. We will need a comparison fixing λ itself, beyond the automatic fixation of every smaller ordinal.

In V derive the short extender F on the ordinal support λ by

    X ∈ Fₐ    iff    a ∈ j(X),    for X ⊆ [κ]ⁿ in P and a ∈ [λ]ⁿ.

Finite supports are in increasing order with the ordinary projections. All P-subsets used here belong to P ‖ δ and agree with those of K. This whole relation is coded by a subset of δ using an enumeration in M, since P ‖ δ has size δ there. Apply §2 to the code and henceforth work also with the resulting M[G] containing F. The original j and R are still only used externally in V.

Coherence of projections and the ultrafilter tests follow from j. There is also simultaneous countable completeness. A countable list of large sets and finite supports in M[G] can be realized by an order-preserving assignment of the listed ordinals into κ. For this take the list of sets and the order and incidence pattern of the supports. These inputs are in the source of j. In the target, the actual supports realize all the image sets at once. Transfer the existence of the assignment to the source, then use the tree of finite attempts and rank absoluteness to obtain it in M[G]. Only the assignment needs to descend. In M[G] form the extender ultrapower P′ of P with its predicate, by the functions in P. We use the ordinary finite-support Łoś calculation. One may initially leave the ultrapower uncollapsed. The next argument proves its well-foundedness as well as the stronger property needed for copying.

## 5. The countable type calculation

Write dξ for the class of the identity on singleton arguments at the seed ξ < λ. Use the first-entry projection with singleton-set coding.

**Claim.** For any countable list of representatives [aₙ,hₙ] in M[G] and any countable list of named seeds ξᵢ < λ there is a sequence of actual members of P having in P the same complete type over the ξᵢ as the listed classes have in P′ over the dξᵢ. The realization exists in M[G].

First prove existence externally. Make a single sequence b of ordinals below λ by listing the named seeds and all the entries of the supports. With repetitions allowed, fix finite lists pₙ of positions giving the entries of aₙ, and positions for the named seeds. The schedule is coded by a real and is fixed by j. Pad an empty list using 0. For each u ∈ κ^ω put

    xₙ(u) = hₙ(u at positions pₙ),

with default ∅ for an invalid, non-increasing subtuple. Define D(u) to be the complete type in P of (x(u),u). The function D itself has rank below κ+ω, even though the list of hₙ need not be in the domain of j. The following holds in the full source rank.

    For all u ∈ κ^ω,    (u,D(u)) ∈ R ∩ Vκ.

Indeed the witnesses x(u) exist externally, and the pair has rank below κ by regularity. This statement tests membership in a predicate. It does not quantify in the source over the high witnesses. Therefore

    (b, j(D)(b)) ∈ R.

By definition there is a realization y in P with the parameter sequence b. To identify the type, fix one formula code e on finitely many entries. Make the finite set of positions q containing all its parameter positions and all the positions needed by the indicated functions. In P form the set Xₑ of assignments of ordinals below κ to these positions making the formula true after the indicated evaluations. This uses only finitely many hₙ and separation for the one fixed formula. We have

    e ∈ D(u)    iff    u restricted to q belongs to Xₑ.

The equivalence is a low-rank statement. Apply j and evaluate at b. Thus the e-bit of j(D)(b) is precisely membership of the selected subtuple of b in j(Xₑ). This is the Łoś test for the indicated representatives and seed classes. If positions repeat values or appear out of order, pull Xₑ back along the corresponding map from the increasing enumeration of the finite union of supports. That map on places is fixed by j. This proves the claim about the type in V. In particular no application of j to a high function hₙ occurred.

Now the desired type, computed from the ultrapower in M[G], is a real of M[G]. The list of ordinal parameters and the set structure P are there too. In M[G] use the tree of finite sequences from P satisfying the first finitely many type requirements whose variables are available, increasing the bound on requirement numbers at every level. The external realization gives a branch. A rank function in M[G] would preclude it. Choice in M[G] therefore gives an internal branch. This last step concerns an ordinary tree of attempts to realize a countable type.

**Consequences.** A descending ω-chain in P′ could be represented by such a list, giving a descending membership chain in P. Thus P′ is well-founded. Its height is Ω. Indeed any function on a finite power of κ in P has range bounded in rank below Ω. The representatives bounded at any given rank use fewer than Ω possibilities in M[G], by inaccessibility there. This bounds the ordinal of each ordinal representative below Ω, and the constants give the reverse bound. Collapse and write i for the ultrapower map.

### The low part and the endpoint

The map on the ultrapower of P ‖ κ given by

    k([a,h]) = j(h)(a)

is elementary into P ‖ δ, by the ordinary comparison on set structures. These are P-functions on finite powers of κ with values in P ‖ κ. Their graphs belong to P ‖ δ and have rank below κ+ω, even though the graphs need not belong to P ‖ κ. The domain identifies with P′ ‖ i(κ) by Łoś. We have k(dξ) = ξ for every ξ < λ. Induction using the increasing ordinal map gives dξ = ξ and k(ξ) = ξ for all ξ < λ. The constant classes below κ are fixed, whereas i(κ) ≥ λ > κ. Thus crit(i) = κ.

Since τ < λ is fixed, the ordinal defined as its successor cardinal in the target, namely λ, belongs to the range of k. Its preimage cannot be below λ and cannot exceed λ. Thus i(κ) > λ and k fixes λ. Set ν = (λ⁺) of P′. Then ν < i(κ). The first moved ordinal of k, if any, cannot be strictly between λ and ν, by applying k to a surjection from λ onto that ordinal in the domain. Consequently

    E of P restricted to ν = E of P′ restricted to ν.

Here E denotes the premouse extender sequence. Equality follows from the elementary comparison in the premouse language fixing ordinals below ν, using the canonical ordinal coding of the initial segments. Equivalently the comparison fixes each member of the common segment of hereditary size ≤ λ by the surjection argument. The comparison need not fix ν.

The countable type claim now says in M[G] that countable substructures of P′ can be mapped back into P preserving their full diagrams and fixing their named ordinals below λ. One can require the map to fix λ as well, by including τ and the defining successor formula. This is agreement with the identity on the first component of the phalanx. It does not assert a single embedding of the entire P′ into P.

## 6. Iterability and absorption

We detail the use of the countable test. Work in M[G], in the standard setting below the measurable Ω. We use normal iterability via the uniqueness strategy in the absence of an inner model with a Woodin cardinal.

We use the bad-tree reflection argument of [Schimmerling–Steel, proof of Theorem 2.3, pp. 4–5](https://arxiv.org/pdf/math/9702206#page=5), citing Steel §6.14. For the precise two-model situation see [Caicedo–Zeman, pp. 24–25, (9)–(10)](https://arxiv.org/pdf/1204.1006#page=24) and [their discussion of (14), p. 27](https://arxiv.org/pdf/1204.1006#page=27), citing Steel 2.4(b) and 6.13.

Suppose (P,P′,λ) is not normally iterable. The tree property at Ω reduces the issue to a bad tree of length < Ω. The cited truncation and reflection argument gives a sufficiently large successor cardinal μ of P, above δ and below Ω, with a bad normal tree on

    (N, N′, λ),    N = P ‖ μ,    N′ = Ult(N,F).

Use a countable elementary substructure of a sufficiently large H(χ) containing these data and the tree, and take its transitive collapse. In the notation of the cited reflection argument the collapsed tree on (N̄,N̄′,λ̄) is still a simple ill-behaved tree. The successor choice for μ matters in this step. This uses specialized bad-tree absoluteness, including for a putative tree of limit length with no cofinal well-founded branch. First-order elementarity of the countable hull by itself would be insufficient.

By acceptability, N = H(μ) of P on underlying sets. Its inclusion into P is Σ₀-elementary and cardinal preserving, since bijections between ordinals below μ in P are already in N. Likewise N′ identifies with P′ ‖ i(μ). Indeed every P-function from a finite power of κ into H(μ) of P belongs to H(μ) of P, by regularity of μ there. This proves the identification by Łoś, allowing a default value off a large set. It gives the same preservation for the inclusion of N′ into P′.

Let π₀ and π₁ be the uncollapse maps on N̄ and N̄′, followed by these inclusions. They are Σ₀-elementary and cardinal preserving, agree below λ̄, send λ̄ to λ, and map ordinals below λ̄ to ordinals below λ. Apply §5 to the countable range of π₁ in P′. Name as fixed parameters all its ordinals below λ, and include τ, λ in the diagram. The result is a map h from this range into P preserving the truth of every formula evaluated in the full P′ and P on the corresponding tuples. In particular it preserves cardinals, fixes the named ordinals and sends λ to λ by the successor formula. We obtain

    σ₀ = π₀,    σ₁ = h ∘ π₁,
    σ₀ restricted to λ̄ = σ₁ restricted to λ̄,
    σ₀ “ λ̄ ⊆ λ,    σ₁(λ̄) = λ.

Both maps are Σ₀-elementary and cardinal preserving into P. The cutoff λ̄ is a cardinal in N̄′ by the endpoint calculation and collapse. These are exactly the copying conditions on [Caicedo–Zeman, p. 24 immediately before (9)](https://arxiv.org/pdf/1204.1006#page=24), including their case of a phalanx mapping to a single premouse. Copying into P contradicts ill-behavior since P is iterable. This proves the normal iterability of (P,P′,λ).

Apply Caicedo–Zeman Lemma 15 in M[G]. The cardinal used for the soundness witness can be δ, larger than λ. Both are cardinals in the relevant models, with δ a cardinal of M[G] as well. For λ the lemma requires a K-cardinal, not a cardinal of the ambient forcing extension. K and P agree through δ. The fragment F measures exactly the required K-sets. Section 5 gives agreement through the required sequence length, and the preceding paragraphs give iterability. It follows that

    F ∈ P.

Since this is membership in the fixed ground set P, the conclusion holds in V. The forcing extension could depend on f, j and λ. The witness P was fixed before any of them.

## 7. The Woodin test

Return to the arbitrary f from δ to δ in P. The extender F has rank below δ and belongs to P. Its internal ultrapower in P uses exactly the same functions and comparisons as the construction above. The external well-foundedness suffices for internal well-foundedness. More explicitly on any bounded family of representatives the predecessor calculations can be made using values from a set in P. The internal transitive collapses of these set relations are the actual ones.

Let g = f restricted to κ. Then

    k(i(g)(κ)) = j(g)(κ) = f(κ) < λ.

The comparison fixes all ordinals below λ. Since κ < i(κ), i(g)(κ) = i(f)(κ), so

    f “ κ ⊆ κ,    crit(i) = κ,    i(f)(κ) = f(κ).

We need the rank at f(κ) of P in P′. We chose λ high enough that the entire P-rank at f(κ) has P-cardinality < λ. This was possible since δ is inaccessible in P. The sequence agreement through ν gives agreement of the passive initial segments there, which by acceptability contain every P-set of hereditary size < λ. Hence

    (V at i(f)(κ)) of P ⊆ P′.

This is the function characterization of a Woodin cardinal inside P, witnessed by extenders in P. It is enough to check inclusion using the set ultrapowers just described. Every f in P has now been treated, in the same P. This contradicts the initial assumption since P is a transitive set model of ZFC of height Ω.

## 8. What would follow for UNF

The earlier [small-embedding proof, §§7–8](UNF-embeddings.md) supplies W(Θ) and, if desired, the two-cardinal version. The intervening set-theoretic argument, including the use of core model theory, would be a fixed theorem of ZF. Thus the arithmetic transfer requires no new uniformization over iteration strategies. One uses a fixed set-theoretic proof and the same set-model satisfaction and arithmetic interpretation as before.

In a ZFC model with a Woodin cardinal d, its rank at d satisfies ZFC and the definable-class form of Weak Vopěnka. Given a class of that rank with parameters use its satisfaction definition as a subset of the rank in the larger model. Woodinness supplies strength for this predicate to every required height below d. The graph argument is [Wilson, Theorem 1.6, forward direction](https://arxiv.org/pdf/1907.00284#page=3). The homomorphism between the two selected set graphs has rank below d. One can also keep arbitrary class predicates coded by subsets of that rank in the larger model. Both set models have the original natural numbers.

**Scope of the proof review.** Sections 4–5 use only set-sized satisfaction and the stated small embedding, and work for a fixed appropriate P. In §6 the non-elementary inputs are bad-tree reflection for the indicated phalanx, copying with the two segment maps, and absorption. A check of the use of small-forcing preservation in §3 and of the exact phalanx conventions in §6 is especially important. There is no assertion of full extender collection for H in the general case. The direct interpolation problem over H from the preceding note remains open.
