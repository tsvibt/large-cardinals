> **Provenance.** Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/UNF-measures.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# From two weakly supercompact cardinals to a proper class of μ-measurables with Choice

29 December 2026 · Paper proof for review

The argument starts in ordinary ZF. Its only input from UNF is the two-cardinal instance of [Local actions and rank embeddings, §§7–8](UNF-embeddings.md). The later [unbounded-image argument](UNF-higher.md), forcing and core model theory are unnecessary here.

## 1. Result

Write W(δ) for the assertion that δ is an uncountable cardinal and, whenever η < δ < γ and a ∈ Vγ, there exist γ̄ < δ, ā ∈ Vγ̄ and an elementary embedding

    j from V(γ̄+1) to V(γ+1),   η < crit(j),   j(crit(j)) = δ,   j(ā) = a.

Use V(ξ) and Vξ interchangeably. The proof uses the version with the freely specified lower bound η.

**Claim in ZF.** Suppose ρ < δ, W(ρ) and W(δ). There is a transitive set model of ZFC in which stationarily many ordinals, in the sense of meeting every definable class club with parameters, are μ-measurable. At each of the indicated cardinals the model satisfies the single assertion that for every positive integer n some ultrapower has at least n derived Radin measures. There is even one sequence of measures indexed by the positive integers whose every finite prefix has the stated property, in the sense of §4. There is also the additional reflection property in §6.

A cardinal κ is μ-measurable if some ultrapower i with critical point κ contains its derived normal measure in the target, i.e.

    { X ⊆ κ | κ ∈ i(X) } ∈ Ult(V,D),    i = i_D.

Here D can be taken to be a κ-complete ultrafilter on κ. The letter μ is part of the name. It does not denote an additional cardinal parameter. See [Mitchell, Inner models for large cardinals, §5.1](https://people.clas.ufl.edu/wjm/files/inner_model_history.pdf#page=25) and [Goldberg, Generalizations of the Ultrapower Axiom, p. 2](https://math.berkeley.edu/~goldberg/Papers/GeneralizationsOfUA.pdf#page=2) for the measure and Radin terminology. Below we specify the exact finite statements to avoid indexing conventions.

Consequently the proposed arithmetic bound includes

    PA + UNF ⊢ RFN_Π⁰₂(ZFC + “there is a proper class of μ-measurable cardinals”).

One can keep ES, the scheme “Ord is essentially subtle”, and the stronger conclusions described below. This improves the separate finite-collapse argument for ℵₖ measurables. It supplies genuine ultrafilters in a model with Choice. It does not assert that the original embeddings belong to that model.

## 2. A well-order of all the relevant ultrafilters

Let M_ρ(τ) be the set of all ρ-complete ultrafilters on the ordinal τ, including principal ones. We use completeness for well-ordered families of length < ρ.

**Lemma.** W(ρ) implies that M_ρ(τ) is well-orderable for each τ ≥ ρ.

The inspiration is Kunen's least-seed argument as presented in [Duncan, Goldberg and Karagila, Lemma 3.8 and Corollary 3.9](https://arxiv.org/abs/2611.05140). The point here is to run the seed calculation on the *smaller* side of a Magidor embedding and then transfer the existence of the order.

First, no set of rank < ρ maps cofinally into ρ. Otherwise use W(ρ) with the function in range, taking the critical point above the rank of its domain. The preimage function has the identical domain and takes its values below the critical point. Evaluation at every fixed input contradicts cofinality. In particular there is no injection of ρ into any set of rank < ρ, since a partial inverse can be made total with default value zero. The same fixed-input argument applies at the critical point κ of any rank embedding here whose source contains V(κ+ω). It only needs to send a putative cofinal map to a cofinal map into the critical image.

Now a ρ-complete ultrafilter D on an ordinal is closed under intersections indexed by any I of rank < ρ. Given X_i ∈ D, partition the ordinal according to the set of indices i at which a point belongs to X_i. The realized patterns in the power set of I are well-ordered by their first occurrences. Their order type is < ρ by the preceding paragraph. Some fiber belongs to D by completeness, and its pattern must be all of I. This avoids choosing a missed index from each of a family of nonempty sets.

Choose i from V(γ̄+1) to V(γ+1) by W(ρ), with γ = τ + ω·2 and τ in the range. Write α = crit(i), i(τ̄) = τ. The two ranks compute the appropriate ultrafilter sets correctly. Indeed γ̄ = τ̄ + ω·2 by elementarity. One can identify γ as the largest ordinal of the target, a limit ordinal with exactly one limit ordinal strictly between τ and γ. This avoids needing a coded recursion reaching the very top. All subsets, families witnessing failure of completeness, and well-orders involved have ample rank room.

For each U ∈ M_α(τ̄) put

    c(U) = min ⋂ { i(X) | X ∈ U }.

This exists. Each i(X) belongs to the ρ-complete ultrafilter i(U), and the indexing set U has rank < ρ since τ̄ < ρ. Moreover

    X ∈ U  iff  c(U) ∈ i(X)    for every X ⊆ τ̄,

by complements. Thus c is injective. Its values may be too high for the smaller rank, but the relation c(U) < c(U′) on the smaller ultrafilter set has low rank and belongs to the source. Elementarity now gives a well-order of M_ρ(τ) in the target, hence in V. This proves the lemma.

## 3. A single inner model closed under restrictions of measures

Take **one** well-order T of M_ρ(δ). Let H be the class of hereditarily ordinal-definable sets allowing T as one additional fixed parameter. Thus H satisfies ZFC. We do not need T ∈ H. Every individual member of M_ρ(δ) is ordinal definable with T by its position in the order.

For ρ ≤ κ ≤ δ and any κ-complete ultrafilter U in V on κ,

    U ∩ H ∈ H.

Indeed push U forward by the inclusion into δ. Recover U from this pushforward and κ. Its restriction to H is definable using T and ordinals, and each member is hereditarily definable with T. The restriction is a κ-complete ultrafilter for H-subsets and H-sequences. This argument also works on any set A in H for which H has a bijection from κ onto A. Pull back along that bijection before applying the argument on κ, then push the restriction forward in H. No uniform external choice of the bijections is required.

The ordinal δ is inaccessible in H by the no-cofinal-map argument. Regularity is immediate, and any violation of the strong limit property in the Choice model would give an injection of δ into a set of rank < δ. It is also measurable there. For example take a W(δ) embedding with target sufficiently high. Its derived normal measure on the critical point belongs to the source rank, so elementarity gives a normal measure on δ, and the target has enough rank to test normality and completeness correctly. Restrict to H as above. The same argument for inaccessibility applies to the critical points used below.

Write A_ξ = Vξ of H. Our eventual set model is N = A_δ. It satisfies ZFC since δ is inaccessible in H. To use the formula for H in the following construction, all the sets A_ξ and all the relevant intersections with H are formed in V by the ordinary definition with parameter T.

## 4. The finite measures when the ranks match

Suppose ρ < κ < θ ≤ δ, θ and κ are inaccessible in H, and we have an ambient elementary embedding

    j from V(κ+ω+1) to V(θ+ω+1),
    crit(j) = κ,   j(κ) = θ,   j(A_κ) = A_θ.

Here j acts on full V-ranks. We make no assumption that j maps H into H. Write A = A_κ. The set A has cardinality κ in H. For each s ∈ A_θ define

    B_s = { X ⊆ A in V | s ∈ j(X) },
    D_s = B_s ∩ H.

The first is a κ-complete ultrafilter in V. The proof uses j on complements and on sequences of length < κ of subsets of A. The full domain includes all those sequences. The second is a κ-complete ultrafilter in H **belonging to H** by §3. Its rank is at most κ plus a fixed finite amount, so it belongs to A_θ. Although each D_s belongs to H we do not infer that the function s ↦ D_s belongs to H.

Recursively in V form finite tuples and measures

    s₁ = ⟨κ⟩,    D₁ = D_{s₁},
    s_{n+1} = ⟨κ,D₁,…,Dₙ⟩,    D_{n+1} = D_{s_{n+1}}.

Every finite tuple is in A_θ because H is closed under finite tuples and each of its entries is there. This is the crucial use of the **same** trace model for all the measures.

**Ultrapower calculation.** For n ≥ 1 form iₙ, the ultrapower in H by Dₙ, using the transitive collapse. It has critical point κ. In this ultrapower the seed [id] is literally sₙ, and for every 1 ≤ l ≤ n we have

    D_l = { X ⊆ A in H | s_l ∈ iₙ(X) }.

Here are details, including the identification of the coordinates. On the required low-rank functions in H the comparison sends

    [f] ↦ j(f)(sₙ).

It preserves and reflects equality and membership by the definition of Dₙ. More precisely use functions from A into the set structure A_{κ+20} and take the target to be j(A_{κ+20}). By Łoś and application of j to the formulas relativized to these set structures the comparison is elementary. These functions and their graphs lie strictly inside the given source. The set ultrapower identifies with the corresponding rank of the full ultrapower by Łoś. All ordinal, tuple and subset calculations below are bounded there.

The comparison fixes A pointwise on constant representatives, since the ultrapower fixes each member of A by completeness and the hereditary size bound in H. The first coordinate of [id] maps to κ. It must be κ itself since all smaller ordinals are fixed and the comparison is increasing on ordinals. In particular iₙ(κ) > κ, since that coordinate is below iₙ(κ). The target computes its rank at κ as A, by agreement of j(A) = A_θ with H through κ. Hence the comparison fixes the set A as well. Equivalently, evaluate the rank operation at that first coordinate.

Every H-subset X of A belongs to the ultrapower because X = iₙ(X) ∩ A. Here A itself belongs to the transitive ultrapower since its rank at κ is A, using fixation of its members and containment in H. The comparison fixes X since its image is a subset of A and it fixes all points of A. Therefore a later coordinate mapping to D_l must be D_l itself. In detail the coordinate is a family of subsets of A by the comparison, and membership is checked on every H-subset of A, all of which are available and fixed. This proves [id] = sₙ. Testing the shorter tuples against iₙ(X) now gives the displayed equations.

In particular for n = 2 the target contains D₁. Under the coding ξ ↦ ⟨ξ⟩ this gives exactly the normal measure

    { X ⊆ κ in H | κ ∈ i₂(X) }.

Thus κ is μ-measurable in H. The ultrafilter on A giving i₂ can be transported to κ by an H-bijection. For arbitrary n the equations are the finite Radin recursion with first entry κ, using n measures. Every proper prefix required for that recursion is in the target of iₙ.

For clarity about the first-order assertion, one can use ultrafilters D₁,…,Dₙ on A, each κ-complete in the model, and require that the transitive ultrapower by Dₙ have critical point κ, seed ⟨κ,D₁,…,D_{n−1}⟩ and the displayed derived-measure equations. One may require the analogous conditions for every shorter prefix as well. All these tests use only a set ultrapower of the rank at κ+20, or the equivalent relations on representatives. Thus they agree between H and N when κ < δ. They hold for **all internal n** by the finite recursion in V and agreement on ω. The particular external sequence need not have been shown to belong to H.

**One coherent sequence in H.** In H form the set tree of all finite lists passing those tests at every nonempty prefix, ordered by extension. Every finite list from our external construction belongs to H by finite closure, and the sequence in V gives a branch. A well-founded rank function for the tree in H would contradict this branch in V, since the comparisons of its ordinal values are absolute. Hence H, which has Choice, has a branch. The tree and the branch belong to N as well, by their ranks. This proves the stronger first-order statement that there is one sequence indexed by the positive integers witnessing all the finite tests. In what follows the finite measure property includes this branch assertion.

This argument does not give a single elementary embedding witnessing the whole infinite sequence. The ultrapowers for different finite lengths can be different.

## 5. Getting these embeddings on a stationary set

Fix an arbitrary club C ⊆ δ in H. It remains club in V by absoluteness of the ordinal conditions. Use W(δ) at γ = δ + ω·2 with the tuple (δ,A_δ,C) in the range and with critical point κ > ρ. The source height before the final successor is κ + ω·2 by the same ordinal observation as in §2. Restrict the embedding to the rank at κ+ω+1. It has exactly the rank endpoints of §4 with θ = δ.

The preimage of A_δ is A_κ. In fact the preimage is a subset of Vκ by elementarity, and j fixes every element of Vκ, so membership there agrees exactly. Likewise the preimage of C is C ∩ κ. It is unbounded in κ by elementarity, so κ ∈ C. This argument needs the parameter A_δ in the range and makes no assumption of invariance of its definition or of the auxiliary well-order T. The critical point is inaccessible in H by §2. Apply §4. We obtain, inside H, a stationary subset of δ of cardinals carrying the stated finite sequences. The set is formed by its internal ultrapower definition, and every club in H has just been tested.

Every class club definable in N with set parameters is a set in H, by satisfaction for the set structure N. Therefore these cardinals meet every such class club in N. In particular N satisfies a single axiom asserting a proper class of μ-measurables.

ES holds in N as well. In H, δ is measurable, hence subtle. More explicitly, a class club and a class sequence of nonempty families of subsets of ordinals in N are sets in H. In H choose one member P_α of each family. For a normal measure on δ let P be the set of ξ < δ for which {α > ξ | ξ ∈ P_α} has measure one. By normal diagonal intersection, P_α = P ∩ α on a measure-one set. Take two such indices in the club. The selected subsets and the required equality belong to N. This same proof works for families of subsets of Vα by enumerating N in H in order type δ and restricting to the club at which the enumeration agrees with the rank filtration.

## 6. Simultaneous reflection of types

There is a useful strengthening that retains part of the action of j on an arbitrary predicate. We give a first-order property of an inaccessible θ in a model of ZFC. In this section write Vξ for the ranks of the model in which the property is being stated.

For every B ⊆ Vθ there are stationarily many inaccessible κ < θ such that, writing

    X = (Vκ, ∈, B ∩ Vκ),      Y = (Vθ, ∈, B),

the inclusion X ⊆ Y is elementary and κ has the finite measure property of §4. Moreover, one can choose one sequence of measures as in §4 such that for every x ∈ Vθ and n ≥ 1 there is a κ-complete ultrafilter F on Vκ × Vκ with these properties.

* In the ultrapower of the universe by F, the first projection represents the tuple sₙ of §4, for the chosen length-n prefix. The first marginal is Dₙ.
* In the ultrapower of X by F, the pair of projections has the same complete first-order type over the constant copies of Vκ as (sₙ,x) has in Y over Vκ.

In particular this represents the type of x over Vκ and the ordinal κ simultaneously. In the second clause one can equivalently require, for every formula φ and tuple a from Vκ,

    Y ⊨ φ(sₙ,x,a)    iff    { (u,v) ∈ Vκ × Vκ | X ⊨ φ(u,v,a) } ∈ F.

The displayed formulation avoids any issue about the ordinal height of an ultrapower. It uses only satisfaction for set structures.

**Proof in H at θ = δ.** In §5 add B to the tuple in the range. Its preimage is B ∩ A_κ. The restriction on A_κ is the identity and transports the expanded structure to (A_δ,∈,B), which proves elementary inclusion. For x ∈ A_δ use the single seed (sₙ,x) in j(A_κ × A_κ) and restrict the resulting ambient ultrafilter to H by §3. This gives F in H. The first marginal is as claimed, and the same coordinate calculation as §4, with the first projection in place of the identity, gives the asserted tuple. Apply j to the definition of the satisfaction set displayed above. Satisfaction for these set structures is absolute, and the input tuple a is fixed. This proves the type assertion on every code. The same κ works for every x and n. In fact H can use one sequence of measures for all x and n. Strengthen the tree test in §4 at each nonempty prefix by requiring existence of F for every x ∈ A_δ for that prefix. Each actual finite list passes the test in H by the preceding argument. Again the external branch rules out an ordinal rank function and yields a branch in H. This last application only asserts membership of the branch in H, which suffices to prove the property at δ.

**Getting the property at many θ below δ.** For every η < δ and tuple of parameters of rank bounded by δ plus a fixed finite number there is, by W(δ), an embedding with the desired parameters in range between the ranks at κ+ω+1 and δ+ω+1, with η < κ. For the preceding proof at δ only the tuples (δ,A_δ,C,B) are needed. The assertion about embeddings at this one target height is a set-sized statement, true already in V(δ+ω·2) since the embedding graphs and the satisfaction computations have room there.

Return to the original choice of an embedding into the rank at δ+ω·2+1 in §5. By elementarity its critical point θ satisfies the same local assertion with θ in place of δ. The smaller universe is a full rank, so these embeddings really exist and are elementary on the required set ranks. For a given club below θ ask for critical point above ρ. The proof of the preceding paragraph works with the same H and A_θ, using traces already supplied by T. Hence the property of §6 holds in H at θ. As in §5 the original club in δ was arbitrary, and θ also has the finite measure property there. All these bounded assertions are absolute to N. We get a stationary class of such θ in N, each itself μ-measurable, with stationarily many μ-measurables below it.

Representing the type of each x, even allowing arbitrary finite tuples as one x, leaves a compatibility question. The proof supplies the individual ultrafilters in H. It does not supply in H the function taking all seeds to their ultrafilters, as one would want for a long extender.

## 7. Arithmetic extraction and checks

Use the earlier proof of reflection for ZF + W(ρ) + W(δ) with existentially quantified ρ < δ. The standard ZFC assertions for N follow from the proof in H that a rank at an inaccessible satisfies ZFC, and the new large cardinal statements are expressed by set satisfaction and set ultrapowers. All hypotheses and the extra parameters T and the ranks are set-theoretic. The argument even yields in the ground interpretation a transitive set model with the same natural numbers, so the arithmetic transfer uses ordinary satisfaction and soundness for a set structure. For each requested class scheme the proof applies to every definable club with parameters using satisfaction over N. Equivalently translate the definable club instance first and take the universal closure. The constructions are uniform on finite proof codes as in the preceding drafts.

Particular points for review are completeness for families indexed by sets of small rank in §2, simultaneous use of the same model H for the trace and the next seed in §4, and the two different heights used for the local reflection in §6. The central μ-measurable conclusion needs only §§2–5. The paper argument depends on the earlier UNF interpretation and has not been machine checked.
