> **Provenance.** Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/UNF-stationary.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# A stationary partition or a normal measure on countable cofinality

29 December 2026 · Research argument for review · No proof assistant verification

The [covering argument](UNF-supercompact.md) left a question about making one well-orderable family cover all small subsets of an ordinal. Here it suffices for the ordinals on a positive set to have short cofinal subsets individually definable from parameters of lower rank and one common parameter. There is also a new obstruction to any failure of the supercompact lower bound. I do not rule out this obstruction.

## 1. Result

Work in ZF. Write W(κ) for the weak supercompactness assertion of [the embedding note](UNF-embeddings.md). For all η < κ < β and a ∈ Vβ there is an elementary

    i : V(β₀+1) → V(β+1),    β₀ < κ,    η < crit(i),    i(crit(i)) = κ,

with a in range. Here κ is an uncountable cardinal. Write Pκ(τ) for subsets of τ of order type < κ. Completeness of a filter refers to ordinal-indexed families. A normal measure on λ is a nonprincipal λ-complete ultrafilter for which every regressive ordinal function on a large set is constant on a large set.

Assume W(κ), W(λ), κ < λ. Fix an infinite regular γ < κ and assume dependent choice of length γ, allowing each move to depend on the preceding history. The main case is γ = ω with ordinary DC. Put

    S = {ξ < λ | cf(ξ) = γ}.

Pick any κ < δ < λ such that no set of rank < δ maps cofinally into δ. Such δ exist unboundedly below λ by §2. A third W cardinal in the interval works too.

**Dichotomy.** At least one of the following holds.

1. There is a transitive set model of ZFC with a supercompact cardinal. More specifically, the construction in §3 gives this conclusion if there are δ pairwise disjoint stationary subsets of S.
2. Modulo a nonstationary set, S is the disjoint union of fewer than δ stationary atoms. An atom is a stationary set every subset of which is either nonstationary or has nonstationary complement in the atom. At least one atom carries a normal measure given by restricting the club filter to that atom.

More precisely the splitting test itself is exclusive. If δ disjoint stationary subsets do not exist, the decomposition and the normal measure in (2) follow. We do not assert that the two model-theoretic possibilities exclude one another. The normal measure is an actual set of the choiceless universe measuring all its subsets of λ.

In particular **ruling out even one kind of normal measure suffices**. At any such λ it suffices that every normal measure on λ gives measure zero to S. One could also verify the following single choice instance for each normal measure U containing S. On some U-large subset of S choose a cofinal subset of each ξ of order type strictly less than ξ. Section 6 shows why this would be contradictory. There is no appeal to a general Łoś theorem in ZF.

**The positive criterion.** Under the same assumptions the following are equivalent.

* There is a well-orderable family of subsets of λ, with order types bounded by a fixed σ < λ, covering by inclusion every subset of λ of order type γ.
* There is a simultaneous assignment ξ ↦ cξ on all of S above a bound, with cξ cofinal in ξ of order type less than ξ.
* Such an assignment exists on a positive set for the normal filter in §5.
* For some fixed set p, on a positive set for that filter each ξ individually has such a cofinal subset ordinal-definable from p and some x ∈ Vξ. There need be no given function choosing x or the cofinal subset.
* For some fixed set p, on a positive set for that filter each ξ fails to be a regular cardinal in HOD with p and individual parameters from Vξ allowed.
* S admits λ pairwise disjoint stationary subsets.
* There is a normal fine κ-complete measure on Pκ(λ) concentrating on a well-orderable set.

These imply (1), using λ itself as the height of the Choice model. For γ = ω the first test can equivalently require covering all countable subsets. An arbitrary countable subset need not have order type ω, but the last condition covers all members of Pκ(λ). The implication from the first test uses only a cofinal ω-sequence at each individual ξ.

The distinction between δ and λ matters. It takes only δ disjoint sets for the shorter model. The simultaneous separation argument below works for a list strictly shorter than λ.

## 2. Consequences of a small embedding

W(λ) implies that no set of rank below λ maps cofinally into λ. Put a proposed map in range with critical point above the rank of the domain. The domain is fixed pointwise, and all values of the preimage are below the critical point, hence fixed. The same proof works at the critical point δ of a single such embedding if the source has room for the relevant functions. A target height above λ + ω with the indicated bounds in range suffices. This proves the assertion about choices for δ. In particular these ordinals are regular cardinals.

If I has rank < λ, a family of subsets of λ indexed by I partitions λ into fewer than λ membership patterns. The patterns are subsets of I, ordered by first occurrence. If there were at least λ, the first λ would give a cofinal map from a low-rank set into λ. Consequently any λ-complete filter on λ is closed under intersections of its members indexed by I. Each cell outside the intersection is null since it misses at least one member. The cells form a well-ordered family of length < λ. No choice of a missing member per cell is required.

We use the following elementary substructures repeatedly. For b > λ + ω, any specified parameters in Vb coded together in a higher rank, and any prescribed lower bound below λ, take a W(λ) embedding at a still higher target, putting b and the parameters in range. Its range restricted to the preimage of Vb gives

    X ≺ Vb,     X ∩ λ = α,     α = crit(i) above the lower bound.

Include λ among the parameters. The set X has an enumeration by a set of rank < λ, namely the corresponding source rank. If a family is given by a map from a set of sufficiently low rank, put the map in range and take the critical point above that rank. This puts every value in range. These statements follow by restricting the embedding and by pointwise fixation below α.

**Completeness of the club filter.** Suppose a sequence of length ν < λ consists of sets containing clubs. Take X as above with the sequence in X and α > ν. Each member contains a club belonging to X. Intersect all clubs on λ belonging to X. This is a club. Indeed for each β < λ the least points of these clubs strictly above β have supremum < λ by the low-rank enumeration of X and the no-cofinal-map property. Iterate the operation of taking that supremum ω times and take the limit. The limit is in every club. Closure is immediate. Thus the original intersection contains a club. This proves λ-completeness also for the club filter restricted to S.

## 3. Using just δ stationary sets

Suppose ⟨Tξ | ξ < τ⟩ are pairwise disjoint stationary subsets of S, where τ is δ or λ. We adapt the Solovay argument in [the extender note, §5](UNF-extenders.md#5-a-sufficient-coloring-hypothesis). Compare [Duncan, Goldberg and Karagila, Lemma 3.10](https://arxiv.org/abs/2611.05140) and [Goldberg, notes on the HOD conjecture, §2](https://math.berkeley.edu/~goldberg/Slides/VIMT.pdf).

Take a W(κ) embedding i with critical point α > γ, putting λ, τ and the sequence in range at a high target. Denote the preimages by λ₀, τ₀ and ⟨T⁰ξ | ξ < τ₀⟩. Put

    L = i “ λ₀,     η = sup L < λ,     z = i “ τ₀.

Here λ₀ is regular, γ < α < λ₀ < κ and cf(η) = λ₀. For an ordinal ν of cofinality > γ call D a γ-club if it is unbounded in ν and closed under suprema below ν of strictly increasing γ-sequences. L is a γ-club in η since i is continuous at these sequences. The source contains the required sequences by its full rank. Two γ-clubs in η intersect unboundedly by alternating above all earlier choices for γ steps and taking the supremum. This works for uncountable regular γ as well, choosing the least possible points at each step.

For ν < λ of cofinality > γ define

    Bν = {ξ < τ | Tξ meets every γ-club in ν}.

Then Bη = z. For a γ-club D in η the inverse image of D ∩ L under i on λ₀ is a γ-club in λ₀. It meets each T⁰ξ. Indeed the ordinary closure of a γ-club is club and any limit point of cofinality γ belongs to the γ-club. This proves z ⊆ Bη. In reverse, a point of Tξ ∩ L belongs to the image of one of the source pieces, since membership in the union reflects at points in range. Disjointness then puts ξ in z.

The family of the Bν of order type < κ is well-orderable by least index. Its definition uses only parameters in range and it contains z. The usual derived measure

    U₀ = {A ⊆ Pα(τ₀) | z ∈ i(A)}

is fine, α-complete and normal, and contains the preimage of the family. For normality a regressive value at z belongs to z, hence equals i(ξ) for some ξ < τ₀. Take the original target high enough for the preimage measure itself to belong to the source, for example above λ + ω·2 with the bounds in range. Transfer existence to get a normal fine κ-complete measure on Pκ(τ) concentrating on a well-orderable family.

As in [the covering note, §5](UNF-supercompact.md#5-restoration-of-choice-on-the-required-rank), take HOD with an enumeration of this family and the measure as fixed parameters. The enumeration belongs to HOD with these parameters because its entries are sets of ordinals definable from their indices. The measure restricted to this inner model's subsets of the carrier belongs to it by testing intersections with the large family. The no-cofinal-map property makes τ inaccessible there. Project to each smaller ordinal in that model. Its rank of height τ satisfies ZFC with κ supercompact.

## 4. Simultaneously separating the measures

Assume now that there are no δ disjoint stationary subsets of S. Let F be the club filter restricted to S on λ. It is proper by regularity and λ-complete by §2. We prove directly that it is the intersection of fewer than δ ultrafilters with pairwise disjoint stationary supports. Compare the atomicity argument of [Goldberg, Measurable cardinals and choiceless axioms, Theorem 3.11](https://math.berkeley.edu/~goldberg/Papers/MeasurableCardinalsAndChoicelessAxioms.pdf). Here the extension and separation steps use W(λ) at the particular cardinal in question.

**Extension.** Every proper λ-complete filter G on λ extends to a λ-complete ultrafilter. Take i as in §2 at a high target with i(G₀) = G and i(α) = λ. The family i “ G₀ belongs pointwise to G and has an index set of rank below λ. By §2 it has nonempty intersection. At a point t in the intersection form

    U₀ = {B ⊆ α | t ∈ i(B)}.

This is an α-complete ultrafilter extending G₀ in the source. Existence transfers. In particular for every F-positive A apply this to the filter generated by F and A, which is still λ-complete. It follows that F is exactly the intersection of its λ-complete ultrafilter extensions.

**Ordering.** These extensions form a well-orderable set. For completeness, in one W(λ) embedding with critical point α, to each α-complete ultrafilter D on α assign the least point in the intersection of i “ D. The intersection is in i(D) by §2, and the point determines D by testing against i(B) for all B ⊆ α. The induced order of all such D belongs to the high enough source. Transfer existence to λ.

**Separation.** Take any list of distinct extensions of length ν < λ. Pick X as in §2 containing the list, with α > ν. For any two entries some subset of λ in X belongs to one and not the other, by elementarity. Use all subsets of λ in X simultaneously. By §2 the resulting membership partition has fewer than λ cells. Each extension on the list chooses one cell by completeness. Different entries choose different cells, and each chosen cell meets S in a stationary set.

A list of length δ is therefore impossible. By well-orderability we can now apply the same construction to the entire list of extensions. Write Aᵤ for the chosen cell intersected with S for each U. Since F is the intersection of the extensions, the union covers S modulo a nonstationary set. Every stationary subset of Aᵤ belongs to some extension and hence to U alone. Conversely every member of U is stationary. Thus F restricted to Aᵤ equals U, giving the asserted atoms.

This step used neither DC nor an assumption that separate distinguishing subsets for all the pairs can be chosen at once.

## 5. A normal filter seeing cofinality γ

Here we use dependent choice of length γ. We need normality on some atom, and have not assumed that the ordinary club filter on λ is normal. Compare [Usuba, A note on Löwenheim–Skolem cardinals, Proposition 3.5](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2164-13.pdf). We use elementary substructures at W(λ) and arrange their intersection cofinality.

For b > λ + ω and x ∈ Vb define

    C(b,x) = {ξ ∈ S | some X ≺ Vb has λ,x ∈ X and X ∩ λ = ξ}.

Let N be the filter of sets containing some C(b,x).

**Nonemptiness.** Build an increasing chain of γ elementary substructures of Vb of the kind in §2. Require strictly increasing intersection ordinals below λ, and keep with each Xⱼ a surjection eⱼ from a set of rank < λ onto Xⱼ. At a stage i < γ the ranks of all earlier domains and the earlier intersection ordinals are bounded below λ by regularity. Use W(λ) above these bounds and i, with the sequence of earlier surjections, b, λ and x in range. One uses a larger target than Vb, since the enumeration maps need not belong to Vb. Each earlier map is in range with all inputs fixed, so all its values belong to the new substructure. At each stage the possible pairs of substructures and surjections are bounded in a fixed set, so this is a legitimate dependent-choice construction. For γ = ω it is ordinary DC on finite histories.

The union is elementary in Vb. Its intersection with λ is the supremum of a strictly increasing γ-sequence of ordinals, hence below λ and of cofinality γ. This proves nonemptiness.

**Filter and normality.** A larger height and a parameter coding two given heights and parameters give a common refinement, by restriction of elementary substructures. In taking a larger height B leave ample room for the ranks, the set structures and their satisfaction relations. For b ∈ X ≺ VB with this room, X ∩ Vb ≺ Vb. Thus N is a proper filter. It contains S and every club D on λ. Indeed with D in X, the intersection ordinal is a limit of members of D by elementarity and is in D by closure.

Given a sequence ⟨Dᵢ | i < λ⟩ of members of N, bound the least witnessing heights by Replacement. Use the whole sequence and a strict bound h for these heights as one parameter at a height B sufficiently far above h. For ξ in the resulting C(B,x) and i < ξ, the entry Dᵢ belongs to X. Inside X there are b < h and y with C(b,y) ⊆ Dᵢ. This test is absolute in VB since it involves only elementary substructures of the bounded ranks and cofinalities below λ. By restriction X ∩ Vb witnesses ξ ∈ C(b,y), so ξ ∈ Dᵢ. This proves closure under diagonal intersections without choosing a sequence of witnesses. With the tails of λ in N this gives λ-completeness and the pressing-down property on N-positive sets.

**Getting a normal atom.** Under §4 at least one Aᵤ is N-positive by λ-completeness, since N extends F. The proper filter obtained by restricting N to Aᵤ extends the ultrafilter obtained by restricting F there. The two are equal. Restriction of a normal filter to a positive set is normal, by pressing down on its positive subsets. This gives the promised normal U. We do not need every stationary atom to carry a normal measure.

## 6. Short cofinal sets

Suppose there is an assignment ξ ↦ cξ on an N-positive subset A of S, with cξ cofinal in ξ of order type < ξ. By pressing down pass to an N-positive subset on which the order type is a fixed β < λ. For every i < β the i-th entry gives a regressive function fᵢ on this subset.

If there are no λ disjoint stationary subsets of S, then for each i fewer than λ fibers of fᵢ are N-positive. Their indices are bounded in λ by regularity. The union of the remaining fibers is N-null, since otherwise pressing down there produces another positive fiber. Bound the positive indices for all i < β by a single ordinal below λ, using their suprema. Discard the union of the β exceptional null sets. On a positive, hence unbounded, set all the cofinal subsets are now confined below one bound. This is impossible. Thus there are λ disjoint stationary subsets of S.

Now a well-ordered family as in the first criterion of §1 supplies the indicated assignment on all ξ ∈ S above σ. For each ξ take the first d in the family with d ∩ ξ cofinal in ξ, and put cξ = d ∩ ξ. Such a d exists by covering one cofinal subset of order type γ. This reasoning does not first choose those cofinal subsets simultaneously. A tail of S belongs to N. The preceding paragraph and §3 at τ = λ give the normal fine measure. Conversely its well-orderable support covers every member of Pκ(λ) by fineness and κ-completeness. This proves the equivalences involving simultaneous assignments.

**Individual definability suffices.** Suppose the individual condition holds on an N-positive set A for a fixed p. At each ξ ∈ A the least rank of a possible x is regressive. Press down to a fixed rank ζ on a positive subset. For x ∈ V(ζ+1) consider the set of ξ there admitting such a cofinal set ordinal-definable from p and this particular x. Some one of these sets is positive. Otherwise their union is null by §2 applied to the λ-complete filter N and the index set V(ζ+1). With x and p fixed, the canonical order of ordinal definitions now gives a simultaneous choice on this positive set. One can use the least code for a unique definition over some rank containing the parameters, allowing ordinal parameters and ordering the codes by a fixed set-like well-order. This uses only set satisfaction.

Conversely any simultaneous assignment itself works as p. For a subset of an ordinal, membership in HOD allowing p and individual parameters from Vξ is just definability with such parameters and ordinals, since all the elements are ordinals. A finite list of parameters in Vξ can be coded as one there since ξ is a limit. For the usual HOD construction one may include Vξ itself as a named parameter, since it is definable from ξ. A short cofinal subset witnesses failure of regular cardinality there, and a cofinal map of shorter length there gives such a subset by retaining its strict record highs, including its first value. Its order type and cofinality as a subset of ξ are absolute. This proves the remaining equivalences.

In particular, if the positive conclusion fails, then for **every** fixed p there is a C(b,y) as in §5 all of whose members ξ have cofinality γ in V but are regular cardinals in HOD allowing p and all individual parameters from Vξ. One can take this conclusion for each p separately. A single C working for all p would be impossible.

Independently, no normal measure U on λ containing S can admit such an assignment on a U-large set. Press down the order type and then each entry of the fixed-length enumeration. Intersect the fewer than λ resulting large sets. The enumerations would be constant on an unbounded set of different suprema. In particular U would fail the choice instance for

    R(ξ,c)  iff  c ⊆ ξ is cofinal of order type γ.

For γ = ω this is an explicit obstacle to using Łoś for existential witnesses. All the sections on S are nonempty. No function chooses from them even on a U-large subset.

## 7. Consequence for the UNF problem

Use [the UNF interpretation](UNF-embeddings.md) with three W cardinals ρ < κ < λ. The collapse at ρ with first coordinate ω in [the higher-embedding note, §6](UNF-higher.md#6-a-separate-argument-with-choice) gives DC and preserves W(κ) and W(λ). There is no need to preserve W(ρ). The bound δ in §1 is chosen in this extension. The same argument works at additional lengths γ when the corresponding dependent choice is available.

If a Π⁰₂ theorem of ZFC with a supercompact cardinal fails in the interpreted arithmetic, that failure survives the collapse. A transitive set model of the theory would have the same natural numbers, so §3 cannot apply. Consequently in this extension S at γ = ω must have the atomic decomposition of §4, including a normal atom as in §5. For each fixed p the regularity conclusion of §6 holds on a member of N, hence also on a large set for the same normal measure from §5. The same applies to each higher W cardinal with a W cardinal strictly below it in that extension. These are conditional consequences of a putative arithmetic counterexample, subject to the earlier proof interpretations.

This reduces the task to a precise difference between two possible behaviors. To rule out the counterexample it would suffice, for one such pair, to produce the cofinal sets of §6 on a positive set, or to exclude a normal stationary atom at countable cofinality. The usual ZFC proof that normal measures concentrate on regular cardinals chooses the very sequences at issue here. The DC used in §5 constructs a chain for one parameter at a time and supplies no such simultaneous assignment. I do not yet have this last step.
