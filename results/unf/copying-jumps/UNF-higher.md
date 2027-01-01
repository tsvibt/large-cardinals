> **Provenance.** Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/UNF-higher.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader (Claude, claude-opus-5-6), for the first theory in section 1, with the graph form of Weak Vopěnka for definable classes (sections 1 to 5 and 8). The argument rests on UNF-embeddings.md, which is checked by a second reader. It also uses UNF-sets.md and UNF-reflection.md, sections 1 to 7, which are drafts read by the same readers as parts of it. The other statements in this file are draft, among them the second theory in section 1 and the generic scheme of section 7. Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-unf-weak-vopenka-and-rw-summary.md](../../../reviews/2026-12-31-claude-unf-weak-vopenka-and-rw-summary.md).

# Unbounded critical images, Weak Vopěnka and simultaneous measures

29 December 2026 · Paper proof for review, no proof assistant verification

This continues [Local actions and rank embeddings](UNF-embeddings.md). It uses the signed calculus, single-cut proofs and local action D from the previous notes unchanged. The conclusions depend on those drafts.

## 1. Statements

I propose uniform Π⁰₂ reflection over PA + [UNF](Normal-forms.md) for each of the following two theories. In each case take the **union** of the indicated schemes. ES means “Ord is essentially subtle”, with arbitrary set parameters, as in [the sets note](UNF-sets.md).

* ZF + ES + the previous finite lists of weakly supercompact cardinals + the rank embedding scheme below. This includes the graph formulation of Weak Vopěnka for definable classes.
* ZFC + ES + “there are at least ℵₖ measurable cardinals” for each fixed k ≥ 0. One can require k further measurables above the supremum of the selected sequence. The same interpretation gives the generic embedding scheme of §7.

Write W(δ) for the following version of weak supercompactness. The ordinal δ is an uncountable cardinal. For all η < δ < γ and a ∈ Vγ there exist γ̄ < δ, ā ∈ Vγ̄ and an elementary embedding

    i from V(γ̄+1) to V(γ+1),    η < crit(i),    i(crit(i)) = δ,    i(ā) = a.

The freedom to specify η was proved in §7 of the preceding note. In this note W always includes it.

**Rank embedding scheme.** For every definable closed unbounded class D of ordinals with set parameters z, and each fixed r ≥ 1 and k ≥ 0, there are κ < λ with z ∈ Vκ such that for arbitrarily high κ′ there are λ′ and a set function j satisfying

    κ < λ < κ′ < λ′,       j from Vλ to Vλ′ elementary,
    crit(j) = κ,           j(κ) = κ′,        κ,κ′ ∈ D.

Both Vκ and Vκ′ are Σᵣ-elementary in the universe. For every Σᵣ formula φ and tuple a from Vλ,

    V ⊨ φ(a)   iff   V ⊨ φ(j(a)).

Here j(a) denotes entrywise application. Use partial truth for the fixed r. In addition Vλ satisfies W(κ) and has at least k further W cardinals above κ. Vλ′ satisfies the corresponding statements at κ′. One may require both ranks to satisfy any specified finite fragment of ZF + ES. We always include enough for the elementary rank and finite tuple constructions below. In particular the length reaches well beyond κ+1. Restricting j gives an elementary embedding from V(κ+1) to V(κ′+1).

The source λ stays fixed when the requested lower bound on κ′ increases. I do not get arbitrary source lengths at the same κ. Nor does W(κ) inside Vλ immediately give W(κ) in the whole universe.

## 2. Keeping both ranks inside a single universe

Use the notation of §§1–7 of [the embeddings note](UNF-embeddings.md). Retain successively

    B,   earlier past columns,   S,   k intermediate past columns,   R,   P,   ordinary columns.

Put m = c_S, n = c_R, b = c_P. At an ordinary column T put M = e(S,T)m. Thus m < n < b < M. The earlier columns before S give any required finite list of W cardinals in N_m, by the previous proof. The intermediate ones give the additional W cardinals in N_n above the height of N_m.

For the common comparison at S use the two transports KI and KJ of §5 of the embeddings note. Use a long enough carried block for all the ordinary deductions below. In the common query, suppress the transports on unchanged parameters and write

    m < n < b < m′ = Jm < n′ = Jn < b′ = Jb < M*,
    M* = KI(M) = KJ(M).

The equality at the far right comes from D₀(M) = Jm and (J ∗ F)(Jm) = JM in the comparison. The strict gap b < Jm holds because b is below the domain endpoint of J. On all supports strictly below m the two transports agree. Statements about named cuts travel as explicit formulas, including the single-cut statements with arbitrary outside parameters.

The common ambient universe for this argument is N_{M*}. The two transported Tarski–Vaught conclusions give, instance by instance,

    N_m ≺ N_{M*}    and    N_{m′} ≺ N_{M*}.

For d = m,n,b,m′,n′,b′ the classes represented below d form an actual rank V_{θ(d)} in N_{M*}. Here are details about having room for this identification.

1. The upper structure has internal comprehensions on bounded inputs by elementary inclusion from the lower cut. In particular it has a row collecting all its well-founded representatives below d.
2. On old representatives, well-foundedness and bisimulation agree with the lower interpretation. Restrict an upper bad row or bisimulation to an old transitive cover, using small rows at d with outside parameters. Conversely the old codes still work above. The same argument, selecting children of an old representative, gives power correctness. These are the comparisons of §6 of the embeddings note, which need no elementarity at n or b.
3. Consequently the collected classes give a transitive power-correct set. The old rank recursions are absolute, and the old hierarchy stages at old ordinals agree by the power calculation. This identifies the set with V_{θ(d)}. For d < e the set of classes below d itself has a representative below e by small rows at e. Hence θ(d) < θ(e).

Use the notation

    κ = θ(m),   λ = θ(n),   κ′ = θ(m′),   λ′ = θ(n′).

In particular κ < λ < κ′ < λ′. When identifying a height from a lower interpretation with the corresponding ordinal in the ambient one, use the same set of ordinal classes, which agrees by the preceding comparison.

## 3. Totality, satisfaction and reflection

Use the mobile records of §§4–5 of the embeddings note, with guard n. Their consequence, for any fixed finite list of formulas, is

    A(p_low,u) ↔ A(p_high,v)    whenever u is low at n and D(J,u,v).

The cuts in the parameter tuple transform separately under KI and KJ. In particular M* is literally the same parameter on both sides. Include well-foundedness, equivalence and interpreted membership for N_n and its high counterpart. Exactly as in the earlier proof, the rule

    [u] ↦ [v]    when D(J,u,v)

gives a well-defined injection from Vλ into Vλ′. It fixes Vκ pointwise and carries κ to κ′. The defining formula for κ uses m,n and its high counterpart uses m′,n′.

**Coding the whole graph.** Both Vλ and Vλ′, and their product, are sets already in N_{b′}. Take a representative of the product there and select those children representing pairs witnessed by the displayed rule on representatives below n and n′. Use small rows at b′ with J as an outside parameter. The resulting set belongs to N_{b′} and hence to N_{M*}. This is the purpose of retaining P. No assumption that J belongs to the upper set universe is needed.

**All internal formula codes.** In the transfer list use the formula for satisfaction of the set structure Vλ computed in N_b, with Vλ defined there from n,b. On the high side it is satisfaction for Vλ′ in N_{b′}. The satisfaction structure need not be a member of itself. The input code and assignment can be taken below n. Indeed Vλ is closed under finite tuples by its set axioms and transitivity, including all internal finite lengths. Likewise on the high side. Add the formulas for length and for evaluation at an index. Every natural number is fixed, hence the transported assignment is the entrywise image under the graph. Satisfaction is absolute to the common ambient universe by recursion with the same codes and assignments. Thus that universe verifies full elementarity of j.

**Ambient truth.** Include also the fixed partial truth predicate for Σᵣ in N_{M*} on a code and a tuple. This time both interpretations of the predicate are identical. Transfer gives the ambient equivalence in §1 for all such codes and assignments. The two elementary inclusions from §2, used for the partial truth formula, give Σᵣ correctness at κ and κ′. One can include any further fixed finite list of ambient formulas in the same manner.

The instances W(κ) and the other k witnesses inside Vλ follow by the KI transport of the preceding rank-embedding proof at n, with S and the k intermediate columns. The corresponding assertions in Vλ′ follow either by KJ or by elementarity. Those proofs are installed before using this comparison. They do not depend on the assertion about a whole graph.

**Returning to the original interpretation.** First seek just one pair of ranks and one j. Suppose at m there were a counterexample with club definition D and parameters represented below m. Retain the club assertion and the denial of the configuration on the high side. The parameters have the very same classes on both sides. By elementary inclusion the class is club in N_{M*} and its traces on Vκ and Vκ′ agree with their definitions there. Both traces are unbounded in their respective heights. Thus κ and κ′ belong to D in N_{M*}. This uses the instances for the club definition as well as for its unboundedness.

We have produced the entire configuration in N_{M*}. The statement asserting existence has just the old parameters. Reflect it to N_{m′} by its elementary inclusion. This contradicts the high denial. The configuration witnessing the reflected existential need not be the original graph.

## 4. One fixed domain and unbounded images

Work now in ordinary ZF with the single-witness schemes just proved. Fix the requested r,k,D and any desired finite fragment. Let R(κ,λ,β,z) assert that β is an attainable image of κ as in §1, using precisely those requirements and the club parameter z.

Apply the single-witness result with a **higher** correctness level s. Take s large enough to cover both the existence and the defining property of a least strict ordinal bound for

    { β | R(κ,λ,β,z) }.

Let the witness have critical image κ′. It satisfies the weaker R. If this class is bounded, its least strict bound is uniquely definable from κ,λ,z, all in Vκ′. By Σₛ correctness such a bound exists inside Vκ′ and is a true bound in the universe. Here one takes s large enough for the formula and its negation, increasing it by one if needed. This contradicts R(κ,λ,κ′,z). The defining formula for R mentions r, with no reference to s, so there is no self-reference. This proves §1.

For a fixed definable class A with parameters below κ one can require

    j(A ∩ Vξ) = A ∩ V_{j(ξ)}    for ξ < λ.

Use sufficient ambient correctness for the formula asserting equality to the trace. The traces belong to the respective ranks because those ranks are limit stages closed under the relevant set operations. The equality concerns the entire trace, including elements outside the pointwise range.

## 5. Product reflection and Weak Vopěnka in ZF

Let C be any definable class of graphs with parameter z. Let P_α be the ordinary set product of the graphs in C ∩ Vα. Take r large enough to cover the definition of this product and select κ,λ as above with z ∈ Vκ. The product P_κ is in Vλ. Its functions and relations have rank bounded by κ plus a fixed finite amount using ordinary tuple coding. Ambient truth transfer gives

    j(P_κ) = P_{κ′}.

Consequently P_κ elementarily embeds into P_{κ′} for arbitrarily large κ′, via j restricted to the domain of the product. This uses set satisfaction in the two rank segments. The embedding preserves every old coordinate literally, since j fixes the graph and each possible entry there. In particular P_κ maps homomorphically to every graph in C by choosing κ′ large enough and projecting. This last argument is valid even if the product has no vertices. The same proof works for fixed finitary relational signatures of sufficiently low rank.

For the graph formulation of Weak Vopěnka take a definable sequence G_α with a unique homomorphism G_β → G_α for α ≤ β and no homomorphism in the other direction for α < β. Use the indexed product over α < κ. Each G_α for α < κ belongs to Vκ by correctness for the defining formula and uniqueness. The same holds at κ′. As above the product below κ maps into the product below κ′. Compose

    G_κ → ∏_{α<κ} G_α → ∏_{α<κ′} G_α → G_{κ+1}.

The first arrow exists by Replacement using uniqueness of the backward maps. The last is projection, taking κ′ > κ+1. This is a contradiction. There is no arbitrary simultaneous choice of homomorphisms in this argument.

See [Wilson, Definition 1.1 and the opening convention](https://arxiv.org/pdf/1907.00284#page=1). Wilson's equivalence with “Ord is Woodin” is proved with Choice. I am using the graph formulation in ZF and have not used that equivalence to infer strong cardinals in ZFC.

## 6. A separate argument with Choice

The previous finite lists admitted one measure per named cardinal, using only finitely many choices. To get a well-ordered sequence in a single assertion, first raise dependent choice. The argument needs only W, so it is independent of §§2–5. The collapse is Woodin's. Compare [Spoerl, Definition 36 and Lemma 40](https://diposit.ub.edu/server/api/core/bitstreams/7cf6497e-0aef-4e41-bc1c-a84ef0aa63f0/content#page=20). I include the details that allow the weaker hypothesis and avoid assuming a whole newly chosen sequence lies in an intermediate extension.

### Small forcing and W

W(δ) implies that no set of rank below δ maps cofinally into δ. If f were such a function, take its preimage in a sufficiently high small embedding witnessing W, with critical point α above the rank of its domain. The domain is fixed pointwise and the preimage function takes values below α. Hence f takes only values below α. In particular δ is regular. Here and below embeddings of the indicated ranks fix everything below their critical point by rank induction.

W(Δ) is preserved by any set forcing Q ∈ VΔ. For a requested ordinal γ > Δ and a parameter a in the extension, choose a ground name for a. Apply W(Δ) at a much higher target, putting γ, the name, and the relevant name hierarchy in the range, with the critical point above the required bound and the rank of Q. The embedding fixes Q pointwise, so the same generic filter works on both sides.

For precision one can use name sets

    D₀ = ∅,    D_{ξ+1} = power set of (Dξ × Q),    D_ν = union of earlier Dξ at limits.

Their valuations give the extension ranks. For the successor step code a subset by all pairs of lower names and conditions forcing membership in a given name. This needs no choice of a name for each element. Include enough of the hierarchy and the bounded forcing tables for satisfaction of the set structure on the rank γ+1, taking the large target above all these sets with room for the recursions. Their preimages are correct by transitivity, actual power sets, and absoluteness of these set recursions. The tables can be built by recursion for atomic forcing on names, then by Boolean operations and quantification over the indicated set of names, for all formula codes. Thus valuation followed by mapping a name to its image gives a well-defined elementary map from the extension rank at γ̄+1 to the one at γ+1. Check names give its ordinal action. It has the original critical point, the requested parameter in range and γ̄ < Δ. The same fixed-domain argument rules out a new surjection from a smaller ordinal onto Δ. This proves preservation, including the freely specified lower bound.

### One collapse

Suppose μ is infinite regular, dependent choice holds for all lengths < μ, and W(δ) with δ > μ. Use the reverse-inclusion order on partial functions p on μ × δ with domain of size < μ and p(i,ξ) ∈ V_{ξ+1}. Write Q_δ for this forcing, keeping μ fixed. Every condition has rank < δ by regularity. For each ξ < δ the generic column enumerates the ground V_{ξ+1} by density. The forcing is closed under descending sequences of length < μ by union, using regularity. The domains here are subsets of the well-orderable μ × δ. It adds no sequences of ground elements of length < μ. Indeed use dependent choice of that length to extend conditions successively deciding entries, taking unions at limits and at the end. In particular cardinals through μ and its regularity survive.

For α between μ and δ the projection to coordinates below α gives a product factor Q_α. The other factor is still < μ closed in the intermediate extension, since Q_α adds no such short sequences of ground conditions. Dependent choice below μ persists in that intermediate extension. One direct proof for a length ν < μ builds a descending sequence of conditions together with a sequence of names satisfying each successive choice requirement. At each step strengthen to decide a witness name in a bounded set of names, using the forcing theorem and the given name for the underlying set. Take unions at limits. This is the same ground dependent-choice construction as for deciding entries. Thus the tail adds no sequences of length < μ of intermediate elements either.

**δ stays regular.** If p forces that f maps η < δ cofinally into δ, choose a small embedding i as in W(δ) with its critical point α above μ,η and the rank of p, and with the name, η and the forcing data in range. Then i(α) = δ. The preimage forcing is precisely Q_α, and i fixes its conditions. The critical point is regular by the same cofinal-function argument applied to i, with its source high enough to contain all candidate short functions. Consequently Q_α consists of conditions of rank < α. With G generic containing p, write G₀ for its projection. The lifted map from the smaller named structure to the larger one sends the preimage function to f. For each ξ < η its value in the smaller structure is below α and fixed. Thus f has range below α, a contradiction.

For the lifting here and below it suffices to take a name hierarchy through a limit level large enough to contain the objects in question, closed under forming sequences of length ≤ μ from names of bounded rank and with the relevant forcing tables available in a still higher target. It suffices to use a fixed bound above the named objects with ω extra levels for pairing and functions and treat μ as an additional parameter. The smaller and larger generics satisfy i[G₀] ⊆ G. The truth lemma on each side and transport of the bounded forcing tables give the lift on those structures. If a formula is false, apply the same argument to its negation. This proves elementarity there without using a maximum principle for arbitrary existential forcing. For claims about a particular choice rule one may bound all quantifiers by its set, the set of short histories, and their finite set constructions.

It follows that δ = μ⁺ in the extension.

**Dependent choice of length μ.** Take a name for a nonempty X and a rule F assigning a nonempty subset of X to each history of length < μ. Choose a condition in G forcing the hypotheses. Take the same kind of i with the names and relevant bounded structures in range and the condition fixed. In the intermediate extension the smaller rule and set X₀ satisfy the corresponding hypotheses. In the full extension X₀ can be well-ordered. Indeed it is covered by valuations of a ground set of names of rank < δ, enumerated by a generic column. Choose the least legal move recursively for μ steps in the full extension. Every proper history lies in the intermediate extension by the tail calculation, and belongs to the smaller named structure by the rank bounds. Its image under the lift is exactly the sequence of the images of its entries, since the length is below μ < α. Lifting the successive individual choices therefore gives a legal play of length μ in X. The full smaller play need never be an element of the intermediate extension.

This gives dependent choice of all lengths < μ⁺. To see the ordinal-length detail, a least failure of dependent choice must have regular initial length. At a successor just append a choice. At a limit of smaller cofinality take a cofinal sequence of shorter lengths and use dependent choice along its index set to build compatible histories of those lengths, taking unions at limits and extending by the shorter instances. The least failure therefore cannot occur strictly between μ and μ⁺. We have proved the one-step increase to dependent choice below δ.

### Carrying the class scheme

Use the following strengthening of ES in the ground interpretation. At α the family may consist of subsets of Vα, and the agreement required is restriction to Vα. In §7 of [the sets note](UNF-sets.md), replace the assertion about ordinal representatives below d by the assertion that **all** well-founded classes represented there form exactly Vξ. This holds at m by the rank calculation. Include in the reflected condition that the ordinals represented there are exactly ξ, so the same proof gives ξ below the original height. Apply trace agreement to membership of arbitrary well-founded classes, rather than only ordinal classes. Every element of the smaller Vξ has a representative in the smaller guard. This proves the strengthening, denoted here by ES(V).

ES(V) survives any set forcing Q. Fix p forcing a class club C and the family hypotheses, using names for the parameters. There is a ground class club of sufficiently large limit α forced by p to lie in C. Indeed, for each ordinal ξ bound, over all q ≤ p, the least possible ordinal above ξ forced into C by some extension of q. These bounds exist by density and Replacement. At limit closure points of the bound function, p forces C unbounded below the point and hence containing it. Also close under η ↦ rank(D_η) + ω and take α above rank(Q) + ω.

For each such α form a nonempty ground family of codes for pairs (q,b), with q ≤ p forcing b to be a member of the named family at α. A code is a subset of Vα containing a uniquely tagged q and, with a different tag, all triples

    (η,s,τ) with η < α, s ≤ q, τ ∈ D_η and s forcing τ ∈ b.

These codes form a set by Separation, existentially quantifying the witnessing name. Existence uses density, allowing q to depend on the code. Off the club use any nonempty family. By ES(V) two codes agree by restriction. The q tags agree, and precisely the triples with η below the smaller ordinal survive the restriction, by closure and the presence of η in each triple. Thus the common q forces equality of the smaller set with the larger one restricted to the smaller extension rank. Use the truth lemma below q and the name sets D_η for each element. This proves preservation by contradicting any condition forcing failure.

### Choosing the measures

Fix k. Use k+1 increasing W cardinals for the successive collapses, starting at μ = ω and thereafter using the regular cardinal just reached. A remaining larger W cardinal Δ and k more above it suffice. Each forcing is of rank below every remaining W cardinal, so the preservation proof applies at each step. These are finitely many successive forcing interpretations. The last extension has dependent choice of length ℵₖ.

The proof of §8 of the embeddings note gives unboundedly many measurables below Δ in this extension. By regularity of Δ and dependent choice, select an increasing sequence of ℵₖ such cardinals together with an actual measure at each one. Take k more measures at the remaining higher cardinals. Let S code the entire list. In H, the class of hereditarily ordinal-definable sets allowing S as one fixed additional parameter, ZFC holds. The sequence of pairs (δᵢ,Uᵢ ∩ H) belongs to H by definability from S and heredity. Its measures are complete for every relevant sequence in H, and the measured ordinals remain cardinals. The extension's ℵₖ is at least the ℵₖ computed in H. This gives the desired sequence in H, with the additional measures above its supremum.

Ordinary ES transfers to H by relativizing the formulas and using S as parameter. One can also transfer ES(V) since the intersection of the ambient Vα with H is exactly the rank of H at α. In particular one can use ES(V) in both conclusions of §1.

## 7. What does pass to the Choice interpretation about embeddings?

There is also a generic conclusion in the **same** ZFC interpretation as §6. Fix r and a definable club C with arbitrary parameters. There is κ ∈ C with arbitrarily large β ∈ C such that both are Σᵣ-correct and, after collapsing the source to countable, there is an elementary embedding between the ground ranks

    V(κ+ω) → V(β+ω),    with critical point κ and image β.

It preserves ambient ground Σᵣ truth on tuples in its domain. This last requirement uses the ground partial truth relation restricted to each rank as a set predicate. The collapse in this assertion is internal to the Choice interpretation.

Here are the details ensuring parameters, forcing and correctness are compatible. Keep only the following part of §1. Use maps on the two big ranks preserving and reflecting an arbitrary finite list of ambient formulas on tuples, fixing Vκ pointwise, and mapping κ to β. Keep the two smaller correctness assertions, a prescribed finite fragment of ZF on each big rank, the fixed source, club and unbounded image requirements. Drop W on the big ranks. In particular we will need no internal full elementarity on the big ranks after lifting. This weaker scheme survives one set forcing Q.

* Fix names for the club parameters and a condition p forcing the club hypotheses. Use the ground club of points forced by p into the named club, from §6. Take κ above the ranks of the names, Q and p. Include these bounds in the club requirement.
* Choose the ground correctness level large enough to handle the fixed forcing formulas for the required partial truth predicate, name valuation comparisons, and the stated finite fragment. This requires only a finite list of formulas. For example to compare Σᵣ truth at Vκ with the universe, compare forcing of the single partial truth formula over the two ground universes using names in Vκ. Every member of the extension rank there has such a name. The same applies at Vβ. The internal forcing theorem for the selected formulas and equality of the internal extension with the actual extension rank are enough.
* More explicitly, for each of the four ground ranks involved take enough of ZF to form the D_ξ sets of §6 at all its internal ordinals and to carry out the chosen forcing proofs. Correctness at the smaller ranks supplies this fragment by increasing the ground level. At the two big ranks one requests the finite fragment in advance. The D_ξ sets are actual by transitivity and power correctness. Conversely the valuation of any name in such a rank lies in the same extension rank, by induction on name rank. The lifted big ranks satisfy the desired new finite fragment by the same finite forcing proofs.
* Lift each map on the big ranks by sending the valuation of a name to the valuation of its image. Under lifting, equality, membership and the required ambient truth are preserved and reflected by forcing in the whole universe, using the same conditions on both sides. For any requested finite list of formulas in the extension include their forcing translations in the ground list. Parameters in the big extension ranks have big ground names as above. Fixation below κ follows by choosing names in Vκ. The ordinal action on κ follows from its check name, or from the defining formula for the check name, included in the ground list. The ordinal images are unchanged and still unbounded. This proves preservation of precisely these weaker properties across any fixed finite number of steps by working backwards through the lists.

Now take the final extension and its H = HOD with parameter S. A club defined in H is a club on the same ordinals, definable with S. Require κ above S and the parameters. Correctness at κ and β transfers to H by relativizing the requisite finite truth formulas to H. To spell this out, for a code and assignment in the smaller rank compare the truth predicate of H with satisfaction in H ∩ Vκ. Correctness first makes the fixed definition of H with parameter S agree on the old objects. It then applies to the relativization of the single partial truth predicate, with the finite ZF fragment justifying its recursion. Likewise at β.

Take the finite fragments on the big ranks large enough for the existence of κ+ω and β+ω there. The lifted map carries H ∩ V(κ+ω) into H ∩ V(β+ω). Include the defining formulas with S, the rank bounds, and the single satisfaction formula for these two set structures on codes and assignments. They use κ and β respectively as arguments, both inside their big ranks. Include also ambient partial truth relativized to H. Include the finite tuple and evaluation formulas so the images of assignments are entrywise images. This yields an actual embedding of the required smaller H structures in the surrounding extension, preserving the required additional truth.

Finally apply the [countable embedding tree argument](https://victoriagitman.github.io/research/2014/05/07/an-absoluteness-lemma-for-countable-embeddings.html). Collapse the smaller H rank to countable by finite sequences from its domain in both universes. The collapse is the same set forcing. In the inner generic extension form the tree of finite partial elementary maps on successively enumerated inputs, requiring the prescribed fixed points, κ ↦ β, and agreement of the extra predicate on all finite tuples in the partial domain. The outer embedding gives a branch externally. A well-founded rank function from the inner extension would still preclude that branch. Thus the inner extension, with Choice, has a branch. This proves the claimed generic conclusion.

This argument gives no reason for the embedding itself to belong to H. In particular the proof of Weak Vopěnka in §5 uses actual homomorphisms.

## 8. Uniformity and scope

For the claimed arithmetic reflection apply §8 of the sets note and §8 of the embeddings note to the translations above. A finite proof fixes all the club formulas, required partial truth levels and largest k before the arrays are built. The extra past column P supplies graph coding. The comparisons use only fixed formulas with arbitrarily quantified assignment and formula codes. Increase correctness for the bound argument after writing down the desired weaker formula. All waits, transported ranks and classical proof lengths are then determined by the same syntax recursions as in the previous notes.

For the Choice conclusion take enough earlier columns for the 2k+2 W cardinals in §6. For finitely many generic instances use §7 in the same interpretation. Repeated set forcing here means proof translations by the definable forcing relation, one finite step at a time. For each required finite fragment take the finite list of axioms actually used in its forcing proof. The forcing theorem, relativization and interpretation of the bounded satisfaction recursions are the usual uniform proofs by recursion on syntax. One works backwards for the finite number of collapses, then applies the ground proof transformation. All the interpretations preserve the standard arithmetic translation internally, including its primitive recursive operations. No assertion about the existence of a generic over an actual finite trial is used.

These are paper arguments for primitive recursive proof transformations intended to be verifiable by induction in PA. They remain subject to audit, especially the earlier mobile-record argument, the ambient comparison of the two satisfaction formulas, and the use of finite fragments under forcing. There is no proof here of a Vopěnka cardinal lower bound, ZFC Weak Vopěnka, or ZFC supercompactness.
