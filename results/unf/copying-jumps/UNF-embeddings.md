> **Provenance.** Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/UNF-embeddings.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader (Claude, claude-opus-5-6), for the two bounds displayed below, T₁ and T₂. The argument uses UNF-sets.md and UNF-reflection.md, sections 1 to 7. Both are drafts, read by the same readers as parts of it. The further remark in section 8, on measurable cardinals below each weakly supercompact one, is draft. Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-unf-lower-small-embeddings-summary.md](../../../reviews/2026-12-31-claude-unf-lower-small-embeddings-summary.md).

# Local actions and rank embeddings from UNF

29 December 2026 · Research draft, paper argument only

Here are two proposed improvements to [the first set-theoretic bound](UNF-sets.md). Write ES for “Ord is essentially subtle”. In each theory take all the axioms indexed by positive integers k.

    T₁ = ZF  + ES + { there are at least k weakly supercompact cardinals | k ≥ 1 }
    T₂ = ZFC + ES + { there are at least k measurable cardinals | k ≥ 1 }

    PA + UNF ⊢ RFN_Π⁰₂(T₁)  and  RFN_Π⁰₂(T₂).

The finite lists are deliberate. I have no step replacing this scheme by a single axiom quantifying over all k inside set theory.

A cardinal κ is weakly supercompact if for every γ > κ and a ∈ Vγ there are γ̄ < κ, ā ∈ Vγ̄ and an elementary embedding

    j from V(γ̄+1) to V(γ+1)
    with crit(j) = κ̄,   j(κ̄) = κ,   j(ā) = a.

I use V(ξ) and Vξ interchangeably. This is [Bagaria, Koellner and Woodin, Large Cardinals Beyond Choice, Definition 1.4](https://par.nsf.gov/servlets/purl/10149501#page=7). It characterizes supercompactness under Choice. Definition 1.5 in that reference adds a correctness clause in the absence of Choice. The argument below gives no such clause. It does allow any prescribed η < κ as a strict lower bound on κ̄.

The central point is to act on every new label at the common query, even though the jump no longer has that query in its domain. Future destinations of a label can be specified without specifying any of its current membership bits. This gives enough control to construct an elementary embedding as a set.

## 1. Conventions and geometry

Use the signed refutations of [the arithmetic note](UNF-reflection.md), §§1–7, and the structures, notation and two-record argument of [the sets note](UNF-sets.md). Inside interpretations we give ordinary first-order derivations. For a theorem P needed for transport, compress its refuted negative sign to install the positive test of ¬¬P. The classical theorem P is then available in the subsequent logical derivation. This does not give a literal positive test of P itself. For existential counterexamples start with the positive failure on its free parameters and close that list. Record exactness is installed by the explicit compression in the sets note.

Retain several past columns between B and the ordinary columns. For any two of them S < R put

    m = c_S,    n = c_R.

Thus Bₕ < m < S₀ ≤ Sₕ < n < R₀. There can be other retained past columns. Apply the results on a single cut in the sets note to each in turn by dropping the other past columns. Each universal quantifier over arbitrary outside parameters ranges over the full sorts at the current query.

Use the full product axioms of [UNF](Normal-forms.md), including fixation of a jump below the critical point of its copier. Enlarge the action through a point a to include both the action on points ≤ a and the action g ↦ L·g on all jump labels with B(g) < a. These actions compose because B(L·g) = L(B(g)).

The hereditary coherence in the sets note holds for these enlarged actions. In the comparison of an edit h ∗ f with f on an arrow g ending below the source start, h fixes both g and f ∗ g since their endpoints are below the edit critical point. Distributivity gives

    (h ∗ f) ∗ g = (h ∗ f) ∗ (h ∗ g) = h ∗ (f ∗ g) = f ∗ g.

For the initial witness J ∗ G to the next column, J fixes g and the same identity gives (J ∗ G) ∗ g = J ∗ (G ∗ g). The inequalities hold again after common exterior transport, on all arrows ending below the enlarged source start. This proves strengthened coherence by the same induction, including after thinning to any prefix. More generally the copying square for a word W under L holds on arrows ending strictly below the source point through which W acts whenever the copied letters have the required room. Iterate distributivity.

## 2. More destinations for a label

Use the point and object sorts of the sets note. Allow a third bit table on each label, for ternary relations on lower objects, with the same requirements as the binary one. The new relation is false for numerical owners. Add an auxiliary sort of jumps g fixing B with B(g) < t at time t, acted on by L·g. Include a fixed dummy. The data c(g), A(g), B(g) and evaluation can be given by graphs. Use B(g) < d for the bound in H_d on real jumps. The dummy is in every segment.

For a label of top a at time t keep the bit tables of the sets note. Replace its strict future slots by slots

    x[v,ρ]    at time v > t,   of top ρ(a) < v,

for every word ρ fixing B and acting through a, with identity allowed. Index ρ just by its enlarged action through a. There is no condition ρ(t) = v or even that ρ act through t. Require

    (x[v,ρ])[w,σ] = x[w,σρ]     whenever w > v > t.

Only genuine exterior actions through the query are required to preserve a true bit. For L with Lt > t the actual image is x[Lt,L]. For Lt = t use the identity. In that case L fixes the entire prefix and all arrows ending below t.

Enumerate in descending time and at each time in increasing top exactly as before. All slot targets are already present. Composition can be tested on their stored slots. Lower inputs for the bit tests and their genuine images are available. There is always a coherent all-zero family. There are only finitely many partial actions on the points and jump labels.

The old records remain valid. For an extra slot (v,ρ) move a stored source prefix C through its last coordinate a by ρ, and its parameters at C₀ by the genuine action of ρ at C₀. Use those data at destination time v. This works because ρ acts through a and ρa < v. All data depend only on the enlarged restriction through a, and composition follows on those data. If a parameter is an auxiliary jump, this uses exactly the enlargement in §1.

## 3. A local image at a fixed time

Suppose W fixes B, acts through a and W(a) < t. For a label x of top a at t define

    D(W,x,y)  iff  y is a label at t of top W(a) and
                    y[v,ρ] = x[v,ρW] for every slot of y.

The index ρW here requires only the enlarged action through a. The composite need not act through t. On numbers put D(W,x,y) iff y = x. For a real auxiliary jump g use this as a primitive rank-one graph D(g,x,y), false on inputs outside its domain or on the dummy. For general words it is a finite auxiliary condition in the records.

1. **Existence.** Use the indicated future slots and zero current bits. Slot composition follows from that of x. There is no positive current bit to check. If W fixes the enlarged support, y = x also works.
2. **Composition.** D(W,x,y) and D(V,y,z) imply D(VW,x,z) whenever the displayed actions are defined. This is precomposition of slots.
3. **Eventual equality.** Two outputs for the same input become literally equal under every genuine action strictly advancing t. A negative equality between them persists across an edge and contradicts their equality there. Thus the graph is functional in the refutation calculus.
4. **Covariance.** If L transports the query and acts with room to copy W, D(W,x,y) implies D(L·W,Lx,Ly). For strict time advance a further slot (v,ρ) on Ly has value x[v,ρLW]. The requested value on Lx is x[v,ρ(L·W)L]. They coincide by the enlarged square. For same-time L the source and output supports are fixed and the square still gives agreement on the support.

Thus D is a legal positive test. The original compression, induction and proof transformations continue to work. On short chains after the numerical replay, fixation below the new start includes all supported arrows. The single-cut schemes in the sets note therefore apply to formulas of this enlarged language.

## 4. Recording formulas whose inputs move

Let C be an ordinary source after R. The guard is n and the parameters p at C₀ may include both m and n. For a formula A(p,u) of rank r, with up to three object inputs u, use top a = C[r+1] and the old record with these changes.

* Each letter of W fixes B, with no requirement that it fix all points below n. As before W is nonempty, acts through a, maps C₀ to v and every letter ends below the last query coordinate b.
* Test the actual tuple u below n at v. Require some tuple y at v with D(W,u,y) coordinatewise such that +A(Wp,y) holds at the prefix WC[0], …, WC[r].

For each argument of top h < n we have Wh < W(C₀) = v. This gives the needed local domain even if a letter of W has endpoint ≥ v. The stored n moves with the source in the slots. Covariance follows by copying W, using §3(4) on y and transporting the test. The tables exist by descending time after the entire label domain has been enumerated.

We get the same signed exactness after a bounded wait. Write T for a query column after C and U for a later one.

**Forward.** With D₀ from C to T at position r+2 and Q from T to U at position 1 use W = QD₀. Both jumps fix the enlarged supports below n. On the advanced inputs Qu take y = Qu. Covariance under Q gives the formula. A simultaneous denial of the bit clashes at U.

**Reverse.** Let W,y witness a bit at T and assume the denial of A(p_T,u). Take P from C to U and D₀ from T to U at position r+2. Put I = (P·W)D₀. As in the sets note, I(T[i]) = P(W(C[i])) for i ≤ r+1 and Ip_T = P(Wp). We also have the literal equality

    Iu = Py.

Indeed P and D₀ fix the enlarged supports below n. On such supports I agrees with PW by the square. The time P(T₀) is strictly greater than T₀ since c(P) < C₀ < T₀. Hence Py is exactly the slot of u for (P(T₀),PW), by D(W,u,y). This is Iu. The transported positive formula contradicts the denial. This strict advance is why no choice of canonical current image is needed.

Compress the two clashes to obtain the guarded exactness tests. This works for both A and ¬A, including formulas with the set interpretation and set satisfaction.

## 5. A finite list of transfers on the whole lower domain

Install the two records of §4 for each of a fixed finite list of formulas. Take a common T after C where they are all exact. Leave a block of columns after T through E sufficient for the classical inferences below, followed by U,V. Use the comparison of §5 of the sets note,

    J = f(S,U,q+1),     F = f(S,T,q),     D₀ = f(T,U,q),
    I = (J ∗ F)D₀,      c(K) = J(T₀).

Take q above the ranks of all transported signs. The common query is the initial part of KJT, agreeing with KIT through q−1. KJ carries the whole block through E. KI fixes C pointwise with its enlarged supports. K fixes JC with its enlarged supports. At the common time t we have a real auxiliary jump J since B(J) < KJ(T₀) = t. Use the letters

    m, n   for the KI cuts,      m′ = Jm, n′ = Jn   for the KJ cuts.

Then m < n < m′ < n′ < t. For each record write L and G for the corresponding bit tests on its KI and KJ copies. Their stored data are the original source and its J-image.

**Implication on fresh inputs.** For either sign we have the actual test

    ¬∃u,v [ low(u,n) ∧ D(J,u,v) ∧ G(v) ∧ ¬L(u) ].

To check the outer denial take an arbitrary further allowed N through the required prefix. At that time the smaller data are NC and the larger NJC, including their parameters. Write g = N·J. We have B(g) < Nt, c(g) = Nm and g(Nn) = NJn. The jump g acts through the entire smaller stored prefix and maps its data to the larger ones by the square. For fresh u,v with D(g,u,v) and the required bounds, a witness W,y to the high bit gives Wg,y for the low bit. Indeed D(W,v,y) gives D(Wg,u,y) by §3. Each letter is eligible, including g. The formula is evaluated on exactly the same inputs and moved payload. This contradicts the inner denial at identity. No input here had to be in the image of N.

Use the two implications for A and ¬A and both transported pairs of exactness statements. Since D maps inputs below n to inputs below n′, ordinary propositional reasoning now gives

    A(p_low,u)  ↔  A(p_high,v)    if low(u,n) and D(J,u,v).       (1)

This is for all such tuples, with p_low = KI(p_T) and p_high = KJ(p_T). The two-record proof applies to every requested formula simultaneously. This is a bounded classical inference on the carried block, not a claim of literal bivalence of A at its first column.

If x is a given object parameter below n at T, its two images themselves satisfy D(J,KIx,KJx). Indeed both times strictly advance to t, and on its enlarged support J KI and KJ agree. Read any strict future slot to get the displayed graph condition. Numbers are fixed. On labels below m, D(J,x,x) holds by fixation. All these uses also hold after further exterior transport. The needed graph laws, including totality, may equivalently be proved for an arbitrary jump acting through a specified bound by §3 and the ordinary logical rules.

## 6. Comparing the two interpretations of sets

The following general observation avoids an assumption of elementarity between the two cuts. At the common query use the theories at n and n′ transported separately by KI and KJ. The single-cut proof in the sets note proves ZF in each interpretation. Both have the small-row scheme for arbitrary ambient parameters, also for the ternary variant if needed. Install the finitely many universally closed instances to be used before carrying the signs. In particular the instances for the lower cut permit **new upper parameters**, by universal instantiation after transport.

Write W_b, ∼_b and N_b for the well-foundedness test, bisimulation equivalence and interpreted universe at b. Then N_n embeds by inclusion of representatives as a transitive power-correct part of N_n′. Here are the details.

* For x below n, a bad row for x in H_n remains bad in H_n′. In reverse take a transitive row in H_n containing x, and intersect with a bad row from H_n′. The intersection is a small row by using the transitive row's top as guard, or an arbitrary point below n for numerical rows. It is bad by transitivity. Thus W agrees.
* For two old objects, an old coded bisimulation still works. In reverse restrict a high bisimulation to a common old transitive cover and code it on the square by the small-row scheme. This gives precisely agreement of equivalence on old inputs.
* No old representative acquires new children. For any high subset of an old set, use the lower small-row scheme with the high subset and n′ as parameters to select the old children equivalent in H_n′ to its members. This gives an old representative of that subset.

In N_n′ there is a set Y consisting of exactly the old classes. Use the upper small-row scheme with guard n < n′ and predicate W_n. Thus Y is transitive and power-correct. Put λ = Y ∩ Ord. We have

    Y = Vλ in N_n′.

For any old set its rank computed in N_n is still its rank by absoluteness of the rank recursion on its old transitive closure. At any old ordinal, the old hierarchy sequence through that ordinal is correct by transitivity, power correctness and union at limits. This proves both inclusions. Only fixed instances of ZF are required for this comparison of ranks. No general relativized truth predicate for N_n is being assumed.

The same observation applies before the comparison to H_m inside H_n. Write κ for the ordinal height of the classes represented below m as computed in N_n. There is a single formula defining this using m,n. The corresponding ordinal at m′,n′ is denoted κ′. In the common query we have

    κ < λ < κ′.

Indeed all the old classes are represented below m′. For strictness, Y itself has a representative below m′ by the small-row scheme at m′ with guard n and outside parameters. The part represented below m′ is a rank segment by the same comparison. Consequently its height exceeds λ. Use here the transported single-cut facts for m′ as well as n′. The argument also shows that the ordinals given by the successive past cuts inside a final cut are strictly increasing.

## 7. An actual elementary embedding of ranks

To prove weak supercompactness in the interpretation at n, assume a positive counterexample there at C. Supply γ > κ, a ∈ Vγ and, for the strengthened version, η < κ. Pick raw representatives in H_n for these data and for κ, the sets V(γ+1), Vγ and any other finitely many named objects. This can be done by refuting the positive existential counterexample with all witnesses included in its matrix. Include the denial of the desired small embedding. Bounds and definitions travel with the parameters. Statements needed only classically may be carried in double-negated form.

After the comparison denote the KI versions of γ,a by γ̄,ā and the KJ versions by γ,a. Work inside the common classical derivation, with Y = Vλ from §6. On old W classes define

    h([u]) = [v] in N_n′   when   D(J,u,v).

At this point h abbreviates a relation on representatives. Include in (1) the formulas W, ∼ and interpreted membership, using n on the low side and n′ on the high side. Totality and eventual uniqueness from §3 and transfer of equivalence give a well-defined injection preserving and reflecting membership. In particular the prescribed parameters map to their prescribed partners by the last paragraph of §5. Every class with a representative below m is fixed. Thus h fixes every ordinal below κ and sends κ to κ′. The KI version of η is an ordinal below κ, so it has a representative below m. Since h respects equivalence, the KJ version of η is the very same ordinal, even when the originally supplied representative was higher. Use the defining formula for κ with the two cut parameters to identify its images.

Put X = V(γ̄+1) and X′ = V(γ+1). By §6 the former is the actual rank of N_n′, since it is an old set. The image of every member of X is in X′. We now obtain the restriction of h to X as a set in N_n′.

Take a representative w for the set X × X′ there. On w° select the representatives of pairs whose entries are an old class in X and its h-image. The selecting formula quantifies over representatives in H_n and H_n′ and uses the exterior jump J. Its equivalence and pair tests are those of N_n′, with §6 for old entries. This is a definable subclass of w° with arbitrary exterior parameters. The small-row scheme at n′ therefore codes it, even if the jump itself is outside H_n′. The row is well-founded and its class is the required function j. Every actual pair in the graph has a representative in w°.

**Internal elementarity.** It is essential to handle all formula codes of the upper interpretation. Add the following fixed translated formulas to the finite list (1).

* The set satisfaction predicate Sat(X,b,s) with a formula code b and finite assignment s.
* The predicates for a tuple of length l from X, and for “the i-th entry of s is z”. At most three variable inputs are needed, since X is a parameter.

Every natural number has a numerical representative and is fixed. Every finite assignment in X is old since Y is the rank Vλ containing X, closed under finite tuples. For any assignment s and any of its indices i, (1) applied to evaluation gives h(s)(i) = j(s(i)). This is for all internal indices. Set satisfaction for X on old arguments is absolute to the transitive part Y, by the recursion on formula codes with the same natural numbers and finite assignments. Now (1) for Sat proves

    Sat(X,b,s)  ↔  Sat(X′,b,j ∘ s)

for every internal code and assignment. Thus N_n′ sees an elementary embedding j from V(γ̄+1) to V(γ+1).

Its critical point is κ, since γ̄ > κ and h fixes all smaller ordinals. We have j(κ) = κ′, j(ā) = a, η < κ and γ̄ < λ < κ′. This contradicts the KJ version of the denial. The use of γ̄ here is internal to the common query. It need not have been selected in advance in the original counterexample.

For completeness κ is an uncountable cardinal in the intended lower-bound statement. One can first prove the displayed small-embedding assertion for the ordinal height without assuming cardinality. It exceeds ω since the old part contains ω and its successors. If this ordinal were not a cardinal, take a surjection from a smaller ordinal onto it as the requested parameter at a sufficiently large target. Its preimage would surject from an ordinal below the critical point onto that critical point. All entries and the domain are fixed, so the image function cannot be onto the larger ordinal. This is a contradiction.

Use k earlier past columns and a last past column R. Apply the argument separately to each earlier column with the same last cut n. The ordinal heights are strictly increasing by §6 and all k small-embedding conclusions hold in N_n. ES and ZF there come from the sets note.

## 8. A consequence with Choice and the arithmetic bound

First, in ZF each of the displayed weakly supercompact cardinals is measurable. Take γ above κ+ω. The target sees a limit ordinal strictly above κ, so the source sees one above the critical point κ̄. This gives ample finite rank for all the measure tests. From the small embedding form

    U = { X ⊆ κ̄ | κ̄ ∈ j(X) }.

This is a nonprincipal κ̄-complete ultrafilter by the usual embedding argument, using the fixed indices of any sequence of length < κ̄. It belongs to the source rank. Choose γ large enough that the source and target see all sets and sequences entering the respective measure tests. Elementarity then gives a measure on κ in the target, which is still a measure in the universe. The critical point κ̄ itself is an uncountable cardinal by the same fixed-surjection argument as in §7 and fixation of ω. Since the lower bound η on κ̄ was arbitrary, the ZF interpretation also has unboundedly many measurable cardinals below each of the selected weakly supercompact cardinals.

For a finite list choose one measure U_i at each cardinal. In the class H of hereditarily ordinal-definable sets allowing the entire fixed list as additional parameters, the usual HOD argument gives ZFC. The list need not itself be in H. For each i,

    U_i ∩ H

is definable from the list and has hereditarily definable members, so belongs to H. It measures every H-subset of its cardinal, and completeness for H-sequences follows from the original completeness. The measured ordinals remain cardinals. ES transfers to H by relativizing the sequence and club definitions with the fixed list as extra parameters. The ordinals are the same and restriction of the chosen set of ordinals is absolute. This proves the T₂ consequence. It does not put the small embeddings themselves into H.

The ability to choose measures for a fixed finite list does not give a simultaneous choice of measures on an unbounded set of cardinals. I have not transferred that additional ZF conclusion to H.

For uniformity use the proof transformation of §8 of the sets note. A proof uses at most the maximum k among its finitely many cardinal axioms. Retain k+1 past columns. One can use a tuple coded as a set for the parameters of the HOD interpretation. Expand each of the k instances separately and combine them by the proof calculus. This only requires the usual finite proof transformations, uniformly on the proof code. No internal infinite choice of measures is needed.

The new finite action closure records partial point maps and partial label maps on jumps. Extra slots and bit domains are bounded finite lists computed in descending time and increasing top. The D test on tuples uses these already computed slots. The list of formulas for (1) is fixed for the rank embedding proof. For each, choose the height for its record and the record of its negation, and take the maximum wait for exactness. Include the ranks of the transported assumptions when choosing q. Allow the refutation bound of the classical derivation in §§5–7 as the length of the carried block, with U,V after it. That derivation uses the installed instances of the single-cut facts as ordinary assumptions, so it has no recursive dependence on the comparison being proved.

The interpretation of ω and the output extraction are unchanged. H has the same natural numbers. The proof transformation is intended to be primitive recursive and verified by induction on codes in PA, in the same paper sense as the preceding notes.

## 9. Audit points and remaining obstruction

The most important new checks are the use of arbitrary strict-future slots in §2, literal equality on the reverse passage in §4, and coding the graph with a new exterior parameter in §7. The proof relies on universal small-row instances having been obtained before comparison. It never infers that every transported bit table is an actual extensional set.

One might try to invoke Woodin's restoration of Choice to promote T₁ directly to a ZFC supercompactness bound. That needs an additional argument. For a target γ correct in the strengthened Σ₁ sense, the definition used in that theorem also asks for correctness of the source γ̄ in the target universe. Here transported correctness at best immediately gives correctness in the smaller part Vλ. Transitivity and power correctness of that part do not by themselves justify the upward transfer. The same issue occurs for higher correctness predicates in a proposed Vopěnka reversal.
