> **Provenance.** Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/UNF-sets.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# From copying jumps to set theory

28 December 2026 · Paper argument for review, no proof assistant verification

**Proposed bound.** Write ES for the first-order scheme “Ord is essentially subtle”. For any definable class club D and class sequence of nonempty families E(α) of subsets of α, allowing set parameters, there are α < β in D and P ∈ E(β) with P ∩ α ∈ E(α). My claim is

    PA + UNF ⊢ RFN_Π⁰₂(ZFC + ES).

In particular this would rule out a proof of UNF in consistent ZFC by the second incompleteness theorem, since the conclusion implies Con(ZFC). The target is a scheme. The argument does not give a subtle cardinal or a Vopěnka cardinal. See [Lücke, Definition 1.3 and Theorem 2.4](https://www.math.uni-hamburg.de/personen/luecke/publications/wcompact.pdf#page=2) for this formulation and its equivalence over ZFC to a proper class of C⁽ⁿ⁾-strongly unfoldable cardinals for each positive n. The proof below derives the scheme directly.

Read [the arithmetic argument](UNF-reflection.md), §§1–7, for the array construction, signed tests, refutation calculus and arithmetic extraction. I use [UNF](Normal-forms.md) with its **left distributivity law on labels**. After getting the marks, I do not use uniqueness of normal forms, the injectivity requirement, or the law for products below a critical point. I have not obtained this bound from the weaker pointwise hypotheses of the arithmetic argument.

The inspiration for the logic and the quotient is [Hu, §§5, 8 and 9](https://hexagonmath.org/pdf/2612.03816v1#page=25). The issue here is that no jump can act twice on a point it moves. We replace a single iterated map by coherent maps between every pair of columns. Two different ways of moving the same question will give a common upper segment and different lower segments. Recording both answers to a question lets us compare their traces even on fresh inputs.

## 1. Strengthening the arrays

Use B for the base column, A(f) and B(f) for the domain and image endpoints of a jump. A word acts rightmost first. Write L·f for successive left products under the letters of L, starting with the rightmost. For a word W use L·W letter by letter, keeping their order. Whenever all endpoints are strictly below a point through which L acts, the products exist and

    (L·W)L = LW

on the original domain in question. In particular this identity only asserts a square on images. If B(g) < A(f) and L acts with strict room above B(f), distributivity gives

    L·(f ∗ g) = (L·f) ∗ (L·g).

For a column X write X₀ = X[0] and Xₕ = X[H]. Use the wide arrays of §2 of the arithmetic argument with strict domain slack. Denote a position-q witness by f(X,Y,q). Keep one past column S after B, followed by the ordinary columns. We need the following additional facts.

1. All outgoing witnesses of a nonfinal column X have one critical point c_X. For X other than B this is strictly between the previous column and X₀. For each pair X < Y the witnesses at every position agree on the entire prefix through X₀. Call this map e(X,Y).
2. For X < Y < Z, on that prefix e(X,Z) = e(Y,Z)e(X,Y).
3. Both properties hold again in each initial subarray after any word L fixing B and defined through the last coordinate of that subarray, with witnesses L·f, critical points L(c_X), and agreement on the **entire new prefix** through L(X₀).
4. For S < T < U with another column V after U and J any position witness from S to U, keep a jump K with c(K) = J(T₀), A(K) > Uₕ, B(K) < V₀. One can require this for all triples of nonbase columns. These reserves transport by the square.

Here are details of the verification. In the construction of a new target, the initial jump from the latest source has critical point the minimum of the incoming domains, including the extra full witnesses. These domains are strictly above the previous column and below the latest start. Earlier critical points are fixed. All subsequent edits preserve them.

In the notation of the arithmetic construction, an edit h at position q has critical point the current target entry q, strictly above the final target entry 0. Going from position q to q+1 replaces each f by h ∗ f. The endpoint of h is below the next editing domain and thus below the final entry q+1. After L the same product identity holds. The copied h fixes every point through the new target start. Both the arguments through the new source start and their images under the old witness are in that fixed prefix. The square gives equality there. The same comparison with the final extra full witness is available if L acts through a later column, since then the last edit and the extra witness have strict room.

When Z immediately follows Y the initial witness X → Z is J ∗ G, where J is the initial Y → Z jump and G the extra full X → Y witness. After transport, L·J fixes every point through L(X₀). The square gives the claimed composition on the entire enlarged prefix, using the preceding comparison with G. For an arbitrary last target factor through its immediate predecessor and induct. This proof works for a common L on any original initial subarray before thinning. In particular, if a tail has been discarded and a further word acts only through the last retained column, concatenate the words on the original prefix ending at that column. No extension through the discarded tail is needed.

For item 4 spend one extra working interval immediately after finishing each column U. Use its starting mark as the domain endpoint for every required K. The next working domain is above all their endpoints. Thus H + 2 + L(H + 2) marks suffice for L nonbase columns. Retain the relevant reserves when thinning. In the last column no reserve is needed. In particular compression can discard a tail, since each reserve still required is bounded by a retained column.

## 2. Objects with moving parameters

Fix the finite system, B and H. An allowed action is a word fixing B pointwise. At a time t > Bₕ the point sort consists of all points < t. The object sort consists of the present numbers of the arithmetic argument and additional labels, each with a point as its top a < t. Numbers have no top. Write

    low(x,d)  iff  x is a number or top(x) < d.

For points the corresponding condition is simply x < d. The structure H_d restricts both sorts by these conditions. Restriction includes every present number. Time t is external to the language.

Use equality, point order, number status, the top graph, number arithmetic in graph form and two relations E(z,x), R(z,x,y). For numerical z, E(z,x) means x is a number less than z, and R is false. For a label z with top a, the relations can be true only on inputs low at a. The language has no built-in cuts. We will supply any cuts as ordinary point parameters. Number quantifiers can be treated as a separate sort ranging over the numeric objects.

### The finite list of labels

Enumerate in decreasing order of t and, at each t, increasing order of a. At (t,a) enumerate all tables of the following form, identifying identical tables at that location.

* There is a bit for each of E and R, each tuple of lower inputs of the appropriate arity at t and each last coordinate b > t. Require monotonicity in b.
* For each allowed L through t with t′ = Lt > t, store a destination label at (t′,La). Use just one slot for a given pair (t′, L restricted through a). A same-time action is the identity on labels. In fact a word fixing t fixes the prefix through t by the jump inequality.
* Require the slots to act by composition, with the second slot read at the first destination. Require a true bit at (t,b) to persist under any allowed L through b, at (Lt,Lb), on the moved tuple and destination label.

These are finite checks. Point maps, including their domains, suffice to index the actions. The lower input actions are available already, as are all strict future destinations. A family of zero tables with slots to the corresponding zero tables exists by the same recursion. Numbers stay unchanged under transport. Composition on slot indices is well-defined since the image of the prefix through a lies in the prefix through La.

The key consequence is

    Lt = L′t and L = L′ through a  ⇒  Lz = L′z for every label z of top a at t.

A label with fixed top can still change as time changes. We only compare its destinations at the same time. In particular, passage along array edges is independent of the position used, composes across skipped columns and commutes with exterior transport on old assignments. Use §1 on point prefixes and then the slot rule. These statements concern whole labels, including their future slots.

### Logic

Read E and R at the first two coordinates of the query. All other atoms have rank one with their stated literal meanings. Positive equality is literal equality. Distinct tables may acquire the same destination. We never assume persistence of literal inequality of tables. The equality axioms use reflexivity and substitution on equal parameters. A negative equality uses the ordinary K test. Take low as a primitive atom with the displayed interpretation. Both its signs have their literal meanings because number status is invariant and the top of every transported label is the image of its top. The top graph always has the current top as a witness for a label, so the defining equivalence for low follows in the calculus as well.

Use conjunction, existence at the first coordinate and negation K as in §§4–6 of the arithmetic argument. Under K move **all** free parameters by the word being tested. Parameter presence, covariance and last-coordinate monotonicity follow by induction. A sign passes along an edge using the witness of its rank, with the same destination assignment for all ranks. In compression, the fresh tuple lives at the new first coordinate. The old parameters there agree with the ones at the query since the position witness Q and the ordinary passage agree through the old start, and both are followed by the same exterior action. Thus compression, cut and all the logical rules apply. For the numerical induction proof the short edges after moving to V have witnesses fixing every point below V₀. On the original parameters at V all the routes to a common short-chain time therefore agree, by the slot rule. This proves induction with arbitrary parameters in the enlarged language.

We will say that an assertion is derivable when its denial closes with computable height and edge bounds in that calculus. Assertions already obtained can be combined by ordinary first-order proof, using cut. A simultaneous list of positive tests is used literally only where specified. In particular a classical equivalence is never assumed to be pointwise equality of the two tests. Universal axioms can be given as denials of existential counterexamples. To refute the opposite sign use the negative-negation rule. Structural facts such as the top restriction on E follow by zero-edge clashes on violating positive data and the elementary logical rules. Order and the number/top alternatives are invariant and exhaustive.

## 3. Two segments and a comparison

At the current ordinary column T use the designated point parameters

    m = c_S,            M = e(S,T)(m).

They satisfy Bₕ < m < S₀ ≤ Sₕ < M < T₀. An ordinary advance fixes m and carries M to the designated value at the new column. Under an exterior word both move as ordinary parameters. Thus one may keep them as named constants in the refutation calculus. In all the formulas below mentioning a variable cut, every occurrence of that cut is explicit.

For S < T < U use position q witnesses F from S to T, D from T to U and J from S to U. Put

    I = (J ∗ F) D.

Then I and J agree on T[p] for p < q, since D(T[p]) = J(S[p]) and the square applies. They agree below m and on M. Indeed D(M) = Jm by coherence, and (J ∗ F)(Jm) = JM. For y < M we have

    I(y) = D(y) < Jm,

since the copied critical point is Jm. In contrast I(m) = m. The maps agree on destinations for all parameters low at m, including labels. Here and in the following comparisons the two images of a formula are evaluated with its own transported parameters. They need not both be the designated cuts of a single array. All these calculations also work with J at position q+1 and F,D at q.

**Elementary inclusion.** For each pure formula, H_m is elementary in H_M, as a scheme. For the witness test, suppose a positive existential in H_M with parameters in H_m, and a denial of a witness in H_m for the very same H_M matrix. Take q larger than the ranks involved. Transport the positive witness by I and the denial by J. The witness is now below Jm, the upper bound is JM in both matrices, and the old parameters agree. Identity contradicts the denial. This works for either sort. These are the Tarski–Vaught tests, with the inner matrix relativized to the upper structure. The usual induction on formulas gives elementary inclusion. Quantifiers restricted to a segment mean existential quantifiers conjoined with the indicated bound, with universals obtained by negation. The downward closure of rows follows from the top restriction.

In particular there is no last point below m. For any point there the larger structure has a greater point, witnessed for example by m. This fact also transfers to H_M as the pure sentence about having no last point.

## 4. Recording an arbitrary formula

Fix a formula A(p,u) with positive test of rank r, where u is one or two object variables. The tuple p can include points, numbers, labels, and the designated cuts. Use a source column C after S and a guard s ≤ m. The record retains

    C[0], …, C[r+1], s, p at time C₀.

Write a = C[r+1]. To define the record also allow arbitrary such increasing source prefixes above B, with Bₕ < C₀, s < C₀, p present at C₀. We require every letter below to fix B in addition to the condition on s. At any time v > a make a label of top a. Its designated bit at (v,b) is true on u precisely when u is low at s in every coordinate and there is a nonempty word W such that

1. W acts through a, each letter has critical point ≥ s, each letter fixes B and each letter has endpoint < b.
2. W(C₀) = v.
3. The positive test of A holds at W(C[0]), …, W(C[r]), on Wp and the **current** inputs u.

Set the other arity to zero. Here a cut appearing in p moves under W, even if its original value was s. The guard itself always tests the current inputs against s.

**Existence of the label.** At the destination of L use the same construction with source data LC, Ls, Lp at the moved source time and with time Lv. This depends only on Lv and the restriction through a. It respects composition. For covariance of bits, replace W by L·W. Each copied critical point is at least Ls and is above Bₕ, and each copied endpoint is below Lb. The square on the source data, including the slot identity for p, and covariance of A give the required bit. Increasing b preserves the old witness.

This uses an arbitrary A, including one quantifying over all labels. First enumerate the entire finite domains of §2, whose definition is independent of A. Evaluate A over those domains. Then prove that the proposed tables occur in them, by descending induction on v simultaneously for all source data. Future slots refer to already identified tables. The bits require only the previously completed evaluation of A, with no self-referential definition of the domain. For fixed b,s one searches the nonempty composition closure of the eligible partial point maps. The endpoint condition is on individual letters.

**Exactness after a bounded wait.** At later ordinary T write p_T for the passage of p from C to T. The record at T has the original source data, since any later ordinary advance fixes the source prefix and its parameters at their source time. In an exterior image the entire source data move. Retain C in the arrays for this argument. Write P for the indicated bit test. For u low at s we have the following two one-edge clashes.

* Given +A(p_T,u) at T, obtain +P at the next U on the advanced inputs. Use W = QD with D from C to T at position r+2 and Q from T to U at position 1. Both endpoints are below U[1]. The first jump D carries the source prefix through r+1 to the corresponding entries of T and carries p to p_T. Covariance under Q gives the last condition. A simultaneous −P persists and clashes.
* Given +P and −A(p_T,u) at T, take its witness W. Use J from C to U and D from T to U at position r+2. Put I = (J·W)D. Then for p′ ≤ r+1,

      I(T[p′]) = (J·W)(J(C[p′])) = J(W(C[p′])).

  In particular I is defined through the coordinate required for the denial. Coherence gives Dp_T = Jp at time U₀, hence Ip_T = J(Wp) at time JT₀. Further, J and I agree on the current inputs u by agreement below s and equality of their destination times. Transporting the positive test in condition 3 by J contradicts the denial evaluated along I.

The letters here all fix B. In particular every original W letter has critical point above Bₕ, so its copy under J does too. When u is outside the guard the bit is false by definition, including after any simultaneous transport.

Consequently after a bounded number of ordinary edges we have the actual positive test of the sentence

    Exact(P,A,s,p_T)   meaning   ¬∃u [P(u) differs from (low(u,s) ∧ A(p_T,u))].

Take any fixed Boolean expression for “differs”. Its positive test with a fresh tuple closes by cases from the two clashes and the guard facts. Apply compression with that tuple bound. In a transported array the retained data are exactly the transported record data by the slot construction. Thus this compression applies to the very label chosen above. Finitely many exactness assertions can be obtained together by persistence.

For s = m the record is in H_M at T, since a ≤ Cₕ < M. This supplies a label in H_M giving an exact row of the objects of H_m satisfying any given ambient formula, including formulas computed in H_M. To prove such an existence assertion, carry a denial from C until exactness is obtained and use the record itself. The same argument gives binary relations.

## 5. The two-record comparison

This is the main step. We give both uses of it. Here and below one can keep finite tuples of parameters.

* **Small rows.** For any point s < m and arbitrary ambient parameters, there is a label in H_m giving the exact unary or binary relation defined by A on inputs low at s, false elsewhere.
* **Reflection with a trace.** Let z be low at m and p arbitrary. Suppose Φ(m,M,p,z). For any formula A(m,M,p,z,u) there are a point d < m and parameters p′ of the corresponding sorts such that

      Φ(d,M,p′,z)
      ∀u low at d  [ A(d,M,p′,z,u) ↔ A(m,M,p,z,u) ].

  Here u is one or two object variables. All named parameters must appear explicitly. The high cut M and the low parameters z are unchanged. Bounds on p′, if desired, go into Φ.

We verify these by refuting an existential counterexample. Start with the parameters at C. In the second case retain +Φ and the denial of the displayed conclusion. In the first case retain the denial of a small exact row. Make records P⁺, P⁻ for A and ¬A with the same guard s, using s = m in the second case. Take T sufficiently far after C for both exactness tests of §4. Keep the original signed assumptions by ordinary passage, so the parameters now have their values at T.

Leave as many columns as needed after T through a column E, followed by U and V. The first block will be used for a fixed logical refutation below. Use q greater than all ranks of the signs being transported at T, and H ≥ q+1 as well as all earlier requirements. Take

    J = f(S,U,q+1),   F = f(S,T,q),   D = f(T,U,q),
    I = (J ∗ F) D,    c(K) = J(T₀)

with K from the reserve at U. The common query is the prefix of KJT, through position q−1. The maps KI and KJ agree on that prefix by §3. In particular they are both legal there. More explicitly D(T[p]) = J(S[p]) for p < q and (J ∗ F) maps these to J(T[p]) ≤ B(J) < A(K). The word KJ acts through Eₕ and transports the whole block from T through E, including B and S, since J(Eₕ) ≤ B(J) < Uₕ < A(K). The word KI need only act through the ranks of the signs used from its side.

The action I fixes the entire source C since D fixes C and the copied critical point Jm exceeds A(J). The action K fixes C and JC pointwise since JCₕ < J(T₀). Also

    KI(m) = m < Jm = KJ(m),       KI(M) = KJ(M).

Both actions agree on low parameters z at m. Apply both to the two positive exactness tests. Write L⁺, L⁻ for the labels obtained via KI, and G⁺, G⁻ for those via KJ. The L records have their original source data and tops ≤ Cₕ < Jm. The G records have the J-images of the source data. With guard s < m both guards are s. With guard m they are m and Jm respectively.

**The crucial direction.** On the smaller guard the positive bits of G imply the corresponding bits of L, for either sign. Indeed a witness W for the G bit gives WJ for the L bit. Its source data agree by composition, the current input tuple stays the same, and every letter has critical point ≥ s. The extra letter J is eligible because

    B(J) < KJ(T₀).

This strict inequality is the purpose of K. Without K even the endpoint of J can exceed the available bound.

We need this implication as a signed assertion allowing arbitrary fresh inputs. For any further allowed word N through the query coordinates, the smaller source is NC and the larger is NJC, with their corresponding payloads. Replace J by N·J. Its endpoint is N(B(J)), still strictly below the new time. Its critical point is Nm, at least the smaller guard Ns. The high witness letters have critical points at least NJs ≥ Ns. The copied jump carries the entire smaller source and its payload to the larger ones by the square and slot rule. Concatenation now works on every fresh tuple below Ns, whether or not the tuple is an N-image. Thus for each sign the actual test

    ¬∃u [ low(u,s) ∧ G(u) ∧ ¬L(u) ]

holds at the common query, using the smaller guard there. A putative failure after N would give a positive L bit contradicting the inner denial at identity.

**Using both signs.** The two transported exactness pairs say that on the smaller guard each pair describes a formula and its negation. The two implications force those formulas to agree there. This is an ordinary classical inference from the four exactness assertions and two implications. It does not assume finite pointwise bivalence of the formulas. Use its bounded refutation on the transported block KJ(T,…,E). The parameters from KI are simply additional free variables at its first time. They need no designated interpretation on this block. The size of the block can be chosen before U,V since the logical inference depends only on the formulas.

For small rows the guards agree everywhere. Hence L⁺ gives the required exact row for the KJ version of A, and its top is below KJ(m). This contradicts the KJ denial. For reflection the KI version of Φ supplies the proposed witness d = KI(m), p′ = KI(p_T) at the common query. Its upper cut and low parameters agree with the KJ version, and d < KJ(m). The two implications give exactly the required agreement below d, contradicting the KJ denial. This proves both schemes.

The strict bound on the inputs matters. No agreement is claimed for inputs having top exactly d. In particular, one must allow a letter of critical point exactly the guard in §4.

## 6. Interpreting sets

From now on work in ordinary classical proofs from the schemes just established. Statements about interpreted structures are formula translations. Elementary inclusion means one instance per formula. No finite column is claimed to be an actual model. This part adapts [Hu, §§9.1–9.2](https://hexagonmath.org/pdf/2612.03816v1#page=26).

Write x° for the row of raw objects u satisfying E(x,u). In H_m one has exact rows for definable subclasses of a given row, and binary relation codes on its square. Use small rows with s the top of the given object, or any point below m for a number. In fact this works for definitions using arbitrary outside parameters. For a finite list of objects one can choose a common strict bound below m by §3. This gives the finite list itself as a row, and a transitive row containing the list by taking all objects low at that bound. It also gives finite unions of rows and the row of members of members. For each assertion using just internal formulas and parameters, universally close the parameters and transfer it by elementary inclusion to H_M.

In either structure call a row bad when each of its members has a member in the same row. Define

    W(x)   iff   x belongs to no bad row.

Thus W(x) iff all members of x satisfy W. For the reverse obstruction, if a member is in a bad row, adjoin x to that row. Every nonempty definable class of W objects has an E-minimal member. Otherwise intersect it with a transitive row containing one of its objects. The coded intersection would be bad.

A relation code is a row together with a binary label restricted to that row's square. Say x ∼ y if a coded bisimulation relates them, requiring matching of all children in both directions at every related pair. Identity on a transitive row, inverse and composition give an equivalence relation. For composition take a transitive row containing both domain objects and code the composite on its square. Moreover

    x ∼ y   iff   the children of x and y represent the same classes.

For the nontrivial direction restrict the definable relation ∼ to the square of a transitive row containing x,y and add the pair (x,y). All old matches stay in that square and the hypothesis gives the new matches. W is invariant under ∼. Otherwise an E-minimal W object equivalent to a non-W object would have a member with the same defect by matching.

Interpret N_b for b = m,M by W modulo ∼, with [u] ∈ [x] meaning that u is equivalent to a child of x. These are fixed formulas. The matching criterion gives extensionality. We have

    N_m ≺ N_M    with transitive range,

since the definitions agree on old objects and all children of an old object are old. We identify the old classes by inclusion.

The empty row, pairs and the row of members of members give Empty Set, Pairing and Union. Separation uses a definable subclass of the given representative's row. Foundation follows by taking an E-minimal W representative among all representatives of members of the nonempty set. A common element would have a representative among its children in the same definable class.

In H_M take the §4 row at guard m of exactly the old raw objects satisfying W as computed in H_M. Its class Y in N_M is a transitive set whose elements are precisely the old classes. The following arguments take place in N_M with this parameter and reflect the resulting existence assertions to N_m.

* Y contains the empty set and is closed under set successor. This gives Infinity.
* If a formula with old parameters defines a function on an old set, it still does so in N_M. Each input is old and its old output still works. Uniqueness puts the range in Y. Separate the range on Y. This gives Replacement instance by instance.
* Let [x] be old and let [z] ⊆ [x] be arbitrary in N_M. Code the following subclass of x° by a small row in H_m, using §5 with z and M as outside parameters.

      { u ∈ x° | some v ∈ z° satisfies u ∼ v as computed in H_M }.

  The row is W, and its class in N_M equals [z] by the subset hypothesis. Thus every such subset belongs to Y. Separating all subsets of [x] on Y gives Power Set.

This proves ZF in N_m, hence in N_M by elementary inclusion. Also Y = V_δ there, where δ consists of the ordinals of Y. Indeed ranks of old sets and the cumulative stages at old ordinals are old by elementarity and their unique definitions. Transitivity gives both inclusions. The next step needs only the ordinal cut, not the full rank equality.

## 7. A direct proof of the class scheme

Inside the interpretation use the following formula Δ(d,ξ), with upper cutoff M explicit. It says that ξ is an ordinal of N_M and its members are exactly the ordinals of N_M having a W representative low at d. In particular Δ(m,δ) holds. If d < m and Δ(d,ξ) holds, then ξ < δ. Indeed, by small rows at guard d, the W representatives low at d whose classes are ordinals in N_M form the exact row of an object in H_m. Its class in N_M is ξ, so ξ is old. This argument needs no general elementarity assertion at d.

For a class club D and sequence E defined in N_m with old parameters z, assume the hypotheses of ES. They continue to hold in N_M. Every old ordinal is below a larger old member of D by elementarity and unboundedness in N_m. Hence δ ∈ D in N_M by closure. Choose P ∈ E(δ) there.

Apply the trace assertion of §5. Use a representative of P as the high parameter, representatives of z as low parameters, and use the following translated formulas, with d in place of the variable lower cut.

    Φ(d,M,P,z)   says   P is represented by a W object in H_M and
                         ∃ξ [ Δ(d,ξ) ∧ ξ ∈ D ∧ P ∈ E(ξ) ].
    A(d,M,P,z,u) says   u represents an ordinal in N_M belonging to P.

Every use of D,E here is their defining formula in N_M. We obtain d < m and P′ with some α < δ in D and P′ ∈ E(α). Every ordinal below α has a representative low at d by Δ(d,α). Agreement on those inputs and P′ ⊆ α give

    P′ = P ∩ α.

The pair α,δ witnesses the requested conclusion in N_M. The existential conclusion has just the old parameters z. Reflect it to N_m. This proves the scheme with parameters, directly in ZF.

For Choice use the constructible universe in N_m. Gödel's relativization gives ZFC there. For an instance in L with parameters from L, relativize the definitions of D and E to L. They define a club of the same ordinals and nonempty families of subsets in N_m. Apply the scheme just proved. The chosen P is constructible by the family condition, and its restriction is absolute. Thus L of N_m satisfies ZFC + ES. The argument uses the usual [axiom-by-axiom constructibility proof](https://math.berkeley.edu/~marks/notes/set_theory_notes_4.pdf#page=86).

## 8. Uniformity and extraction

The numerical objects represent exactly the natural numbers of N_m. By strong induction with parameters all numerical objects are W, since the children of n are the numbers < n. Distinct numbers give distinct classes by Foundation, and zero and successor correspond to the set operations. Small rows give the row of all numbers by using any s < m. Its class is inductive, and induction with a representative of any inductive set as parameter shows that it is contained in every inductive set. It is therefore ω. The primitive recursive graphs agree by their recursions, and relativizing to L does not change the natural numbers or those graphs.

Here are the uniformity requirements for the claimed PA bound. This is a paper account of the proof transformation.

1. Use the signed calculus of the arithmetic argument. All tests including those with moving labels are computed on finite domains. At each location the candidate tables are bounded by a finite product of bit choices and already enumerated slot choices. Enumeration by descending time and ascending top, checking every composable pair and each bit constraint, is primitive recursive. The closure of the partial point maps of a specified alphabet suffices for §4, including a separate flag for nonempty words. For hereditary array conditions one may quantify over coded words in the fixed arithmetic closure predicate. Alternatively retain their actions on the finite list of jump labels as well as on points, with undefined values recorded.
2. All logical transformations in §§2–5 have bounds obtained from syntax. In §4 choose the height for the ranks and the two extra positions, refute the fixed Boolean failure using the two one-edge clashes, and add one edge for compression. In §5 take the maximum wait for the records, the refutation length for the indicated classical consequence, and two more columns U,V. Take a height covering their subderivations and q+1. In computing these lengths one uses the arithmetic note's rules for cuts and signs. The ordinary logical consequence at the common query uses only order, top facts, substitution and the supplied assertions. It does not invoke the very scheme being proved.
3. For §§6–7 translate quantifiers by fixed domain formulas and equality by the equivalence formula. A proof of a formula in the interpreted language becomes a proof of its translation by induction on proof lines, with congruence by induction on formulas. The Tarski–Vaught induction in §3 uses one witness test at each existential subformula. The proofs for Separation, Replacement and ES are fixed derivation templates with the defining formulas substituted and fresh variables renamed. No assertion that a single structure satisfies a uniform truth predicate for the entire language is required.
4. For the L translation the fixed axioms use fixed relativized proofs. For the variable instances, the usual reflection argument on L uses the finite subformula list, bounding witnesses for its existential subformulas over a given L stage by Replacement, then iterating those bounds through ω and taking the union. This yields the relativized separation instance by definability over a sufficiently large stage. For a functional range first bound all outputs on the given set by Replacement in the ambient ZF, then use the same finite reflection argument to define the range over a stage. These derivations are generated by finite syntax recursion. The ES step is direct formula relativization as above.
5. Compile a proof of arithmetic totality to a refutation with free numerical input and the denial of an accepting computation, as in §§6–7 of the arithmetic argument. The numeral graph and the input are supplied by preliminary columns. Retain B and one S before the starting column. If the edge bound is l and the largest needed input or numeral is u, L = 2 + 2u + l nonbase columns suffice. Use §1 for the mark count. If no output and certificate bounded by the system size exist, the denial holds under all words since all present numbers are so bounded. This contradicts closure. The same bounded-matrix compilation gives uniform Π⁰₂ reflection.

These checks use induction in PA on codes for finite constructions and proofs. In particular the interpretation does not pass to an infinite limit of the finite trials. For each fixed totality proof the mark threshold is still linear in the input. The diagonal argument of the arithmetic note then gives eventual domination of the provably total functions of ZFC + ES by the minimum point counts, assuming systems exist at every length.

## 9. Status and next checks

The main points to audit independently are the enlarged-prefix argument in §1, the dependence of a slot on its source support and destination time in §2, the two transported copies of exactness in §5, and uniformity for internal proof codes in §8. The lower bound uses distributivity precisely to obtain coherence after arbitrary transports. It leaves open how much farther the supply of jumps or uniqueness of normal forms can take the argument. In particular §7 compares traces on ordinal representatives. It supplies no set coding an elementary embedding on a whole larger rank.
