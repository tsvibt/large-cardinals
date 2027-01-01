> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/REPLACEMENT.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: none. Not peer reviewed.

# From Z to ZF via bounded images

[PA proves that F implies uniform Σ₁ reflection for ZF](ZF-REFLECTION.md). The proof uses the smaller region described below together with the [earlier Z construction](Z-REFLECTION.md).

[Bottom.model_with_schemes](Cardinals/Triples/SelectSchemeModel.lean) constructs a transitive substructure of the ambient quotient satisfying BST, including Infinity and Power Set. For any requested internal raw formula bound, it has Separation, Strong Collection and Replacement for [represented predicates and relations](#represented-schemes). [InnerSchemes](Cardinals/Triples/InnerSchemes.lean) connects these represented schemes to the satisfaction relation used for internally coded ZF proofs.

* [The ZF reduction](Cardinals/Triples/ReplLower.lean) isolates one obligation called `ImageSupply`. It concerns the range of each definable function on the quotient of names.
* [The selected comparison](Cardinals/Triples/SelectCompare.lean) gives agreement at two markers for all old assignments in a single compositional predicate.
* [The witness bound](Cardinals/Triples/SelectModel.lean) gives a common threshold inside the smaller region for witnesses of any ambient binary formula within the requested budget.
* [Raw Collection](Cardinals/Triples/SelectCollection.lean) turns this threshold into an old membership row.
* [Local images](Cardinals/Triples/SelectImages.lean) gives an actual cover and an exact quotient image for a translated set graph when its parameters, input row and pointwise witnesses are old.

All names below are relative to `Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder`. The ZF reduction is under `Named.Raw.Profile`, the finite comparison under `Window` and the selected comparison under `Named.Raw`.

## The exact covering problem

Work in a possibly nonstandard model of PA + F. Write E for the raw predecessor relation, S for the bounded satisfaction predicate and I for an assignment of parameters. A good name passes the internal well-foundedness test. Equality of names in the quotient is the relation `Related E`.

For a formula t with two bound slots, write G(x,y) for its reading with x, y and the parameters I. Suppose G gives a total function on good names with uniqueness modulo quotient equality. For each good X, we want a single raw name b satisfying

```text
for each x with E(x,X)
    there exists y with E(y,b), Good(y) and G(x,y).
```

This is [Covers](Cardinals/Triples/ReplFilter.lean). The bound b may contain unrelated elements and bad names. One literal witness per literal input suffices. No witnesses for other representatives are requested.

[Matrix.Model.cover_iff](Cardinals/Triples/ReplValidity.lean) proves that this requirement for each such function is equivalent to truth of the project's actual Replacement instance, given the formula budget and the available cut for good names. Here is the argument.

1. Remove bad names from b with the raw cut. The remaining row is good because each of its members is good.
2. Apply Separation to the formula saying that some member of X maps to the candidate output. Shift the free variables so that the new parameter X occupies slot zero.
3. Use invariance of the graph under changing representatives, and uniqueness, to recover **every** output in the quotient. Conversely, an exact image already gives a raw cover.

[Uniqueness](Cardinals/Triples/ReplUnique.lean) and [the range formula](Cardinals/Triples/ReplRange.lean) use the actual internally coded substitutions. [Closure](Cardinals/Triples/ReplClosure.lean) handles admissible parameters. [Replacement budgets](Cardinals/Triples/ReplBudget.lean) work for nonstandard proof codes. The same model then validates the bounded ZF proof and supports the numerical readback from the Z proof.

`Bottom.lower_of_images` proves the desired PA implication **assuming** that for every required bound m, a suitable `ArithmeticModel` can be chosen with `BoundedImages m`. [ArithmeticModel](Cardinals/Triples/NumModel.lean) is already available without the image clause. The cover has to hold in the very same interpretation used to validate the proof.

## A cutoff guard in the existing two-symbol language

A positive label v already stores its first spine coordinate. The [mixed atom](Cardinals/Triples/CapAtom.lean) reads the original arithmetic relation on two bottom labels. With positive second argument v it asks whether the top of the first argument lies strictly below that first coordinate. The predecessor symbol stays unchanged. [The selection compiler](Cardinals/Triples/SelectLiteral.lean) uses this mixed literal when the input arithmetic relation has some edge x → y with x < y. [Wire.rel](Cardinals/Triples/WireGuard.lean) has such an edge. For the earlier successor-only argument the literal must remain false on nonnumerical pairs, and the compiler retains that behavior. This routing convention is internal to the proof. F itself is unchanged.

[Window.hop_iff](Cardinals/Triples/CapHop.lean) checks a potential conflict with the numerical coding. The successor test uses the mixed atom on (u,v) together with E(v,u). The new disjunct forces the top of u strictly below that of v, whereas E(v,u) forces the reverse weak inequality. Consequently this test picks out exactly two numerical labels with consecutive values.

[Window.in_model](Cardinals/Triples/CapSeed.lean) builds the markers from the paired chain of F with a prescribed height floor, numerical support and future length depending on the actual height. The two anchors S and O have an edge from S to O. At the common column T the smaller marker a tests the strict threshold S₀. The larger marker d tests O₀. The smaller marker has top tied to S₅, so it witnesses strict inclusion. Both regions contain the numerical labels and are [closed under positive predecessor readings](Cardinals/Triples/CapRegion.lean).

## What agreement has been checked

* [Window.compare](Cardinals/Triples/CapCompare.lean) excludes opposite signs in either order. It uses [cut_clash](Cardinals/Triples/OnePairCut.lean) once, with [rollback on the entire old tuple](Cardinals/Triples/CapTuple.lean). This costs a single additional edge beyond the usual sign conflict cost, regardless of the tuple length.
* [Window.supply_pair](Cardinals/Triples/CapSupply.lean) gives this compatibility simultaneously on all old tuples within the formula budget. Individual signs can still be undecided here.
* [Window.transport](Cardinals/Triples/CapImage.lean) preserves both anchors and their connecting action under the two moves used by the selection. [Window.local_pair](Cardinals/Triples/CapDefined.lean) makes this a locally arithmetic condition on two named labels.
* [State.agreement](Cardinals/Triples/CapAgreement.lean) decides one requested formula at both cutoffs, moving the tuple and both markers together. [State.sweep](Cardinals/Triples/CapSweep.lean) iterates this by PA induction. It works on any initially qualified old tuple with enough future edges and can retain any arithmetic condition preserved along the moves.
* [Window.joint](Cardinals/Triples/CapJoint.lean) starts directly from a model of PA + F, an arithmetic binary relation, and arbitrary internal N, n, assignment code I, height floor and residual length. It produces a single trial, one old tuple with the prescribed numerical values and two qualified markers. For **every** internal set-language semiformula c of depth n+1 with c+(n+1) ≤ N, appending either marker gives the same positive or negative sign and excludes the opposite sign. These are the auxiliary readings of the two symbols. The trial may depend on I and n.

## From one trial to a single truth predicate

[SelectAnchors](Cardinals/Triples/SelectAnchors.lean) recognizes a pair uniformly in the arithmetic code for a trial. [SelectStart](Cardinals/Triples/SelectStart.lean) supplies arbitrarily large certified trials from F. [SelectTruth](Cardinals/Triples/SelectTruth.lean) makes the pair permanent through all moves of the selection. Numerals occupy slots 0 through s, the markers occupy a = s+1 and d = s+2, and [the arithmetic model](Cardinals/Triples/WireBST.lean) saves its numerical row at s+3.

Write U(y,t) for `interp P 0 y t` and E(y,t) for `interp P 1 y t`. Call y old if U(y,a). The following statements hold simultaneously.

1. [Regions](Cardinals/Triples/SelectRegion.lean) puts the initial numerals below a. Both regions are closed under E-predecessors. The smaller is contained in the larger, and a belongs only to the larger. Neither marker lies below itself.
2. [AgreesBelow](Cardinals/Triples/SelectCompare.lean) compares the readings of c at assignments obtained by prepending a or d to I. The hypothesis is that **every** entry of I is old. This includes the free parameters. All depths n and formulas with c+(n+1) ≤ N are covered by the same predicate P. The proof realizes the parameters and both markers together and applies the sign conflict theorem to the entire tuple. This is agreement on formulas with a distinguished marker slot.
3. [AgreesBelow.reflect_bound](Cardinals/Triples/SelectReflect.lean) applies this comparison to a coded existential statement. [AgreesBelow.bounded](Cardinals/Triples/SelectCollect.lean) removes three dummy slots from the matrix by padding. [Bottom.model_with_bounds](Cardinals/Triples/SelectModel.lean) combines the result with the existing `ArithmeticModel` for arbitrary internal budgets k and s.

More precisely, take any raw binary formula u with code ≤ k, old assignment I and old X. Write G(x,y) for its ambient P-reading at (y,x,I). Assume that for each x E X some old y satisfies G(x,y). Then

    ∃ t, U(t,a) ∧ ∀ x, E(x,X) → ∃ y, U(y,t) ∧ U(y,a) ∧ G(x,y).

In the larger region take t = a. The old witnesses still work because the formula reads G in the ambient selection and the regions are nested. Agreement reflects the displayed existential statement to the smaller region. This proof needs no uniqueness and makes no choice of a coded list of outputs. The more general five-slot lemma allows the matrix to mention the marker and the prospective bound, with an explicit premise about its reading at d and a.

## Turning thresholds into membership

[Realized.range_rows](Cardinals/Triples/SelectCover.lean) proves

    ∀ t, U(t,a) → ∃ r, U(r,a) ∧ ∀ y, U(y,t) → E(y,r).

The storage boundary of t can be lower than the cutoff used to read U(y,t). The proof builds a separate record r.

1. [Keep room](Cardinals/Triples/SelectGap.lean) strictly between the numerical base and the first coordinate of the smaller spine. [Choose a boundary](Cardinals/Triples/SelectBoundary.lean) at least as high as the top of t using this room. A name y with U(y,t) is numerical or has top strictly below the top of t. In either case y is strictly below the chosen boundary.
2. [Install](Cardinals/Triples/SelectInstall.lean) a constantly true record at the smaller spine. Its top is below the larger marker. [Keep the boundary comparison](Cardinals/Triples/SelectHold.lean) under moves and [temporarily extend](Cardinals/Triples/SelectExtend.lean) the selection while locking earlier readings. The [record reading](Cardinals/Triples/SelectReadRow.lean) applies even to y introduced later.
3. Transfer the coded statement that such an r exists below d back to the original predicate. The only parameter besides d is the old bound t. The comparison therefore reflects the statement to a.

[Bottom.model_with_collection](Cardinals/Triples/SelectCollection.lean) combines this with the common bound. If each member of an old row has some old witness to the ambient binary formula, then one old row contains witnesses for every member. No functionality hypothesis is needed.

## Applying Collection to set graphs

[Bottom.model_with_local_images](Cardinals/Triples/SelectImages.lean) is uniform in the internal formula bound k and numerical segment s. The [model construction](Cardinals/Triples/NumModel.lean) keeps the translation table fixed while reserving space for the raw formulas. For each binary set formula t ≤ k, the raw matrix tests goodness of y together with the translation of the graph at (x,y,I). The argument swap accounts for the order of the two bound slots in Collection.

Assume all entries of I and the input name X are old. Suppose the graph is functional on good names and, for every literal x E X, some old good y satisfies it. The theorem supplies both an old b satisfying `Covers` and a good Y satisfying `HasImage` in the ambient quotient. The latter follows by filtering b using Separation. [Bottom.model_with_interior](Cardinals/Triples/SelectInnerModel.lean) also supplies an old representative of Y using the subset argument below.

## The smaller quotient

Call a set old if it has at least one good name x with U(x,a). [Interior.Sets](Cardinals/Triples/SelectInterior.lean) is the subtype of such sets in the ambient quotient. Membership and equality are inherited, and the domain is transitive by downward closure and transport along `Related`.

The main point is that **every ambient subset of an old set has an old representative**. The representing subset can depend on parameters outside the smaller domain.

1. [SelectAbove](Cardinals/Triples/SelectAbove.lean) reflects a common cutoff above x and all selected numerical names. A range row below a therefore contains x and every selected number. It cannot itself be numerical, since that would put it below itself in the numerical order.
2. Repeat this three times to get x E u E v E y. [SelectSteps](Cardinals/Triples/SelectSteps.lean) obtains the two intermediate levels needed for the existing [copy operation](Cardinals/Triples/PowerLocation.lean). The endpoints are fixed before any other parameter arrives.
3. For **any** ambient t, [SelectInsert](Cardinals/Triples/SelectInsert.lean) puts a copy z of the literal intersection of x and t below y in a temporary extension. The [existence formula](Cardinals/Triples/SelectLowCopy.lean) transfers to the original selection. [SelectCopies](Cardinals/Triples/SelectCopies.lean) uses one old range row for y to collect copies for every t.
4. [SelectSubsets](Cardinals/Triples/SelectSubsets.lean) pulls quotient subsets back to literal subsets using `World.pullback`. This gives a single old row containing representatives of every quotient subset. Apply the same result once more to give the ambient power set an old representative.

[SelectLimits](Cardinals/Triples/SelectLimits.lean) and [SelectEnvelope](Cardinals/Triples/SelectEnvelope.lean) enclose any two old names in an old transitive row. This supplies Pairing and Union. The numerical row also has an old copy with exactly the same literal members, including the goodness test. [Interior.bst](Cardinals/Triples/SelectBST.lean) proves the basic set axioms in the smaller structure. Its power set has all the subsets present in the ambient quotient.

## Represented schemes

The [representation condition](Cardinals/Triples/SelectSchemes.lean) for a binary relation R on the smaller quotient asks for one raw formula u within the budget and one old parameter assignment I. For every old good input x and every old candidate y,

    P(u, [a, y, x] ++ I)  iff  Good(y) and R([x], [y]).

Here [x] denotes the quotient object. The formula can use a, which lies outside the smaller region, to restrict set quantifiers. Goodness and quotient equivalence can still be computed in the ambient structure. There is no assumption about R at the larger marker, no ambient totality requirement, and no assumed bound on its outputs.

[SelectMarker](Cardinals/Triples/SelectMarker.lean) uses [raw substitution](Cardinals/Triples/SelectSubstitution.lean) to put the marker, y and x in the right slots of the common-bound formula. For an old input and an old witness, comparison first moves the marker from a to d in the matrix. At d take a as the common bound. Reflect that entire statement to a, now obtaining an old common bound. The range-row theorem gives an actual membership cover. [SelectOutput](Cardinals/Triples/SelectOutput.lean) uses [shifts](Cardinals/Triples/SelectShift.lean) and substitution to ask whether a candidate is the output of some member of X. Filtering the cover this way gives [Strong Collection](Cardinals/Triples/SelectStrong.lean).

On the quotient, each input has a literal representative in X and each selected output is good by representation. Thus for a total relation on X the collecting set Y contains a witness for every input and every element of Y witnesses some input. Uniqueness on X makes Y the exact image. The unary Separation theorem even allows arbitrary ambient parameters, provided the predicate agrees on all old good representatives.

## From raw graphs to ZF

The quantity k in `model_with_schemes` bounds **raw representations**. [InnerCodes](Cardinals/Triples/InnerCodes.lean) reserves a uniform raw budget for every matrix in the desired set-language bound. [InnerTruth](Cardinals/Triples/InnerTruth.lean) restricts set quantifiers to old good names while keeping goodness and equivalence global. [InnerRepresent](Cardinals/Triples/InnerRepresent.lean) proves the `Represents` condition with the marker, output and input in the order used by Collection. The [proof guide](ZF-REFLECTION.md) follows these representations through proof soundness and arithmetic readback.

The earlier `ImageSupply` route concerns all good names of the ambient model. An ambient total function need not come with old outputs. The inner theorem does not discharge that ambient obligation.

## Checks

After setting up the project as in [the README](README.md#run-it), run

```bash
bash reflection-lake.sh --wfail build Cardinals
bash check-replacement.sh --replay
bash check-selection.sh --replay
bash check-inner.sh --replay
```

[InnerAudit.lean](InnerAudit.lean) checks the unconditional ZF result and the elementary pair theorem. [ReplAudit.lean](ReplAudit.lean) checks the unconditional Z theorem and the conditional ZF theorem against their expanded sentences. It checks the imported project declarations for dependencies beyond propositional extensionality, classical choice and quotient soundness.

[SelectAudit.lean](SelectAudit.lean) checks the combined statements for the smaller structure and its schemes, with the same axiom audit and the unconditional Z theorem in scope.
