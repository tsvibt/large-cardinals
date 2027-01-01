> **Provenance.** Imported 2026-12-31. Source: branch cardinals/deletion-supercompact, commit 4cc61ff2e11b, path jobs/2026-12-31-deletion-supercompact/README.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader (Claude, claude-opus-5-6), for the displayed lower bound for T only, assuming earlier drafts: the step from D to jumps in increasing-lists/README.md, UNF-reflection.md sections 1 to 7, UNF-sets.md, and UNF-higher.md sections 1 to 4 with "Small forcing and W" in section 6. It also rests on UNF-embeddings.md, which is checked by a second reader. The other statements in this file are draft. Changes at import: 5 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-deletion-lower-supercompact-summary.md](../../../reviews/2026-12-31-claude-deletion-lower-supercompact-summary.md), for that bound only.

# D reaches supercompactness by ordering the comparison maps

31 December 2026 · Paper proof for review, conditional on the earlier interpretation

Let [D][D] be the finite increasing-list deletion principle. Let $T$ be ZFC together with the following axioms.

* For each fixed positive integer $d$, there are at least $d$ supercompact cardinals.
* The rank-embedding scheme in [choice.md, §1, parts 1–2](choice.md). In brief, every definable club contains a critical point $\kappa$ with a fixed inaccessible $\sigma>\kappa$ and embeddings of $V_{\sigma+\omega}$ with unbounded critical images in that club. Require any fixed finite degree of correctness and ambient truth transfer, and any fixed finite number of further supercompacts above $\kappa$ **inside** $V_\sigma$, where $\kappa$ is itself supercompact.

The proposed new lower bound is
$$
             \mathrm{PA}+\mathrm D\ \vdash\
                     \mathrm{RFN}_{\Pi^0_2}(T).
$$
In particular this gives the supercompact consistency bound, and uniform reflection for the theory with all the separate finite lower bounds. In the same ZFC interpretation the scheme gives a proper class of superstrong cardinals, Ord Woodin, Weak Vopěnka for definable classes, and Ord essentially subtle. For Weak Vopěnka one can just repeat the product proof in [H, §5][H] with the indicated rank maps and ambient truth. For the extender conclusions see [choice.md, §4](choice.md).

The result concerns arithmetic reflection. It does not claim that D as an extra axiom in ZFC produces large cardinals in the ambient universe. I do not get the single assertion that infinitely many genuine supercompacts exist, or an extendible cardinal. The [gap test](higher.md) explains an obstruction to going higher. The [upper bound][D] is still a Vopěnka cardinal.

## What changes the lower bound

An arbitrary UNF system can have many different jumps with the same endpoint. In D the endpoint **is the name of the row**. This makes a jump graph specifiable by one point. There are still two problems. The interpreted point order is not assumed well-founded, and an arbitrary jump endpoint has no immediate reflection property.

1. [The minimum lemma, §§2–3 of maps.md](maps.md) uses an ambient well-foundedness predicate on raw rows. Failure of a minimum yields a row contradicting that predicate. Two tests on cuts suffice, and both lift by a finite expansion of the Tarski–Vaught comparison.
2. [The finite geometry](geometry.md) lowers the critical point of one reserve jump and adds a short array for the comparison in question. After one additional passage the copied jump ends exactly at an upper cut. Another upper cut lies strictly above it. This provides both tests.
3. [The covering argument](cover.md) applies the minimum lemma to partial functions. Inside the ZF interpretation a single $V_\nu$ suffices to cover each rank by a well-orderable family of partial maps. A proposed missed element supplies the comparison whose map hits it. This proves SVC.
4. [One small collapse](choice.md) makes $V_\nu$ countable and restores Choice. All higher named weakly supercompact cardinals survive and become supercompact. The longer rank embeddings survive in the form in the statement. The argument with set extenders also gives simultaneous supercompactness and superstrongness at a fixed degree with unbounded critical images.

There is a second proof of the finite supercompact bound in [maps.md, §§4–7](maps.md). It orders the seeds directly and traces the resulting measures into a single HOD with parameters, avoiding the forcing argument. The two proofs share the comparison and minimum argument. For the stronger joint result use the partial functions and collapse.

[A further weakening](multiplicity.md) permits multiple jumps at one endpoint. It suffices to have a uniform finite bound once the endpoint, critical point, critical image and one more input-output pair above the critical point are specified. In the proof this gives well-orderably many finite sets of partial functions. After the same collapse, a rank recursion orders the finite groups without any Choice assumption.

Only the supply and endpoint properties of the good rows enter. In particular the same argument works for the weaker marked chain question at the end of the [D reduction][D], and for the corresponding jump axioms with injective real endpoints from the outset. The proof does not require unique normal forms of points. It gives no reduction to the original UNF axioms alone.

## Dependencies and verification

The [D reduction][D] and the earlier [signed calculus][A], [set interpretation][S], [local action and rank comparison][E] and [unbounded critical images][H] are pinned to their research commits. The proof relies on those draft arguments. In particular, the SVC proof uses [E, §§1–7][E] up to the graph on old classes. The longer rank conclusion additionally uses [H, §§1–4][H]. The seed proof needs no unbounded-image scheme.

To convert a proof of a $\Pi^0_2$ sentence, take the largest finite supercompact demand in the proof and use one additional earlier cut for the cover. Translate by the one forcing of [choice.md](choice.md). Its conditions are a set and all ground hypotheses required by the proof use finitely many instances. The arithmetic conclusion returns to the ground by absoluteness. Use the previous proof transformations with the additional fixed covering proof and the reserve count in [geometry.md, §5](geometry.md), followed by [S, §8][S] for the numerical output. The syntax recursions for the additional predicate expansions and the forcing formulas are primitive recursive, as are the height, edge and mark calculations. The intended verification in PA is induction on proof codes, as in [A, §7][A]. No soundness assumption about a completed infinite structure is used in the finite calculation.

This is a paper argument. The checks here concern the slack for the new array under thinning and exterior transport, quantification over fresh inputs, the use of a single predicate in the minimum lemma, coding of the graph with an external jump, and preservation of the ranks under one collapse. There is no Lean check or executable proof of the signed-calculus transformation. Independent audit of that transformation and its earlier prerequisites remains important.

[D]: ../../unf/increasing-lists/README.md
[A]: ../../unf/copying-jumps/UNF-reflection.md
[S]: ../../unf/copying-jumps/UNF-sets.md
[E]: ../../unf/copying-jumps/UNF-embeddings.md
[H]: ../../unf/copying-jumps/UNF-higher.md
