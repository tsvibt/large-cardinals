# Report: UNF implies reflection for ZFC with proper classes of strong and of Woodin cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from [UNF-squares.md](../results/unf/copying-jumps/UNF-squares.md) and [UNF-higher.md, section 6](../results/unf/copying-jumps/UNF-higher.md#6-a-separate-argument-with-choice) at commit d6163e714dbb. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), one of two separate readers; I did not see the other report
other vendor: yes
claim: PA with UNF proves uniform Π⁰₂ reflection for U (ZFC with a proper class of strong cardinals and a proper class of Woodin cardinals), and for ZFC with infinitely many Woodin cardinals.
verdict: holds as written

The verdict assumes two inputs that I did not prove. One is the small-embedding lower bound of [UNF-embeddings.md](../results/unf/copying-jumps/UNF-embeddings.md), which has its own reports here. The other is the published theorem of Jensen, Schimmerling, Schindler and Steel. I could not open the paper, so its exact wording is taken from its abstract and a later citation (finding 1). Errors: 0. Gaps: 0. Minor points: 4.

## The claim in my words

W(ρ) says that ρ is an uncountable cardinal and that every set a of any rank above ρ lies in the range of an elementary embedding between two rank segments V(γ₀+1) and V(γ+1). Here γ₀ is below ρ, the first moved ordinal goes to ρ, and it can be taken above any given η < ρ.

The earlier note says: if ZF with four such cardinals proves a Π⁰₂ sentence, then PA with UNF proves that sentence true, uniformly in the proof. The new argument is a translation of theories.

1. Over ZF with four W cardinals, four collapses in a row make them ω₁, ω₂, ω₃, ω₄. In the last model every coherent sequence of clubs of length ω₃, and every one of length ω₄, has a thread.
2. The class of sets hereditarily definable from ordinals and one set of ordinals A is a model of ZFC. It has the same first four uncountable cardinals. In it ℵ₃ is regular, η to the power ℵ₀ is below ℵ₃ for every η < ℵ₃, and both □(ℵ₃) and □ at ℵ₃ fail.
3. The published theorem then gives an inner model of U.
4. Forcing, this inner model and the next one do not change arithmetic. So each proof from U becomes a proof from ZF with four W cardinals.

The claim is about provability in PA. It does not say that any large cardinal exists.

## Read

- UNF-squares.md, sections 1 to 6, line by line. Section 7 line by line for the two bounds. The remarks there about Replay Windows are outside the claim. I checked only that they follow from the facts they quote.
- UNF-higher.md, section 6: "Small forcing and W" and "One collapse" line by line. "Carrying the class scheme" and "Choosing the measures" are not used by this claim. I read them without checking them.
- UNF-embeddings.md, sections 7 and 8, to see that W as defined here is what is proved there. I read the other sections once, without checking them.
- The statement of UNF on the [principle page](../principles/unf.md).

## Checked

**The form of W.** Section 7 of UNF-embeddings.md proves the embedding form with a prescribed lower bound η, and that the ordinal is an uncountable cardinal, for any fixed finite number of cuts. Four, or five, is an instance. The bound η also comes free from the form without it. Code η into the parameter a. Its preimage η₀ satisfies i(η₀) = η < ρ = i(crit i), so η₀ < crit(i). Hence η₀ is fixed and η = η₀.

**Regularity (squares §2, higher §6).** If a set x of rank below ρ maps cofinally into ρ, pull the map back. Domain elements and values below the critical point are fixed, so the larger map is bounded by the critical point. Applied inside the source this also shows that the critical point α is regular. So conditions of P(μ,α) have rank below α and are fixed by i.

**One collapse.** I checked these points.
- Unions of fewer than μ conditions are conditions. The domains lie in the well-ordered set μ × ρ, so their increasing enumerations can be used and no choice is needed.
- Dependent choice below μ gives no new short sequences. It persists by building conditions and names together.
- ρ becomes the successor of μ. The lift sends the smaller generic into the larger one because its conditions are fixed.
- Dependent choice of length μ: the smaller set of moves is well-ordered in the full extension by a generic column. Each proper history is in the smaller model. Its image is the sequence of the images, because its length is below α. The play of images is legal and lies in the extension.
- The least length where dependent choice fails is regular, so it is not strictly between μ and its successor.
- For μ = ω the starting hypothesis is trivial, so the first collapse gives countable dependent choice from ZF alone.

**Small forcing preserves W (higher §6).** The same generic serves both sides, since the poset is fixed pointwise. Every set of the extension rank has a name in the given hierarchy, coded by all pairs of a lower name and a condition forcing membership. No choice of names is made. The poset P(μ,κ) has rank about κ, which is below the next W cardinal.

**Thread descent (squares §3).** Two threads have common limit points unbounded in α, by alternation, since α has uncountable cofinality. At such points both equal the same member of the sequence. So two mutually generic copies of the name agree, and each membership is decided by the chosen condition. The thread is then in the ground model. Choice is not used.

**Projection lemma (squares §3).** I checked three parts.
- The map from strings to conditions is a projection: one more letter reaches any stronger condition.
- It respects unions of chains of length below μ.
- The quotient is closed under such chains. A chain in V[G₀][H₀] is already in V[G₀], since the cone adds no short sequences. Given any condition r, either r is incompatible with a member of the projected chain, or r together with the union of the chain is a condition. So the generic contains the union.

**Use of the lemma.** The column ξ ≥ α with V(ξ+1) containing all names for conditions becomes, on a dense set, the tree of strings of length below μ over X = V(ξ+1). It is the same tree in V and in V[G₀]. The name set has rank below κ because the source of i has height below κ. Any generic for the full first collapse that contains p projects to an H₀ containing the given second condition. So the choice of G is not restricted further.

**The upper cardinal (§4).** W(δ) survives the first collapse. The critical point β can be taken above κ and above the rank of the condition. The sequence at β is the restriction of the full one. Its member at β is a thread. The remaining columns are closed below κ, and so is their square, so the thread descends. This contradicts the reflected statement.

**The lower cardinal (§5).** This is the heart of the argument, and I looked hardest for an error here.
- From i(δ₀) = δ and the source height below κ one gets α < δ₀ < κ, as used.
- H₀ has size at most μ in V[G]. The filter H₀ and the first lift are in V[G] before H is chosen.
- The union of the images is a function because H₀ is directed and the lift preserves the order. Its domain is a union of at most μ sets of size at most μ inside the well-ordered set κ × δ. So it has size below κ, without choice. It extends the value of q̇.
- The second lift exists for every H that contains this union. It fixes ordinals below α, so the smaller sequence is the restriction of C to α.
- The member Cα has length below κ, and P(κ,δ) adds no such set of ordinals. So Cα is in V[G].
- V[G] is an extension of V[G₀][H₀] by a forcing closed below μ. Here μ is uncountable, and dependent choice below μ holds. So thread descent applies, although α is collapsed to μ in V[G]. Only uncountable cofinality of α is needed, and that is kept in the square as well.

The order of quantifiers is right. A condition forcing a counterexample is fixed first, then i, then G₀ and G, then H.

**The model with Choice (§6).** I checked each hypothesis of the published theorem.
- The retained maps, coded by A, make the four ordinals the first four uncountable cardinals of the inner model. They are cardinals there because they are cardinals outside.
- All ω-sequences into ω₂ are listed in length ω₂ by the third collapse. The last two collapses add none. In the inner model the least index gives an injection of these sequences into ℵ₂. So η to the power ℵ₀ is at most ℵ₂ for η < ℵ₃.
- Outer threads are unique, so a thread of a sequence in the inner model is definable from that sequence. It is a set of ordinals, so it belongs to the inner model.
- Failure of □ at κ follows from threading at κ⁺. A thread has a limit point where its initial segment has order type above κ.

**Transfer (§7).** ZF with four W cardinals proves that some set forcing forces the inner ZFC model to satisfy the hypotheses. Arithmetic is the same in all models involved. For infinitely many Woodin cardinals, cutting the inner model at a Woodin cardinal above the first ω of them gives a transitive set model. So reflection for that theory is one Π⁰₂ sentence proved in ZF with four W cardinals, and the earlier bound makes it true. For U the translation is made axiom by axiom, uniformly in the proof. The version with a fifth cardinal Θ also works. Θ is inaccessible in the inner model. The theorem is applied in the rank at Θ, so the class obtained is a set outside that rank.

I did no computation. Every object here is infinite, and I saw no finite case that would test a step.

## Not checked

- The argument from UNF to ZF with finitely many W cardinals. It rests on UNF-sets.md, UNF-reflection.md and sections 1 to 6 of UNF-embeddings.md. I rely on its [summary of two reports](2026-12-31-claude-unf-lower-small-embeddings-summary.md), of which I read only the verdict and a few lines.
- The proof of the published theorem, including the iterability and core model theory it uses.
- The exact printed text of Theorem 0.1 of "Stacking mice" and page 2 on the sharp, and Theorem 5.17 of Schimmerling's guide. The host did not answer on several tries.
- A formalization in PA of the proof translations. I checked them as a plan only.

## Findings

1. Place: UNF-squares.md, section 1 (the citation) and section 7, first paragraph.
   Grade: minor.
   Problem: the text cites the theorem without printing its hypotheses, and it uses a conclusion about a sharp for a proper class model. I could confirm less than that. The [abstract](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/stacking-mice/5FE4C7F6D358BF987EFC292B1E55CAB7) says that a countably closed cardinal κ (above a small bound) where □ at κ and □(κ) both fail gives an inner model with a proper class of strong cardinals and a proper class of Woodin cardinals. The subscript of the bound is lost in the copy I saw, which names κ = ℵ₃ as a case. [Blue, Larson and Sargsyan](https://arxiv.org/pdf/2602.13077) restate the theorem for countably closed κ ≥ ω₂. The κ = ℵ₃ of section 6 satisfies both versions. The argument needs only an inner model, definable from a set parameter. With the fifth cardinal Θ it needs only a class definable over the rank at Θ.
   Repair: print the theorem's hypotheses and conclusion in section 1. Someone with the paper at hand should compare them.

2. Place: UNF-squares.md, section 1, second paragraph.
   Grade: minor.
   Problem: the cited note displays its bound for weak supercompactness without the clause η < crit(i), while W has that clause. The note proves the clause in its section 7, but the displayed theory T₁ does not show it.
   Repair: cite section 7 of that note, or add the two-line argument given above under "The form of W".

3. Place: UNF-squares.md, section 3, last two paragraphs.
   Grade: minor.
   Problem: fact 1 of section 2 is stated for a collapse whose lower cardinal μ is also the bound for dependent choice. Here it is used for a cone in P(α,δ₀), with lower cardinal α > μ and dependent choice below μ only. The same proof works, because α is regular and the cone is closed below μ. The text asserts the result without saying this.
   Repair: state fact 1 for any regular lower cardinal that is at least the bound for dependent choice.

4. Place: UNF-squares.md, section 5, paragraph "This construction takes place before taking H".
   Grade: minor.
   Problem: the text speaks of obtaining H₀ and then G. It does not say why the first lift is a set in V[G], which the master condition needs. The reason is short. The embedding i is in the first ground model, G₀ and G are in V[G], and the lift is defined from these on a set of names.
   Repair: add that sentence.

## What the result depends on

- [UNF-embeddings.md](../results/unf/copying-jumps/UNF-embeddings.md): its header says checked by a second reader, for the bounds T₁ and T₂, with the drafts UNF-sets.md and UNF-reflection.md read as parts of it.
- [UNF-higher.md, section 6](../results/unf/copying-jumps/UNF-higher.md#6-a-separate-argument-with-choice), first two parts: draft. They are covered by this report. Sections 1 to 5 and 7 are not used.
- The theorem of Jensen, Schimmerling, Schindler and Steel: published, taken on trust.

## Confidence

About 93 percent that the two-collapse argument, from four W cardinals to the failure of both squares in a ZFC model, is correct. About 85 percent for the whole claim, since the step from UNF to W and the published theorem are not verified here.

What would change it: an error in the small-embedding note; a hypothesis in the printed Theorem 0.1 that ℵ₃ of the inner model does not meet; or a flaw in the closure of the quotient over V[G₀][H₀]. Without that closure the thread could not be brought down to the model where the contradiction lies.
