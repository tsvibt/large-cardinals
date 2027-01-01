# Report: Partial swaps and virtually Woodin cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from [virtual.md](../results/woodin/partial-swaps/virtual.md) and one section of [destinations.md](../results/woodin/partial-swaps/destinations.md) at commit 955a9dd2d97b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), report b of two. I did not see report a.
other vendor: yes
claim: ZFC with m virtually Woodin cardinals proves P_m. ZFC proves that P_m implies Con(ZFC with m−1 of them). Over ZFC, P (all m together) is equivalent to Con(T_fin). Separately, ZFC with 0♯ proves P.
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 4. No step fails. The minor points are a citation and wording, and none needs a new idea.

## The claim as I understood it

P_m says: for every number of stages n ≥ 3, word length d ≥ 2 and finite set F of triples of positions, there is a finite ordered alphabet in m intervals, with a growing chain of n+1 subsets and a set K of words. K is the greedy independent set of a graph read off from F and from matchings named by the letters. Each rejected word must have its witness one stage later. Between any two records of one interval, except near the end, there must be a *named family* of partial matchings. Each member moves part of the block past its end and preserves K. Each member can be extended to any requested point of the block by another member. Members may disagree with each other.

T_m is ZFC plus "there are at least m virtually Woodin cardinals", T_0 is ZFC, and T_fin has one such axiom for each numeral. The four assertions are:

1. T_m proves P_m.
2. ZFC proves P_m → Con(T_{m−1}), for m ≥ 1.
3. ZFC proves P ↔ Con(T_fin).
4. ZFC + 0♯ proves P.

The base theory is ZFC throughout. Nothing is claimed over PA, and I did not consider PA.

## Checked

I read all of virtual.md line by line, and the section of destinations.md headed "A substantially lower upper bound for the uncapped problem".

**Size bound (section 2).** I recomputed every term of q_n. The delicate point is that a label c chosen at stage l+1 ≤ n−1 must still be in the restricted family and must still cover the requested point. It is, because both labels of a pair, or the label and the point, are present by stage n−1, and so the partner is kept by stage n. New neighbors cannot appear, since K on the larger set already satisfied the rule.

**Upper proof (section 3).**

- The order of choices is right. The alphabet and all possible families are fixed first, then K, then the stages. The family for a jump is a ground model set: all finite parts of the generic map that some condition below p forces, where p is fixed first and bounds the range. It is one of the collections that already have labels.
- There are at most λ bounded collections, and each uses fewer than λ labels. This uses inaccessibility of λ, which the cited Proposition 4.4 gives.
- Each critical point is good for all later endpoints at once, so b_i may be chosen before b_j.
- Fixed letters from X_{i−1} are either below b_i or outside the interval, so no member of the family moves them. The sections of K take care of the ones above the interval.
- The bound on critical points and the tag that keeps images below δ both work as described.

**Coding by one graph (section 4).**

- I checked the repeated letter test, the equality test, the "either of two equalities" test, the conditional test and the chain of alternatives by hand, and by the script described below.
- I went through the order of the slots (tags, phase, stage, gate, comparison, flag, data). In each kind of transition the head changes, and the target is earlier exactly when it should be. Hence the suffix of the source never matters. Data slots come after all control slots, so arbitrary letters in them do no harm.
- Recursion uses only the local equation. No step assumes that the order is well-founded from outside. The trick for least elements is correct.
- Tags are chosen in the first interval of the limit structure, after F is fixed, and every critical point used lies above them.

The report on [Greedy Words](2026-12-31-claude-gw-vopenka-bounds-summary.md) names a gap about a parameter in the first position of a word, before the tags. I looked at that summary after I had read the argument here. The gap does not occur here. Parameters are ordinary data, all computations share one tag tuple, and rule 1 of the principle preserves words with parameters in any position.

**Pairing, active letters, bounded coding (section 4).** I rederived the pairing index, its totality, inverse closure and cofinality. I checked that no two active letters have the same members, also when a later reserved letter is compared with an earlier unreserved one. Reflection below a good critical point needs an extension of one member to cover one witness, which the family gives. The instruction list is fixed before the critical points are chosen, so there is no circle.

**The model and the forcing (section 5).** I checked each axiom of ZFC. In Power Set, a single member of the family covers the subset code, and all possible elements are fixed by that same member. This is the place where disagreement between members could have hurt, and it does not. The family has a definable graph bounded by a, h and one further critical letter, so it is a set of the model. Density, totality of the generic union, and preservation of five-place relations hold, since any five inputs lie in one member of the filter.

**From the ordinal statement to virtually Woodin (section 5).** I checked that δ is an uncountable regular strong limit, that all coded relations have arity at most four before tagging, and that the coded satisfaction relation gives an elementary map between ground model sets H_θ and H_μ. The same κ serves every regular θ in (κ,δ), as condition (iii) of the cited theorem requires. The forcing may change with θ, and the definition allows that.

**Equivalence for all m (section 6).** P gives P_{m+1}, hence Con(T_m), for every m, and a proof in T_fin uses finitely many axioms. Conversely a failed instance is refuted by a bounded computation, which T_m would also prove, against its proof of P_m. Only consistency is used.

**The 0♯ route.** The shift of indiscernibles fixes the parameters that define R, fixes δ, fixes everything in L_κ, and sends κ above β. Passing from V to a generic extension of L by a tree of finite approximations is correct. The generic filter is taken over V, and well-foundedness is absolute between L[G] and V[G]. This gives the ordinal statement in L, hence P in L. P is arithmetical, so it holds in V.

**Verified independently.**

- A script of my own tested the local word tests on six random systems of matchings with 13 letters. It covered all 171,366 inputs of the "either of two equalities" test, and 18,000 random chains with three alternatives. All agreed with the intended meaning.
- A second checker, written from the statement alone, confirmed both 28-letter examples, with 1 and 352 kept words. The source's own [script](../results/woodin/partial-swaps/virtual_check.py) also passes.
- Small cases: F empty gives a complete graph with one kept word. For n = 3 the extension rule is empty, as it should be.

**Published source opened.** [Dimopoulos, Gitman and Nielsen](https://arxiv.org/pdf/2109.06079): Definitions 4.1 to 4.3, Proposition 4.4, Theorem 4.5 and Proposition 5.3. The statements are used within their hypotheses.

**Other files read in this repository.** [swaps.md](../results/vopenka/greedy-words-swaps/swaps.md), [strength.md](../results/vopenka/greedy-words-swaps/strength.md) and [Vopenka-greedy-words.md](../results/unf/copying-jumps/Vopenka-greedy-words.md), for the coding. The argument of virtual.md repeats what it needs, and I checked it there.

## Not checked

- The proof of Theorem 4.5 in the published paper. I read it but took it on trust.
- Silver's theorem. The linked chapter did not load. I used the standard facts from memory.
- The rest of destinations.md: the version with few destinations (B and B₁), its relation to Vopěnka cardinals, and the separation remarks. They are not part of this claim. The verdict does not cover them.
- Moving words and the other variants, and the comparisons with other work in section 6.
- I built no complete graph for a real formula. The coding was checked by reasoning and by tests of its parts.

## Findings

1. Place: destinations.md, "A substantially lower upper bound", the citation of Jech, Theorem 18.1.
   Problem (minor): as I remember it, that theorem assumes a Ramsey cardinal. Here only 0♯ is assumed. The facts used are right under 0♯, since they are its usual definition or follow from it.
   Repair: cite the definition of 0♯ and the facts that follow it in the same chapter.
2. Place: destinations.md, same section, "Consequently $L$ has arbitrarily long finite sequences".
   Problem (minor): the text has treated one δ. It should say that the argument applies to every uncountable limit cardinal, for example to ℵ_ω, ℵ_{ω·2} and so on, and that "ZFC proves this for all m in one proof" is what is used.
   Repair: add that sentence.
3. Place: virtual.md, section 4, the item on heads with slots.
   Problem (minor): the text does not say what the stage slot holds in a phase that is not recursive, or that the extra arguments of a recursive relation sit in fixed data slots. Each recursive call must also reset the unused slots. The sentence about the "canonical layout" is in swaps.md, not here.
   Repair: copy that sentence, and say that an unused stage slot holds the least tag.
4. Place: virtual.md, section 5, "This proves DGN Theorem 4.5(iii)".
   Problem (minor): "virtually (<δ,A)-extendible" is never spelled out. The proof needs the reading "one κ for all regular θ with κ < θ < δ", and it does prove that.
   Repair: state this reading once, in section 2 or 3.

## Confidence and what would change it

About 90 percent that assertions 1 to 3 are proved by this text, up to such minor points. About 93 percent for assertion 4, given the standard facts about 0♯. The largest remaining risk is the coding by one graph, because it is described and not written out. A worked list of triples for one recursive relation, compared by computer with the intended relation, would raise my confidence. A single transition whose target is later than its source when it should be earlier would lower it, as would an active letter with the same members as another.

## What the result depends on

- Nothing in this repository that has to be assumed. The coding ideas come from [Greedy Words with swaps](../results/vopenka/greedy-words-swaps/README.md) and [Greedy Words](../results/unf/copying-jumps/Vopenka-greedy-words.md), both drafts, but the needed steps are given again in virtual.md.
- The 0♯ route uses sections 3 and 5 of virtual.md.
- Published: Theorem 4.5 and Proposition 4.4 of the paper above, and Silver's theorem on indiscernibles.
